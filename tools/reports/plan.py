"""Plan the registered property checks. Keep the global certificate job separate."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

from . import contract as c, evidence, impact, paths, properties

SCOPE = "registered-property-checks/v1"
COMMANDS = {
    "goat-settlement": "check-goat-transitions",
    "goat-principal": "check-goat-principal",
    "metis-settlement": "check-metis-transitions",
    "metis-principal": "check-metis-principal",
    **{"hyperliquid-"+k: "check-hyperliquid-"+k for k in ("funding", "margin", "liquidation")},
}


def digest(value):
    return sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def controller():
    here = Path(__file__).resolve().parent
    files = [p for p in here.glob("*.py") if not p.name.startswith("test_")]
    files.extend([here/"LeanDependencies.lean", here.parents[1]/"zf"])
    return digest({p.name: sha256(p.read_bytes()).hexdigest() for p in files})


def inputs(root, commit, catalog):
    """All tracked inputs count unless a proof fragment belongs to another module."""
    tree = impact._git(root, "ls-tree", "-rz", commit)
    common, fragments = sha256(), {}
    for line in tree.split(b"\0")[:-1]:
        header, path = line.split(b"\t", 1)
        name = path.decode()
        if name in impact.FRAGMENTS and header.startswith(b"100644 blob "):
            fragments[name] = header.decode()
        else:
            common.update(line+b"\0")
    return {key: digest([common.hexdigest(), p["fingerprint"],
                         {name: h for name, h in fragments.items()
                          if p["profile"] in impact.FRAGMENTS[name]}])
            for key, p in catalog.items()}


def valid_proofs(items, names=None):
    return isinstance(items, dict) and bool(items) and (names is None or items.keys() == set(names)) and all(
        isinstance(name, str) and name.startswith("Formal.") and isinstance(record,dict)
        and isinstance(record.get("closure"),str) and re.fullmatch("[0-9a-f]{64}", record["closure"])
        and isinstance(record.get("axioms"),list) and set(record["axioms"]) <= evidence.AXIOMS
        for name,record in items.items())


def valid_environment(env):
    return (isinstance(env,dict) and set(env) == set("lean lake make git cargo rustc forge python platform".split())
            and all(isinstance(v,str) and v.strip() for v in env.values()))


def read_receipt(filename, base, expected=None):
    """A receipt comes from a trusted verifier. An optional external digest pins it."""
    raw = filename.read_bytes()
    if expected is not None:
        c.require(sha256(raw).hexdigest() == expected, "receipt digest mismatch")
    r = json.loads(raw, object_pairs_hook=c.unique)
    c.require(r["status"] == "passed" and r["scope"] == SCOPE and r["commit"] == base,
              "wrong baseline or verification scope")
    c.require(r["controller"] == controller(), "different verification tools")
    c.require(r["checksum"] == digest({k:v for k,v in r.items() if k != "checksum"}),
              "receipt checksum mismatch")
    c.require(set(r["checks"]) == COMMANDS.keys(), "incomplete inventory")
    c.require(valid_environment(r["environment"]), "invalid environment")
    graph = filename.parent/"graph.json"
    c.require(not graph.is_symlink() and sha256(graph.read_bytes()).hexdigest() == r["graph"],
              "missing or changed baseline graph")
    for key, entry in r["checks"].items():
        c.string(entry["inputs"], r"[0-9a-f]{64}")
        c.string(entry["origin"], c.SHA)
        c.require(valid_proofs(entry["proofs"]), "missing baseline proof inventory")
        c.require(entry["status"] == "passed" and entry["command"] == "make "+COMMANDS[key]
                  and entry["exit"] == 0 and type(entry["exit"]) is int, "failed or wrong command")
        log = filename.parent/(key+".log")
        c.require(not log.is_symlink() and log.stat().st_size > 0
                  and entry["log"] == sha256(log.read_bytes()).hexdigest(), "changed baseline log")
    return r


def decide(info, catalog, keys, baseline, *, force=False, problem=None, checked=None):
    affected = {p["id"]: p for p in info["properties"]}
    tasks = [dict(id="audit", needs=[], action="run", evidence="required",
                  command="lake build and inspect claim terms and axioms",
                  reason="Rebuild the target and compare compiled dependencies")]
    for key, p in sorted(catalog.items()):
        old = baseline["checks"].get(key) if baseline else None
        state, why = "unverified", problem or "no baseline receipt"
        if force:
            why = "full verification requested"
        elif info["repository"] != paths.LOCAL or info["status"] == "unknown":
            why = "incomplete impact or external revision"
        elif key in affected:
            state, why = "invalidated", ", ".join(affected[key]["reasons"])
        elif old:
            if old["inputs"] != keys.get(key):
                state, why = "stale", "tracked input or property fingerprint changed"
            elif checked is not None and checked.get(key) != old["proofs"]:
                state, why = "stale", "compiled dependencies or axiom audit changed"
            else:
                state, why = "matched", "baseline command and dependency inputs match"
        tasks.append(dict(id=key, command=p["command"], needs=["audit"], evidence=state,
                          action="reuse" if state == "matched" else "run", reason=why,
                          claims=p["claims"]))
    return dict(scope=SCOPE, tasks=tasks, recheck=sum(t["action"]=="run" for t in tasks[1:]),
                reuse=sum(t["action"]=="reuse" for t in tasks[1:]),
                provisional=checked is None,
                separate=["make check-generated-evidence", "make check-all"])


def plan(root, info, *, receipt=None, expected=None, force=False, live=None):
    """Offline previews are provisional. Only verify can authorize reuse on the target."""
    base, commit = info["base"], info["commit"]
    baseline, problem, keys = None, None, {}
    catalog = properties.load(root)
    if info["repository"] == paths.LOCAL:
        try:
            catalog, _, _ = impact._snapshot(root, impact._resolve(root, commit))
            keys = inputs(root, commit, catalog)
            if base and not force and info["status"] != "unknown":
                c.string(base, c.SHA)
                filename = receipt or root/".work/property-checks"/base/"receipt.json"
                baseline = read_receipt(filename, base, expected)
                for key,p in catalog.items():
                    c.require(valid_proofs(baseline["checks"][key]["proofs"],p["claims"]),
                              "incomplete claim audit")
                if live is not None:
                    c.require(valid_environment(live["environment"]) and live["proofs"].keys()==catalog.keys()
                              and all(valid_proofs(live["proofs"][key],p["claims"]) for key,p in catalog.items()),
                              "invalid live audit")
                if live is not None and baseline["environment"] != live["environment"]:
                    baseline, problem = None, "toolchain changed"
        except FileNotFoundError:
            baseline, problem = None, "missing baseline or task log"
        except (KeyError, TypeError, AttributeError, OSError, ValueError, subprocess.TimeoutExpired) as exc:
            baseline, problem = None, "unusable baseline or checkout: "+str(exc)
    checked = None if live is None else (live["proofs"] if baseline else {})
    result = decide(info, catalog, keys, baseline, force=force, problem=problem, checked=checked)
    if baseline and live and "graph" in live:
        from .lean_dependencies import compare
        before = json.loads((filename.parent/"graph.json").read_bytes())
        delta = compare(before, live["graph"])
        result["declarations"] = delta
        for row in result["tasks"][1:]:
            row["changed_claims"] = sorted(set(delta["affected"]).intersection(row["claims"]))
            # Even if a closure tag is unchanged, never allow the graph to
            # contradict a reuse decision.
            if row["changed_claims"] and row["action"] == "reuse":
                row.update(action="run", evidence="stale", reason="compiled claim graph changed")
                result["recheck"] += 1
                result["reuse"] -= 1
    return result
