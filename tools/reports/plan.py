"""Plan the registered property checks. Keep the global certificate job separate."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

from . import contract as c, evidence, generated_inputs as generated, impact, model_inputs, paths, properties

AUDIT = "compiled-property-audit/v1"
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
    files.extend([here/"LeanDependencies.lean", model_inputs.LOCK, here.parents[1]/"zf"])
    files.append(here.parents[1]/generated.CHECKER)
    return digest({p.name: sha256(p.read_bytes()).hexdigest() for p in files})


def inputs(root, commit, catalog, *, imports=None, excluded=None):
    """Bind every tracked input except independent proof fragments and reviewed model exclusions."""
    tree = impact._git(root, "ls-tree", "-rz", commit)
    if imports is None:
        _, _, imports = impact._snapshot(root, commit)
    omit = model_inputs.exclusions(tree, catalog, imports)
    doc = generated.snapshot(root, commit)
    owners, _ = generated.ownership(doc, catalog, imports, tree)
    scoped = {}
    if excluded is not None:
        excluded.update({key: sorted(files) for key,files in omit.items()})
    optional = set().union(*omit.values())
    common, fragments, models = sha256(), {}, {}
    for line in tree.split(b"\0")[:-1]:
        header, path = line.split(b"\t", 1)
        name = path.decode()
        if name in owners and name in generated.DEDICATED and header.startswith(b"100644 blob "):
            scoped[name] = header.decode()
        elif name in impact.FRAGMENTS and header.startswith(b"100644 blob "):
            fragments[name] = header.decode()
        elif name in optional and header.startswith(b"100644 blob "):
            models[name] = header.decode()
        else:
            common.update(line+b"\0")
    return {key: digest([common.hexdigest(), p["fingerprint"], sorted(omit.get(key, ())),
                         generated.fingerprint(doc, owners, key) if doc else None,
                         {name:h for name,h in scoped.items() if key in owners[name]},
                         {name:h for name,h in models.items() if name not in omit.get(key, ())},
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
    if r.get("status") in ("pending", "failed"):
        raise ValueError("baseline verification is "+r["status"])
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
                  command="./zf audit",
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


def read_audit(path, commit, expected):
    raw = path.read_bytes()
    if expected is not None:
        c.require(sha256(raw).hexdigest() == expected, "target audit digest mismatch")
    obj = json.loads(raw, object_pairs_hook=c.unique)
    if obj.get("status") in ("pending", "failed"):
        raise ValueError("target audit is "+obj["status"])
    c.require(obj["scope"] == AUDIT and obj["status"] == "audited" and obj["commit"] == commit
              and obj["controller"] == controller(), "wrong audit revision, status or controller")
    c.require(obj["checksum"] == digest({k:v for k,v in obj.items() if k != "checksum"}),
              "audit checksum mismatch")
    graph = path.parent/"graph.json"
    c.require(not graph.is_symlink() and graph.is_file(), "missing target graph")
    raw_graph = graph.read_bytes()
    c.require(sha256(raw_graph).hexdigest() == obj["graph"], "target graph digest mismatch")
    snapshot = json.loads(raw_graph, object_pairs_hook=c.unique)
    claims = {n:t["closure"] for proofs in obj["proofs"].values() for n,t in proofs.items()}
    c.require({n:t["fingerprint"] for n,t in snapshot["targets"].items()} == claims,
              "audit closure inventory disagrees with compiled graph")
    return dict(proofs=obj["proofs"], environment=obj["environment"], graph=snapshot)


def plan(root, info, *, receipt=None, expected=None, force=False, live=None,
         audit=None, audit_expected=None, checkout=None):
    """Offline previews are provisional. Only verify can authorize reuse on the target."""
    base, commit = info["base"], info["commit"]
    provisional = live is None
    delta, excluded = None, {}
    baseline, problem, keys = None, None, {}
    catalog = properties.load(root)
    if info["repository"] == paths.LOCAL:
        root = checkout or root
        try:
            catalog, _, imports = impact._snapshot(root, impact._resolve(root, commit))
            keys = inputs(root, commit, catalog, imports=imports, excluded=excluded)
            if base and not force and info["status"] != "unknown":
                c.string(base, c.SHA)
                filename = receipt or root/".work/property-checks"/base/"receipt.json"
                baseline = read_receipt(filename, base, expected)
                for key,p in catalog.items():
                    c.require(valid_proofs(baseline["checks"][key]["proofs"],p["claims"]),
                              "incomplete claim audit")
                if audit is not None or audit_expected is not None:
                    c.require(provisional and audit, "specify a target audit for the offline preview")
                    live = read_audit(audit, commit, audit_expected)
                if live is not None:
                    c.require(valid_environment(live["environment"]) and live["proofs"].keys()==catalog.keys()
                              and all(valid_proofs(live["proofs"][key],p["claims"]) for key,p in catalog.items()),
                              "invalid live audit")
                if live is not None and baseline["environment"] != live["environment"]:
                    baseline, problem = None, "toolchain changed"
                elif live and "graph" in live:
                    from .lean_dependencies import compare
                    raw = (filename.parent/"graph.json").read_bytes()
                    c.require(sha256(raw).hexdigest() == baseline["graph"], "baseline graph changed")
                    delta = compare(json.loads(raw), live["graph"])
        except FileNotFoundError:
            baseline, problem = None, "missing baseline, audit or task log"
        except (KeyError, TypeError, AttributeError, OSError, ValueError, subprocess.TimeoutExpired) as exc:
            baseline, problem = None, "cannot reuse evidence: "+str(exc)
    checked = None if live is None else (live["proofs"] if baseline else {})
    result = decide(info, catalog, keys, baseline, force=force, problem=problem, checked=checked)
    if info.get("generated"):
        result["generated"] = info["generated"]
        result["separate"].append("make check-generated-rebuild")
    result["provisional"] = provisional
    for row in result["tasks"][1:]:
        row["excluded_models"] = excluded.get(row["id"], [])
    if problem:
        result["fallback"] = problem
    if delta is not None:
        result["comparison"] = "recorded" if provisional else "live"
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
