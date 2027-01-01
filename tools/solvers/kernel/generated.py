"""Bind freshly generated query evidence to kernel-checked declarations."""
from hashlib import sha256
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from audit import audit
from codec import validate
from meaning import PROFILES, INTERFACES, prove, compile_module
from render import ROOT, read, require, statement

WORK = ROOT/".work"
OUTPUT = WORK/"verification/report.json"
FAULTS = {
    "Goat": ("stutter", "rollback", "Ok", "Tick", "Arg_entry", "Obs_gatewaySats"),
    "Metis": ("stutter", "rollback", "Ok", "Tick", "Obs_refunded"),
    "Funding": ("floor", "direction"),
    "Margin": ("boundary", "deduction"),
    "Liquidation": ("boundary", "backstop"),
}


def routes():
    for name in PROFILES:
        profile = name.removesuffix("Samples")
        yield profile, Path(PROFILES[name]), name
    for profile, cases in FAULTS.items():
        for name in cases:
            yield profile, Path(PROFILES[profile]).parent/name, None


def origin(profile):
    if profile in ("Goat", "Metis"):
        component = "BitVM" if profile == "Goat" else profile
        return profile.lower(), f"Composition/{component}/Transitions/rules.json"
    component = "Semantics" if profile == "Funding" else "Rules"
    return "hyperliquid", f"Projects/Hyperliquid/{component}/Model.lean"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def verify_row(r, backend, expected, identifier, query_digest, variables):
    require(r["status"] == expected == r["expected"] and r["ok"] is True and
            r["id"] == identifier and r["backend"] == backend and
            r["input_sha256"] == query_digest and r["version"], "solver binding")
    if expected == "unsat":
        require(r["witness"] is None and r["replayed"] is None, "unexpected assignment")
        return None
    w = r["witness"]
    require(r["replayed"] is True and isinstance(w, dict) and set(w) == set(variables)
            and all(type(x) is int for x in w.values()), "incomplete or unconfirmed model")
    return [w[v] for v in variables]


def verify_proof(folder, record, key, rel, raw):
    proof = folder/"evidence"/key
    require(record["verdict"] == "correct" and record["conclusion"] == "false" and
            record["steps"] > 0 and record["input"] == str(rel/"query.smt2") and
            record["query_sha256"] == sha256(raw).hexdigest() and
            (proof/"query.smt2").read_bytes() == raw and
            record["proof_sha256"] == digest(proof/"proof.cpc"), f"certificate mismatch {key}")


def collect(work):
    folder = work/"generated-certificates"
    cert = json.loads((folder/"report.json").read_bytes())
    required = {f"{p}/{r.name}" for p, r, n in routes() if n}
    require(cert["status"] == "correct" and not cert["absent"] and cert["require_all"] is True
            and set(cert["results"]) == required, "strict certificate inventory")
    inputs, manifest, checks, jobs = {}, [], [], {}
    for p, rel, normal in routes():
        key = f"{p}/{rel.name}"
        project, ir = origin(p)
        expected = "unsat" if normal else "sat"
        path = work/rel/"query.smt2"
        raw = path.read_bytes()
        hexdigest = sha256(raw).hexdigest()
        if project == "hyperliquid":
            require((path.parents[2]/(rel.name+".smt2")).read_bytes() == raw, "changed emitted query")
            identifier = rel.name
        else:
            require(raw.startswith((path.parents[1]/"Bridge.smt2").read_bytes()) and
                    (path.parents[1]/"rules.json").read_bytes() == (ROOT/ir).read_bytes(), "bridge origin")
            identifier = f"{p}-{rel.name}"
        text = raw.decode("ascii")
        cmds = read(text)
        vs = [c[1] for c in cmds if c[0] == "declare-const"]
        require(cmds[-1][0] == "assert", "a relation definition is not a query")
        if normal:
            inputs[normal] = text
            verify_proof(folder, cert["results"][key], key, rel, raw)
        solvers, assignments = [], []
        for b in ("z3", "cvc5"):
            r = json.loads(path.with_name(b+".json").read_bytes())
            values = verify_row(r, b, expected, identifier, hexdigest, vs)
            if values is not None:
                assignments.append(values)
            solvers.append({k: r[k] for k in ("backend", "version", "input_sha256", "status",
                                               "replayed", "ok", "witness", "elapsed_ms")})
        checks.append((path, assignments))
        if not normal:
            jobs[key] = (dict(id=key.replace("/", "_"), body=text, variables=vs), assignments)
        manifest.append(dict(id=key, project=project, profile=p, kind="normal" if normal else "injected",
                             query=str(rel/"query.smt2"), input_sha256=hexdigest, ir=ir, solvers=solvers,
                             certificate=cert["results"].get(key)))
    for base in {r.parent for _, r, _ in routes()}:
        actual = {path.parent.name for path in (work/base).glob("*/query.smt2")}
        require(actual == {r.name for _, r, _ in routes() if r.parent == base}, f"query inventory {base}")
    return manifest, inputs, checks, jobs


def witnesses(jobs, out):
    source = ["import Std", "namespace Witness", "set_option maxHeartbeats 5000000", "set_option synthInstance.maxSize 8192", "set_option synthInstance.maxHeartbeats 1500000"]
    names = []
    for task, assignments in jobs.values():
        source.append(statement(task))
        prop = task["id"]
        for b, vs in zip(("z3", "cvc5"), assignments, strict=True):
            args = " ".join(f"({x})" for x in vs)
            names.append(f"Witness.{prop}_{b}")
            source.append(f"""theorem {prop}_{b} : ¬ {prop} := by
  intro h
  apply h {args} <;> decide +kernel""")
    require(len(names) == 34, "SAT inventory")
    checked = compile_module(out, "Witness", "\n\n".join([*source, "end Witness"]), names)
    require(not any(checked.values()), "concrete assignments must reduce without axioms")
    return checked


def revision():
    sha = os.environ.get("SHA") or subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    require(re.fullmatch("[a-f0-9]{40}", sha), "revision")
    return sha


def report():
    sys.path.insert(0, str(ROOT))
    from tools.reports import claim_evidence, properties
    catalog = properties.load(ROOT)
    claims = claim_evidence.verify(catalog, audit)
    manifest, inputs, checks, jobs = collect(WORK)
    validate(checks)
    with TemporaryDirectory() as tmp:
        checked = witnesses(jobs, Path(tmp))
        checked.update(prove(inputs, Path(tmp)))
    for row in manifest:
        if row["kind"] == "normal":
            model = row["profile"] + ("Samples" if row["id"].endswith("/samples") else "")
            names = [f"Meaning.{model}.{suffix}" for suffix in INTERFACES]
        else:
            names = [f"Witness.{row['id'].replace('/', '_')}_{b}" for b in ("z3", "cvc5")]
        row["kernel"] = dict(status="passed", theorems={k: checked[k] for k in names})
    assert_inputs = collect(WORK)
    require((inputs, checks, jobs) == assert_inputs[1:] and
            [{k:v for k,v in x.items() if k != "kernel"} for x in manifest] == assert_inputs[0],
            "evidence changed during verification")
    sources = {v["ir"] for v in manifest}
    sources.update(str(p.relative_to(ROOT)) for p in (ROOT/"registry").rglob("*.json"))
    sources.update(["claims.toml", "Lib/SmtEval.lean", "Lib/SmtCodec.lean",
                    "Lib/Transition.lean", "Lib/TransitionSMT.lean"])
    require(catalog == properties.load(ROOT), "catalog inputs changed during verification")
    for prop in catalog.values():
        sources.update(prop["hashes"])
    return dict(schema_version=1, status="passed", revision=revision(), entries=manifest, claims=claims,
                properties={k: p["fingerprint"] for k, p in catalog.items()},
                sources={name: digest(ROOT/name) for name in sorted(sources)})


def publish(data, output=OUTPUT):
    """Readers see a complete JSON value even during the final write."""
    output.parent.mkdir(exist_ok=True, parents=True)
    with TemporaryDirectory(dir=output.parent) as tmp:
        staged = Path(tmp)/"report.json"
        staged.write_text(json.dumps(data, indent=2)+"\n")
        staged.replace(output)


if __name__ == "__main__":
    if sys.argv[1:] == ["--failed"]:
        publish({"status": "failed"})
    elif sys.argv[1:] == ["--start"]:
        publish({"status": "pending"})
    else:
        require(not sys.argv[1:], "unexpected report arguments")
        publish({"status": "pending"})
        try:
            publish(report())
        except (Exception, SystemExit):
            publish({"status": "failed"})
            raise
        print("PASS 25 generated queries, 8 CPC and Lean refutations, 34 kernel witnesses")
