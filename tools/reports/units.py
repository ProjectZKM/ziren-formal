"""Select, verify and reuse individual compiled theorem audits or generated UNSAT queries."""
import argparse
from contextlib import contextmanager
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from . import contract as c, evidence, impact, lean_dependencies as deps, plan, properties, verify

ROOT = Path(__file__).resolve().parents[2]
WORKER = ROOT/"tools/reports/unit_query.py"
SCOPE = "selected-proof-units/v1"
GLOBAL = ["./zf verify", "make check-generated-evidence", "make check-all"]
QUERY_FILES = ("query.smt2", "proof.cpc", "z3.json", "cvc5.json", "result.json", "kernel.log")
CLAIM_FILES = ("axioms.log", "closure.json")


def inventory(root):
    units = {}
    for pid, p in properties.load(root).items():
        for name in p["claims"]:
            unit = units.setdefault(name, dict(kind="theorem", owners=[], file=p["declaration"]))
            c.require(unit["file"] == p["declaration"], "conflicting declaration")
            unit["owners"].append(pid)
        profile = p["profile"]
        if not profile:
            continue
        bridge = profile in ("Goat", "Metis")
        owner = profile.lower()+"-settlement" if bridge else "hyperliquid-"+profile.lower()
        ir = evidence.PROFILES[profile][0]
        c.require(pid == owner and ir in p["model"], f"invalid profile binding {pid}")
        for key in evidence.inventory(profile):
            if key.split("/")[1] in evidence.NORMAL:
                units[key] = dict(kind="query", owners=[pid], project=p["project"], ir=ir)
    return units


def select(units, theorems, queries):
    keys = theorems + queries
    c.require(len(keys) == len(set(keys)), "duplicate selection")
    for kind, names in (("theorem", theorems), ("query", queries)):
        for n in names:
            c.require(n in units and units[n]["kind"] == kind, f"unregistered {kind} {n}")
    return {k: units[k] for k in sorted(keys or units)}


def lean_files(root, paths):
    """Postorder build list for the current ordinary local imports and Lean's Std."""
    files = {}

    def visit(name):
        if name in files:
            return
        path = properties.local(root, name)
        for module in re.findall(r"^\s*(?:(?:public|meta)\s+)*import\s+([\w.]+)", path.read_text(), re.M):
            if module.split(".")[0] not in ("Lean", "Std", "Init"):
                visit(module.replace(".", "/")+".lean")
        files[name] = evidence.digest(path)

    for path in paths:
        visit(path)
    return files


def query_files(root, key):
    profile, case = key.split("/")
    modules = ["Lib/SmtEval.lean"]
    inputs = [p for folder in ("solvers", "certificates") for p in (root/"tools"/folder).rglob("*")
              if p.is_file() and p.suffix in (".py", ".lean", ".txt", ".json")]
    if case == "equivalence":
        modules.append("Lib/TransitionSMT.lean")
        inputs += [root/"tools/transitions"/n for n in ("semantics.py", "compare_smt.py", "run.py",
                   "generate.py", "kernel/verify.py", "kernel/Proofs.lean", "kernel/Meaning.lean.in")]
    else:
        base = "Projects/Hyperliquid/" + ("Semantics" if profile == "Funding" else "Rules")
        modules.append(base+"/Emit.lean")
        if profile == "Funding":
            inputs.append(root/base/"Meaning.lean.in")
        else:
            modules.append(base+"/Meaning.lean")
            inputs.append(root/base/(profile+("Samples" if case == "samples" else "")+".lean.in"))
    return lean_files(root, modules), {str(p.relative_to(root)): evidence.digest(p) for p in inputs}


def dependencies(root, selected):
    from . import generated_inputs as generated
    doc = generated.current(root)
    downstream = generated.edges(doc)
    catalog = properties.load(root)
    compiled, bindings = {}, {}
    for key, item in selected.items():
        if item["kind"] == "theorem":
            modules, files = lean_files(root, [item["file"]]), {}
        else:
            modules, pipeline = query_files(root, key)
            files = {**modules, **pipeline}
        # A theorem's imported Lean files are recompiled and compared by kernel
        # closure. Hash other source anchors even when they are outside that closure.
        for pid in item["owners"]:
            files.update({k: v for k, v in catalog[pid]["hashes"].items() if k not in modules})
        # A generator edit can invalidate a claim even with identical emitted Lean.
        if doc:
            roots = set(modules) | set(files)
            declarations = {catalog[pid]["declaration"] for pid in item["owners"]}
            roots.update(r["path"] for r in doc["files"] if declarations.intersection(r["claims"]))
            for name, outputs in downstream.items():
                if roots.intersection(outputs):
                    files[name] = evidence.digest(root/name)
        files.update({k: evidence.digest(root/k) for k in ("lean-toolchain", "lake-manifest.json", "lakefile.toml")})
        compiled.update(modules)
        bindings[key] = dict(item, id=key, files=files)
    return compiled, bindings


def _axioms(log):
    rows = re.findall(r"^'([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
                      log.read_text(), re.M)
    result = {name: [a.strip() for a in raw.split(",") if a.strip()] for name, raw in rows}
    c.require(rows and len(rows) == len(result) and all(set(a) <= evidence.AXIOMS for a in result.values()),
              "incomplete, duplicate or unapproved axiom audit")
    return result


def check_artifacts(key, folder, inputs):
    files = QUERY_FILES if inputs["kind"] == "query" else CLAIM_FILES
    artifacts = {}
    for f in files:
        path = folder/f
        c.require(not path.is_symlink() and path.is_file() and path.stat().st_size > 0,
                  f"missing or invalid {key}/{f}")
        artifacts[f] = evidence.digest(path)
    if inputs["kind"] == "theorem":
        closure = c.read(folder/"closure.json")
        audit = _axioms(folder/"axioms.log")
        c.require(list(audit) == [key] and closure["id"] == key and closure["fingerprint"] == inputs["closure"],
                  f"wrong theorem or closure {key}")
        return dict(artifacts=artifacts, axioms=audit[key])
    row = c.read(folder/"result.json")
    profile, case = key.split("/")
    query = artifacts["query.smt2"]
    c.require(row["id"] == key and query == row["input_sha256"] == inputs["query"], "wrong query identity")
    for backend in evidence.BACKENDS:
        r = c.read(folder/(backend+".json"))
        expected = key.replace("/", "-") if case == "equivalence" else case
        evidence.check_solver(r, folder, expected, "unsat", query)
        c.require(r["backend"] == backend and r["version"] == inputs["versions"][backend], "wrong solver version")
    cert = row["certificate"]
    c.require(cert["query_sha256"] == query and cert["proof_sha256"] == artifacts["proof.cpc"]
              and cert["verdict"] == "correct" and cert["conclusion"] == "false"
              and type(cert["steps"]) is int and cert["steps"] > 0, "wrong CPC binding")
    for field in ("checked_sha256", "linked_sha256"):
        c.string(cert[field], r"[a-f0-9]{64}")
    ns = profile + ("Samples" if case == "samples" else "")
    names = {f"Meaning.{ns}.{suffix}" for suffix in evidence.THEOREMS.split()}
    log = _axioms(folder/"kernel.log")
    kernel = row["kernel"]
    c.require(kernel["status"] == "passed" and kernel["theorems"] == {n: log[n] for n in names},
              "wrong or incomplete query kernel audit")
    return dict(artifacts=artifacts, kernel=kernel, certificate=cert)


def baseline(path, expected):
    if path is None:
        return {}, "no baseline receipt"
    try:
        raw = path.read_bytes()
        c.require(not path.is_symlink() and sha256(raw).hexdigest() == expected, "untrusted receipt digest")
        obj = json.loads(raw, object_pairs_hook=c.unique)
        c.require(obj["scope"] == SCOPE and obj["status"] == "verified-selection"
                  and obj["controller"] == plan.controller(), "wrong verification scope or controller")
        c.string(obj["commit"], c.SHA)
        return obj["units"], None
    except evidence.ERRORS as exc:
        return {}, str(exc)


def decide(inputs, previous, base, problem=None, *, live=False):
    """A plan can only identify candidates. Reuse requires fresh closure or query bytes."""
    key = inputs["id"]
    try:
        c.require(not problem, problem)
        c.require(key in previous, "no receipt for selected unit")
        old = previous[key]
        c.require(old["status"] == "passed" and old["action"] in ("run", "reuse"), "failed baseline")
        c.string(old["origin"], c.SHA)
        for k, value in inputs.items():
            if k == "files":
                prior = old["inputs"][k]
                changed = sorted(n for n in prior.keys() | value.keys() if prior.get(n) != value.get(n))
                c.require(not changed, "changed sources: " + ", ".join(changed))
            else:
                c.require(old["inputs"][k] == value, f"changed {k}")
        if live:
            c.require(old["inputs"] == inputs, "different live input inventory")
        folder = base/key
        c.require(folder.resolve() == folder and check_artifacts(key, folder, old["inputs"]) == old["evidence"],
                  "changed baseline artifacts")
        return ("reuse", "live inputs and trusted artifacts match") if live else (
            "candidate", "pending fresh compilation, versions and query generation")
    except evidence.ERRORS as exc:
        return "run", str(exc)


def revision(root):
    if (root/".git").exists():
        commit = impact._git(root, "rev-parse", "HEAD").decode().strip()
        verify._clean(root, commit)
    else:
        commit = os.environ.get("SHA")
    c.string(commit, c.SHA)
    return commit


def versions(root, solver=None):
    lean = subprocess.check_output(["lean", "--version"], cwd=root, text=True, timeout=30).strip()
    pin = (root/"lean-toolchain").read_text().strip().split(":v")[-1]
    c.require(f"version {pin}," in lean, "wrong Lean toolchain")
    context = {"lean": lean, "python": sys.version}
    if solver:
        code = ("import json,sys; from importlib.metadata import version; "
                "print(json.dumps([version('z3-solver'),version('cvc5'),sys.version]))")
        z3, cvc, python = json.loads(subprocess.check_output([solver, "-c", code], cwd=root, timeout=40))
        packages = (root/"tools/solvers/requirements.txt").read_text().splitlines()
        c.require(f"z3-solver=={z3}" in packages and f"cvc5=={cvc}" in packages, "unpinned solver")
        lock = c.read(root/"tools/certificates/lock.json")
        context.update(z3=z3, cvc5=cvc, solver_python=python, ethos=lock["ethos"], cpc=lock["cvc5"])
    return context


@contextmanager
def isolated(directory):
    old = os.environ.get("LEAN_PATH")
    try:
        os.environ["LEAN_PATH"] = str(directory)
        yield
    finally:
        if old is None:
            os.environ.pop("LEAN_PATH")
        else:
            os.environ["LEAN_PATH"] = old


def prepare(root, scratch, compiled, inputs, solver, log):
    # Only fresh local modules and the pinned Lean distribution are visible.
    for path in compiled:
        dest = (scratch/path).with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["lean", "-o", dest, path], cwd=root, stdout=log,
                       stderr=subprocess.STDOUT, timeout=240, check=True)
    claims = {k:v["file"] for k,v in inputs.items() if v["kind"] == "theorem"}
    if claims:
        context = versions(root)
        graph = deps.extract(root, targets=claims)
        for name in claims:
            symbol = graph["symbols"][name]
            c.require(symbol["kind"] == "theorem" and symbol["bodyHash"], "missing theorem proof term")
            inputs[name].update(versions=context, closure=graph["targets"][name]["fingerprint"])
    queries = sorted(inputs.keys() - claims.keys())
    if queries:
        context = versions(root, solver)
        for profile in sorted({k.split("/")[0] for k in queries}):
            subprocess.run([sys.executable, WORKER, "emit", profile, scratch/profile], cwd=root,
                           stdout=log, stderr=subprocess.STDOUT, timeout=240, check=True)
        for key in queries:
            inputs[key].update(versions=context, query=evidence.digest(scratch/(key+".smt2")))
    return graph if claims else {}


def audit(root, key, folder, graph):
    target = graph["targets"][key]
    verify.write(folder/"closure.json", dict(id=key, **target, context=graph["context"]))
    code = f'import {target["module"]}\n#print axioms {key}\n'
    with (folder/"axioms.log").open("w") as log:
        subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], input=code, text=True,
                       stdout=log, cwd=root, check=True, timeout=120)


def execute(root, args, out, previous, problem, commit, compiled, inputs):
    base = args.receipt.resolve().parent if args.receipt else None
    solver = os.getenv("SOLVER_PYTHON", sys.executable)
    records, pending = {}, []
    with TemporaryDirectory() as tmp, isolated(tmp), (out/"build.log").open("wb") as log:
        scratch = Path(tmp)
        graph = prepare(root, scratch, compiled, inputs, solver, log)
        for key, binding in inputs.items():
            action, reason = decide(binding, previous, base, problem, live=True)
            folder = out/key
            folder.mkdir(parents=True)
            origin = commit
            if action == "reuse":
                old = previous[key]
                origin = old["origin"]
                for name in old["evidence"]["artifacts"]:
                    shutil.copyfile(base/key/name, folder/name)
            elif binding["kind"] == "theorem":
                audit(root, key, folder, graph)
            else:
                shutil.copyfile(scratch/(key+".smt2"), folder/"query.smt2")
                pending.append(key)
            records[key] = dict(inputs=binding, action=action, reason=reason, origin=origin)
        if pending:
            # One offline build of the locked Ethos and CPC sources per batch.
            subprocess.run([solver, WORKER, "check", args.archives.resolve(), out, *pending],
                           cwd=root, stdout=log, stderr=subprocess.STDOUT, check=True, timeout=7200)
        for key, row in records.items():
            artifacts = check_artifacts(key, out/key, inputs[key])
            if row["action"] == "reuse":
                c.require(previous[key]["evidence"] == artifacts, "receipt changed during copy")
            row.update(status="passed", evidence=artifacts)
    return records


def source_units(available, owners):
    """Collect every registered obligation of the selected properties, once."""
    chosen = {k: v for k, v in available.items() if set(owners).intersection(v["owners"])}
    covered = {owner for item in chosen.values() for owner in item["owners"]}
    c.require(set(owners) <= covered, "upstream property without proof units")
    return chosen


def selection(root, args):
    available = inventory(root)
    if not any(getattr(args, k, None) is not None for k in ("repository", "checkout", "base", "commit")):
        return select(available, args.theorem, args.query), {}
    from . import upstream_run
    c.require(args.repository and args.checkout and args.commit,
              "upstream selection requires --repository, --checkout and --commit")
    c.require(not args.theorem and not args.query, "manual selectors cannot narrow an upstream comparison")
    commit = revision(root)
    info = upstream_run.prepare(root, args.checkout, args.commit, args.base, args.repository, commit)
    source = info["source"]
    return source_units(available, source["recheck"]), dict(source=source, formal_revision=commit)


def run(root, args):
    c.require(args.command in ("plan", "verify"), "expected plan or verify")
    c.require(bool(args.receipt) == bool(args.receipt_sha256), "supply both --receipt and --receipt-sha256")
    selected, context = selection(root, args)
    compiled, inputs = dependencies(root, selected)
    previous, problem = baseline(args.receipt, args.receipt_sha256)
    if args.command == "plan":
        base = args.receipt.resolve().parent if args.receipt else None
        actions = {}
        for key, binding in inputs.items():
            action, reason = decide(binding, previous, base, problem)
            actions[key] = dict(action=action, reason=reason)
        return dict(scope=SCOPE, status="plan-only", units=actions, separate=GLOBAL, **context)
    c.require(args.output, "verify requires --output with a new directory")
    c.require(selected, "no registered proof units selected, use plan to inspect source coverage")
    commit = revision(root)
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    c.require(not any(out.iterdir()), "use a new, empty output directory")
    dest = out/"units.json"
    verify.write(dest, dict(status="pending"))
    try:
        static = plan.digest([compiled, inputs])
        records = execute(root, args, out, previous, problem, commit, compiled, inputs)
        c.require(revision(root) == commit and static == plan.digest(dependencies(root, selected)),
                  "inputs changed during verification")
        if context:
            c.require((selected, context) == selection(root, args), "upstream binding changed during verification")
        report = dict(scope=SCOPE, status="verified-selection", commit=commit, controller=plan.controller(),
                      units=records, separate=GLOBAL, baseline=args.receipt_sha256, **context)
        verify.write(dest, report)
        return dict(scope=SCOPE, status=report["status"], commit=commit, receipt=str(dest),
                    receipt_sha256=evidence.digest(dest), separate=GLOBAL, **context,
                    units={key:{f: r[f] for f in ("action","origin","reason","status")} for key,r in records.items()})
    except BaseException:
        verify.write(dest, dict(status="failed", commit=commit))
        raise


def arguments(parser, action="command"):
    parser.add_argument(action, choices=("plan", "verify"))
    parser.add_argument("--repository", help="select all proof units affected at the registered upstream pin")
    parser.add_argument("--checkout", type=Path, help="upstream Git history")
    parser.add_argument("--commit", help="registered upstream revision")
    parser.add_argument("--base", help="upstream base revision, defaults to the target's first parent")
    parser.add_argument("--theorem", action="append", default=[])
    parser.add_argument("--query", action="append", default=[])
    parser.add_argument("--receipt", type=Path)
    parser.add_argument("--receipt-sha256")
    parser.add_argument("--archives", type=Path, default=ROOT/".work/certificates/archives")
    parser.add_argument("--output", type=Path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    arguments(parser)
    args = parser.parse_args()
    try:
        print(json.dumps(run(ROOT, args), sort_keys=True, indent=2))
    except evidence.ERRORS as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
