"""Run registered checks on a clean, trusted checkout. Never execute plan strings."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

from . import contract as c, impact, lean_dependencies as deps, local_symbols, plan, properties


def _clean(root, commit):
    c.require(impact._git(root, "rev-parse", "HEAD").decode().strip() == commit, "check out target first")
    c.require(not impact._git(root, "status", "--porcelain", "--untracked-files=normal"),
              "verification requires a clean checkout")


def _make_env(commit):
    # A caller's dry run, ignore-errors mode or injected makefile can turn a
    # failing target into a successful process with non-empty output.
    excluded = {"MAKEFLAGS", "MFLAGS", "GNUMAKEFLAGS", "MAKEFILES", "MAKELEVEL",
                "MAKE", "MAKEOVERRIDES", "MAKE_RESTARTS"}
    return dict({k:v for k,v in os.environ.items() if k not in excluded}, SHA=commit)


def _env(root):
    def version(program):
        return subprocess.check_output([program, "--version"], cwd=root, text=True, timeout=40).strip()
    return {**{k: version(k) for k in ("lean", "lake", "make", "git", "cargo", "rustc", "forge")},
            "python": sys.version, "platform": sys.platform}


def _audit(root, catalog, folder):
    modules = sorted({v.removesuffix(".lean").replace("/", ".") for v in deps.claims(root).values()})
    with (folder/"build.log").open("wb") as log:
        subprocess.run(["lake", "build", *("+"+m for m in modules)], cwd=root,
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    names = sorted(deps.claims(root))
    code = "\n".join([*("import "+m for m in modules), *("#print axioms "+n for n in names)])+"\n"
    output = subprocess.check_output(["lake","env","lean","-DwarningAsError=true","--stdin"],
                                     cwd=root, input=code, text=True, timeout=180)
    (folder/"axioms.log").write_text(output)
    from .evidence import AXIOMS
    rows = re.findall(r"^'([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
                      output, re.M)
    c.require([name for name,_ in rows] == names, "incomplete axiom inventory")
    audit = {name: sorted(filter(None, raw.split(", "))) for name,raw in rows}
    c.require(all(set(a) <= AXIOMS for a in audit.values()), "unapproved axiom")
    old = os.environ.get("LEAN_PATH")
    try:
        os.environ["LEAN_PATH"] = subprocess.check_output(
            ["lake","env","printenv","LEAN_PATH"], cwd=root, text=True).strip()
        graph = deps.extract(root)
    finally:
        if old is None:
            os.environ.pop("LEAN_PATH", None)
        else:
            os.environ["LEAN_PATH"] = old
    c.require(all(graph["symbols"][n]["bodyHash"] for n in names), "missing theorem body")
    (folder/"graph.json").write_text(json.dumps(graph, sort_keys=True)+"\n")
    return {k:{n:dict(axioms=audit[n], closure=graph["targets"][n]["fingerprint"])
               for n in p["claims"]} for k,p in catalog.items()}


def write(path, obj):
    with TemporaryDirectory(dir=path.parent) as tmp:
        staged = Path(tmp)/"out"
        staged.write_text(json.dumps(obj, sort_keys=True, indent=2)+"\n")
        staged.replace(path)


def live_audit(root, catalog, out):
    context = _env(root)
    proofs = _audit(root, catalog, out)
    c.require(plan.valid_environment(context) and proofs.keys() == catalog.keys()
              and all(plan.valid_proofs(proofs[k], p["claims"]) for k,p in catalog.items()),
              "invalid live audit or toolchain")
    graph = (out/"graph.json").read_bytes()
    live = dict(environment=context, proofs=proofs, graph=json.loads(graph))
    return live, sha256(graph).hexdigest()


def audit(root, args):
    """Build only the claim graph. This output cannot serve as a successful task receipt."""
    commit = impact._git(root, "rev-parse", "HEAD").decode().strip()
    if args.commit:
        c.require(commit == impact._resolve(root, args.commit), "check out the audit target first")
    _clean(root, commit)
    out = (args.output or root/".work/property-audits"/commit).resolve()
    out.mkdir(parents=True, exist_ok=True)
    c.require(not (out/"receipt.json").exists(), "separate audit and verification directories")
    dest = out/"audit.json"
    write(dest, {"status":"pending"})
    try:
        live, graph_hash = live_audit(root, properties.load(root), out)
        _clean(root, commit)
        result = dict(scope=plan.AUDIT, status="audited", commit=commit,
                      controller=plan.controller(), graph=graph_hash,
                      environment=live["environment"], proofs=live["proofs"])
        result["checksum"] = plan.digest(result)
        write(dest, result)
        return dict(result, audit=str(dest), audit_sha256=sha256(dest.read_bytes()).hexdigest())
    except BaseException:
        write(dest, {"status":"failed", "commit":commit})
        raise


def run(root, args):
    start = monotonic()
    commit = impact._git(root, "rev-parse", "HEAD").decode().strip()
    _clean(root, commit)
    if getattr(args, "repository", None):
        from . import upstream_run
        info = upstream_run.prepare(root, args.checkout, args.commit, args.base, args.repository, commit)
        destdir = root/".work/upstream-checks"/commit/info["source"]["base"]/info["source"]["target"]
    else:
        c.require(not getattr(args, "checkout", None), "specify an upstream repository")
        if args.commit:
            c.require(commit == impact._resolve(root, args.commit), "check out the requested target first")
        info = impact.analyze(root, commit, base=args.base)
        info["syntax"] = local_symbols.enrich(root, info)
        destdir = root/".work/property-checks"/commit
    out = (args.output or destdir).resolve()
    base = info["base"] if re.fullmatch(c.SHA, info["base"] or "") else "unknown"
    baseline = args.receipt or root/".work/property-checks"/base/"receipt.json"
    c.require(out != baseline.resolve().parent, "separate output from the baseline receipt")
    out.mkdir(parents=True, exist_ok=True)
    c.require(not (out/"audit.json").exists(), "separate audit and verification directories")
    dest = out/"receipt.json"
    write(dest, {"status":"pending"})
    try:
        catalog = properties.load(root)
        c.require(catalog.keys() == plan.COMMANDS.keys() and all(
            p["command"] == "make "+plan.COMMANDS[k] for k,p in catalog.items()),
            "unsupported check inventory")
        live, graph_hash = live_audit(root, catalog, out)
        context, proofs = live["environment"], live["proofs"]
        schedule = plan.plan(root, info, force=args.full, receipt=baseline, expected=args.receipt_sha256, live=live)
        keys = plan.inputs(root, commit, catalog)
        c.require({row["id"] for row in schedule["tasks"][1:]} == catalog.keys(), "plan mismatch")
        analysis = monotonic()-start
        checks = {}
        for row in schedule["tasks"][1:]:
            key = row["id"]
            path = out/(key+".log")
            c.require(not path.is_symlink(), "unexpected log symlink")
            then = monotonic()
            if row["action"] == "run":
                with path.open("wb") as log:
                    subprocess.run(["make", plan.COMMANDS[key]], cwd=root, env=_make_env(commit), stdout=log,
                                   stderr=subprocess.STDOUT, check=True)
                origin = commit
            else:
                source = plan.read_receipt(baseline, info["base"], args.receipt_sha256)
                c.require(source["environment"] == context, "baseline environment changed")
                previous = source["checks"][key]
                c.require(previous["inputs"] == keys[key] and previous["proofs"] == proofs[key],
                          "baseline changed during verification")
                shutil.copyfile(baseline.parent/path.name, path)
                c.require(previous["log"] == sha256(path.read_bytes()).hexdigest(), "log changed")
                origin = previous["origin"]
            c.require(path.stat().st_size > 0, f"empty verification log for {key}")
            checks[key] = dict(action=row["action"], origin=origin, status="passed", exit=0, inputs=keys[key],
                               proofs=proofs[key], command=row["command"], log=sha256(path.read_bytes()).hexdigest(),
                               seconds=round(monotonic()-then, 4))
        _clean(root, commit)
        report = dict(scope=plan.SCOPE, status="passed", environment=context, checks=checks,
                      commit=commit, base=info["base"], graph=graph_hash, controller=plan.controller(), plan=schedule,
                      impact=info["status"], analysis_seconds=round(analysis, 4), seconds=round(monotonic()-start, 4))
        if "source" in info:
            report["source"] = info["source"]
        report["checksum"] = plan.digest(report)
        write(dest, report)
        return dict(report, receipt=str(dest), receipt_sha256=sha256(dest.read_bytes()).hexdigest())
    except BaseException:
        write(dest, {"status":"failed","commit":commit})
        raise
