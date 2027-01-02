"""Plan project checks and Lean claim audits over two immutable Git trees."""
import argparse
from collections import defaultdict
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import tomllib

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import check_imports
from tools.reports import contract, evidence, impact, plan, properties, verify

# Component paths and shared consumers come from the registry. Extra paths are
# staged checks and compositions which have no standalone component.
EXTRA = {
    "Composition/Hyperliquid": "hyperliquid",
    "Claims/Balance.lean": "ziren", "Claims/Memory.lean": "ziren",
    "Claims/Chain.lean": "ziren", "tests/Execution": "ziren",
}
PROJECT = {
    "bitcoin-stark": ["check-bitcoin"],
    "fleet": ["check-fleet", "check-fleet-recovery"],
    "goat": ["check-bitvm", "check-contract-proofs", "check-settlement", "check-goat-principal"],
    "goat-native": ["check-goat-mainnet"],
    "hyperliquid": ["check-hyperliquid-funding", "check-hyperliquid-margin",
                    "check-hyperliquid-liquidation", "check-hyperliquid-replay"],
    "metis": ["check-metis-bridge", "check-metis-erc20", "check-metis-principal",
              "check-metis-settlement", "check-zkm-contracts"],
    "plonky3": [],  # The arithmetic projection is checked in the Lean audit.
    "ziren": ["check-vm", "check-recursion-programs", "check-recursion-machine", "check-composition"],
}
VM = "Projects/Ziren/ZkmCoreMachine/"
# These components stage generated modules outside the Lake graph.
STAGED = {"Trace": "check-vm-rows", "Memory": "check-vm-memory", "Step": "check-vm-step",
          "Receivers": "check-vm-receivers", "CPU": "check-vm-cpu", "Alu": "check-vm-alu",
          "Lookup": "check-vm-lookup", "Syscall": "check-vm-syscall",
          "Integer": "check-vm-integer", "Precompile": "check-vm-precompile"}


def ownership():
    projects, components = contract.discover(ROOT/"registry", contract.read(ROOT/"sources.json"))
    contract.require(set(projects) == set(PROJECT), "Project registry and check targets disagree")
    paths = defaultdict(set)
    for key, project in projects.items():
        for component in contract.pins(project, components):
            paths[components[component]["path"]].add(key)
    for path, project in EXTRA.items():
        paths[path].add(project)
    return paths


def owners(paths, name):
    return {key for path, keys in paths.items() if name == path or name.startswith(path + "/")
            for key in keys}


def declarations():
    config = tomllib.loads((ROOT/"claims.toml").read_text())
    contract.require(set(config["allowed_axioms"]) <= evidence.AXIOMS, "Unexpected trust policy")
    sites = defaultdict(set)
    for f in (ROOT/"Claims").rglob("*.lean"):
        for n in re.findall(r"^(?:public )?(?:theorem|lemma|alias)\s+([\w.']+)", f.read_text(), re.M):
            sites[n.split(".")[-1]].add(f.relative_to(ROOT).as_posix())
    found = {}
    for name in config["claims"]:
        places = sites[name.split(".")[-1]]
        contract.require(len(places) == 1 and re.fullmatch(r"[\w.']+", name),
                         f"Cannot uniquely locate exported claim {name}")
        found[name] = next(iter(places))
    expected = (ROOT/"tests/Audit.lean").read_text().splitlines()
    contract.require(sorted(s for s in expected if s.strip()) ==
                     sorted(["import Claims", *("#print axioms "+n for n in found)]),
                     "Public claim audit inventory differs")
    # Some properties have their own audit scripts rather than a row in Audit.lean.
    for prop in properties.load(ROOT).values():
        for name in prop["claims"]:
            site = found.setdefault(name, prop["declaration"])
            contract.require(site == prop["declaration"], f"Claim declaration mismatch {name}")
    return found


def graph(root, commit):
    """Parse Lean headers of the exact revision. Never execute either tree's scripts."""
    blobs = {}
    for entry in impact._git(root, "ls-tree", "-rlz", commit).split(b"\0")[:-1]:
        meta, name = entry.split(b"\t", 1)
        if not name.endswith(b".lean") or name.split(b"/")[0] not in (
                b"Projects", b"Claims", b"Composition", b"Lib"):
            continue
        mode, _, sha, size = meta.split()
        path = Path(name.decode())
        contract.require(mode == b"100644" and not path.is_absolute() and ".." not in path.parts
                         and "\n" not in str(path), "Unsupported Lean input")
        blobs[path] = sha, int(size)
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        for path, body in impact._read_blobs(root, blobs):
            (tmp/path).parent.mkdir(parents=True, exist_ok=True)
            (tmp/path).write_bytes(body)
        return {str(f): {m.replace(".", "/")+".lean" for m in imports}
                for f, imports in check_imports.headers(tmp, sorted(blobs))}


def closure(edges, roots):
    seen, todo = set(), list(roots)
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(edges.get(name, ()))
    return seen


def select(delta, paths, sites, graphs, project=None):
    """Use both import graphs, including edges removed by renames or deletions."""
    changes = set(impact._files(delta))
    modules, jobs, reasons, selected = set(), set(), set(), set()
    evidence_tasks = {}
    for row in delta["properties"]:
        selected.add(row["project"])
        evidence_tasks[row["id"]] = row["obligations"]
        if row["id"] in plan.COMMANDS:
            jobs.add(plan.COMMANDS[row["id"]])
        else:
            reasons.add(f"Unregistered property check {row['id']}")
    if delta.get("generated"):
        jobs.add("check-generated-rebuild")
    if project:
        contract.require(project in PROJECT, f"Unknown project {project}")
        selected.add(project)
        jobs.update(PROJECT[project])
    bindings = defaultdict(set)
    for edges in graphs:
        for file in set(sites.values()) | {f for f in edges if f.startswith("Claims/")}:
            inputs = closure(edges, [file])
            for item in inputs:
                bindings[file].update(owners(paths, item))
            if inputs & changes:
                modules.add(file)
    for name in changes:
        if name.endswith((".md", ".rst")):
            continue
        scope = owners(paths, name) | bindings.get(name, set())
        if not scope:
            reasons.add(f"Shared or unknown dependency {name}")
        selected.update(scope)
        if name.startswith(VM):
            chip = name[len(VM):].split("/")[0]
            if chip in STAGED:
                jobs.add(STAGED[chip])
        if not name.endswith(".lean") and not name.startswith(tuple(VM+k+"/" for k in STAGED)):
            for key in scope:
                jobs.update(PROJECT[key])
    for file in modules:
        selected.update(bindings[file])
    for msg in delta["unknown"]:
        # zf only knows the property subset. A registry root also covers
        # project-only inputs such as the generated Ziren machine stages.
        prefix = "Unmapped local file: "
        path = msg.removeprefix(prefix)
        if not msg.startswith(prefix) or path not in changes or not (
                owners(paths, path) or bindings.get(path)):
            reasons.add(msg)
    if project:
        modules.update(k for k, v in bindings.items() if project in v)
    names = {n for n, f in sites.items() if f in modules}
    for targets in evidence_tasks.values():
        names.update(targets["public_theorems"])
    if not names <= sites.keys():
        reasons.add("Removed public theorem")
    # A changed proof outside all claim closures still needs its component checker.
    if not project:
        covered = set().union(*(closure(edges, {sites[n] for n in names if n in sites})
                                for edges in graphs))
        for name in changes - covered:
            if name.endswith(".lean") and not name.startswith(tuple(VM+k+"/" for k in STAGED)):
                scope = owners(paths, name) | bindings.get(name, set())
                checks = {goal for key in scope for goal in PROJECT[key]}
                if not checks:
                    reasons.add(f"No check registered for {name}")
                jobs.update(checks)
    if selected and not names and not jobs:
        reasons.add("No executable proof or component check")
    if reasons:
        selected, names, jobs = set(PROJECT), set(sites), {"check-all"}
    return dict(base=delta["base"], candidate=delta["commit"], changes=sorted(changes),
                projects=sorted(selected), claims=sorted(names),
                modules=sorted({sites[n] for n in names}), invalidated_evidence=evidence_tasks,
                targets=sorted(jobs), fallback=sorted(reasons),
                provenance={r["id"]: r["reasons"] for r in delta["properties"]})


def prepare(project=None):
    head = impact._git(ROOT, "rev-parse", "HEAD").decode().strip()
    target = impact._resolve(ROOT, os.environ.get("CANDIDATE") or head)
    verify._clean(ROOT, target)
    paths, sites = ownership(), declarations()
    if project:
        delta = dict(base=None, commit=head, changes=[], properties=[], unknown=[])
        return select(delta, paths, sites, [graph(ROOT, head)], project)
    delta = impact.analyze(ROOT, target, base=os.environ.get("BASE") or None)
    if delta.get("base") == target:
        delta["unknown"].append("Identical candidate and comparison base")
    graphs = []
    if not delta["base"] or any("Git " in w for w in delta["unknown"]):
        delta["unknown"].append("Missing comparison base")
    else:
        try:
            graphs = [graph(ROOT, rev) for rev in {head, delta["base"]}]
        except (OSError, ValueError, subprocess.CalledProcessError) as e:
            delta["unknown"].append(f"Cannot reconstruct import graph {e}")
    return select(delta, paths, sites, graphs)


def run(doc):
    env = verify._make_env(doc["candidate"])
    if not doc["fallback"] and doc["claims"]:
        modules = [p.removesuffix(".lean").replace("/", ".") for p in doc["modules"]]
        subprocess.run(["lake", "build", *("+"+m for m in modules)], cwd=ROOT, check=True, env=env)
        program = "\n".join(["import "+m for m in modules] +
                            ["#print axioms "+n for n in doc["claims"]])+"\n"
        output = subprocess.check_output(["lake", "env", "lean", "--stdin"], input=program,
                                         cwd=ROOT, text=True, env=env)
        rows = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
                          output, re.M)
        contract.require([n for n,_ in rows] == doc["claims"], "Incomplete axiom audit")
        allowed = set(tomllib.loads((ROOT/"claims.toml").read_text())["allowed_axioms"])
        for name, axioms in rows:
            contract.require(set(filter(None, axioms.split(", "))) <= allowed, f"Bad axiom in {name}")
        print(output, end="")
    if doc["targets"]:
        subprocess.run(["make", *doc["targets"]], cwd=ROOT, check=True, env=env)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("fast", "plan", "impact", "project"))
    args = parser.parse_args()
    if args.mode == "fast":
        ownership()
        targets = set(re.findall(r"^([a-z][a-z0-9-]*):", (ROOT/"Makefile").read_text(), re.M))
        missing = (set(STAGED.values()) | set(plan.COMMANDS.values()) |
                   {rule for goals in PROJECT.values() for rule in goals}) - targets
        contract.require(not missing, f"Missing verification targets {sorted(missing)}")
        print(f"PASS {len(PROJECT)} projects, {len(properties.load(ROOT))} properties, "
              f"{len(declarations())} public and property claims")
        return
    project = os.environ.get("PROJECT") if args.mode == "project" else None
    contract.require(args.mode != "project" or project, "Specify PROJECT=<registry id>")
    doc = prepare(project)
    print(json.dumps(doc, sort_keys=True, indent=2), flush=True)
    if args.mode != "plan":
        run(doc)


if __name__ == "__main__":
    main()
