"""Build the exact ZirenDet import closure for the generated chip files.

Run in the pinned Lake environment. The caller supplies the vendored
ZirenDet/lean4 tree and a separate writable directory. All imports, tactics
and proof bodies are copied byte for byte.
"""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOTS = ("ZirenDet.Basic", "ZirenDet.Tactic.Replay", "ZirenDet.Proof.GadgetProofs")
AUDIT = Path(__file__).resolve().parent / "library/Audit.lean"
ADMISSION = re.compile(r"declaration uses ['‘`]sorry|sorryAx|PICUS_OPEN|goal admitted")


def module_path(name):
    return Path(*name.split(".")).with_suffix(".lean")


def prepare(source, build, *, audit_only=False):
    graph = {}
    todo = list(ROOTS)
    while todo:
        name = todo.pop()
        if name in graph:
            continue
        rel = module_path(name)
        path = build / rel
        if audit_only:
            if path.read_bytes() != (source / rel).read_bytes() or not path.with_suffix(".olean").is_file():
                raise RuntimeError(f"Missing or stale build for {name}")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source / rel, path)
        dependencies = [line.split()[1] for line in path.read_text().splitlines()
                        if line.startswith("import ZirenDet.")]
        graph[name] = dependencies
        todo.extend(dependencies)
    return graph


def environment(build):
    paths = os.pathsep.join([str(build), os.environ["LEAN_PATH"]])
    return dict(os.environ, LEAN_PATH=paths)


def compile_library(build, graph, jobs):
    env = environment(build)
    logs = build / "library-logs"
    logs.mkdir(exist_ok=True)

    def compile_one(name):
        rel = module_path(name)
        print("Building", name, flush=True)
        log = logs / f"{name}.log"
        with log.open("w") as out:
            proc = subprocess.run(["lean", "-j1", "-o", rel.with_suffix(".olean"), rel],
                                  env=env, cwd=build, stdout=out, stderr=subprocess.STDOUT)
        if proc.returncode or ADMISSION.search(log.read_text()):
            print(log.read_text(), file=sys.stderr)
            raise RuntimeError(f"Failed to build {name}. See {log}")
        print("Built", name, flush=True)

    order = TopologicalSorter(graph)
    order.prepare()
    pending = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while order.is_active():
            for name in order.get_ready():
                pending[pool.submit(compile_one, name)] = name
            for task in wait(pending, return_when=FIRST_COMPLETED).done:
                task.result()
                order.done(pending.pop(task))


def audit(build, graph):
    output = subprocess.run(["lean", "-j1", AUDIT], cwd=build, env=environment(build),
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(output.stdout, end="", flush=True)
    found = set(re.findall(r"^(ZirenDet\.[\w.]+) \d+$", output.stdout, re.M))
    marker = rf"^ZIREN_LIBRARY_AUDIT {len(graph)} [1-9]\d*$"
    if output.returncode or found != set(graph) or not re.search(marker, output.stdout, re.M):
        raise RuntimeError("ZirenDet library axiom audit failed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="vendored ZirenDet/lean4 directory")
    parser.add_argument("build", type=Path, help="isolated destination for Lean sources and oleans")
    parser.add_argument("--jobs", type=int, default=2)
    actions = parser.add_mutually_exclusive_group()
    actions.add_argument("--prepare-only", action="store_true", help="copy sources without building")
    actions.add_argument("--audit-only", action="store_true", help="audit an existing local build")
    args = parser.parse_args()
    build = args.build.resolve()
    graph = prepare(args.source.resolve(), build, audit_only=args.audit_only)
    print(f"Prepared {len(graph)} ZirenDet modules in {build}", flush=True)
    if not args.prepare_only:
        if not args.audit_only:
            compile_library(build, graph, args.jobs)
        audit(build, graph)


if __name__ == "__main__":
    main()
