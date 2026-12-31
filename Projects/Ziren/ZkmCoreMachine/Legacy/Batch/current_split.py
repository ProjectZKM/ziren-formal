"""Pinned Picus module splitting for large determinism proofs."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from heapq import heappop, heappush
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

from current import UNSOUND, digest, require, run_one, stage

SPLIT = {
    "Bls12381AddAssign",
    "Bls12381Decompress",
    "Bls12381DoubleAssign",
    "Bls12381FpOpAssign_is_add",
    "Bls12381FpOpAssign_is_mul",
    "Bls12831Fp2AddSubAssign",
    "Bls12831Fp2MulAssign",
    "Bn254AddAssign",
    "Bn254DoubleAssign",
    "Bn254Fp2AddSubAssign",
    "Bn254Fp2MulAssign",
    "Bn254FpOpAssign_is_add",
    "Bn254FpOpAssign_is_mul",
    "EdAddAssign",
    "EdDecompress",
    "KeccakSpongeControl",
    "MiscInstrs_is_ins",
    "Secp256k1AddAssign",
    "Secp256k1Decompress",
    "Secp256k1DoubleAssign",
    "Secp256r1AddAssign",
    "Secp256r1Decompress",
    "Secp256r1DoubleAssign",
    "SysLinux",
    "U256XU2048Mul",
}


def split(lean4, pins, job):
    import split_interface
    folder, row, timeout = job
    dest = folder / "split"
    dest.mkdir()
    with (dest / "prepare.log").open("w") as log:
        subprocess.run([sys.executable, "-B", lean4 / "check/check.py", "--no-build",
                        folder / "Current.lean", dest, "Replay"], check=True,
                       env=dict(os.environ, PICUS_HINTS="0"), stdout=log, stderr=subprocess.STDOUT)
    split_interface.verify(pins, folder / "Current.lean", dest / "Replay", row["name"])
    (dest / "logs").mkdir()
    p = dest / "Replay/P.lean"
    p.write_text(stage(p.read_text()))


def plan(job):
    folder, row, timeout = job
    dest = folder / "split"
    inventory = json.loads((dest / "inventory.json").read_text())
    require(inventory["theorems"] == [row["name"]] and
            inventory["source_sha256"] == row["source_sha256"], "Changed split input")
    graph = {}
    sources = {}
    for path in sorted((dest / "Replay").glob("*.lean")):
        if path.stem == "Check":
            continue
        text = path.read_text()
        require(not re.search(r"\b(sorry|sorryAx|admit|axiom|picus_safe|native_decide)\b", text),
                f"Unexpected admission in {path}")
        sources[path.stem] = digest(text)
        graph[path.stem] = set(re.findall(r"^import Replay\.(\w+)$", text, re.M))
    require("P" in graph and set.union(*graph.values()) <= graph.keys(), "Broken import graph")
    row["parts_sha256"] = digest(json.dumps(sources, sort_keys=True))
    facade = "".join(f"import Replay.{name}\n" for name in sorted(graph))
    (dest / "Current.lean").write_text(facade)
    (dest / "Check.lean").write_text((folder / "Check.lean").read_text())
    return graph


def compile_part(job, module):
    folder, row, timeout = job
    dest = folder / "split"
    rel = Path("Replay", module)
    log = dest / "logs" / (module + ".log")
    env = dict(os.environ, LEAN_PATH=str(dest) + os.pathsep + os.environ["LEAN_PATH"],
               LEAN_NUM_THREADS="1")
    with log.open("w") as out:
        try:
            proc = subprocess.run(["lean", "-j1", "--tstack=4000000", "-o",
                                   rel.with_suffix(".olean"), rel.with_suffix(".lean")],
                                  cwd=dest, env=env, timeout=timeout,
                                  stdout=out, stderr=subprocess.STDOUT)
        except subprocess.TimeoutExpired:
            return "timeout", f"{module} exceeded {timeout} seconds"
    text = log.read_text(errors="replace")
    if proc.returncode or UNSOUND.search(text) or not (dest / rel.with_suffix(".olean")).is_file():
        reason = next((line for line in text.splitlines() if UNSOUND.search(line)),
                      f"Lean exited with code {proc.returncode}")
        return "error", f"{module}: {reason[:280]}"
    return None


def finalize(job, parts, start, problem=None):
    folder, row, timeout = job
    dest = folder / "split"
    row.update(split=True, parts=parts)
    if problem:
        row.update(status=problem[0], reason=problem[1], axioms=[])
    else:
        wrapper = digest((dest / "Current.lean").read_text())
        result = run_one((dest, dict(row, source_sha256=wrapper), timeout))
        row.update(result, source_sha256=row["source_sha256"], facade_sha256=wrapper)
    row["seconds"] = round(time.monotonic() - start, 1)
    (folder / "result.json").write_text(json.dumps(row, indent=2) + "\n")
    print("SPLIT_END", row["name"], row["status"], flush=True)
    return row


def capacity(workers, limit_file, reserve, meminfo=Path("/proc/meminfo")):
    """A lower cap affects new submissions only. Existing Lean processes keep their outputs."""
    limit = workers
    if limit_file is not None:
        limit = int(limit_file.read_text(encoding="ascii").strip())
        require(1 <= limit <= workers, "Worker limit outside configured range")
    if reserve:
        available = re.search(r"^MemAvailable:\s+(\d+) kB$", meminfo.read_text(), re.M)
        require(available, "Cannot determine available memory")
        if int(available[1]) < reserve * 1024**2:
            return 0
    return limit


def batch(jobs, lean4, pins, workers, init, *, limit_file=None, reserve=0):
    """Share one worker limit between direct proofs and every split module."""
    graph = {}
    parts = {}
    for i, job in enumerate(jobs):
        if job[1]["module"] in SPLIT:
            split(lean4, pins, job)
            modules = plan(job)
            parts[i] = len(modules)
            for part, deps in modules.items():
                graph[i, part] = [(i, dep) for dep in deps]
            graph[i, None] = [(i, part) for part in modules]
        else:
            graph[i, None] = []

    order = TopologicalSorter(graph)
    order.prepare()
    pending, problems, started = {}, {}, {}
    ready, rows = [], []
    with ThreadPoolExecutor(max_workers=workers, initializer=init) as pool:
        while order.is_active():
            for i, part in order.get_ready():
                # Start all preludes and a first wave of large direct proofs.
                # Interleave pieces of different splits before smaller proofs.
                if part == "P":
                    priority = (0, "")
                elif part is None:
                    priority = (1 if i in parts or i < workers // 2 else 3, "")
                else:
                    priority = (2, part)
                heappush(ready, (priority, i, part))
            limit = capacity(workers, limit_file, reserve)
            if limit == 0 and not pending:
                raise RuntimeError("Insufficient available memory even with all replay workers idle")
            while ready and len(pending) < limit:
                _, i, part = heappop(ready)
                started.setdefault(i, time.monotonic())
                if part and i in problems:
                    # A failed dependency rejects the theorem. Do not run its consumers.
                    order.done((i, part))
                    continue
                if part is not None:
                    task = pool.submit(compile_part, jobs[i], part)
                elif i in parts:
                    task = pool.submit(finalize, jobs[i], parts[i], started[i], problems.get(i))
                else:
                    task = pool.submit(run_one, jobs[i])
                pending[task] = i, part
            if not pending:
                continue
            # Re-read a raised cap even while the running jobs are long-lived.
            interval = 2 if ready and (limit_file or reserve) else None
            for task in wait(pending, timeout=interval, return_when=FIRST_COMPLETED).done:
                i, part = pending.pop(task)
                result = task.result()
                if part is None:
                    rows.append(result)
                elif result:
                    problems.setdefault(i, result)
                order.done((i, part))
    return sorted(rows, key=lambda row: row["name"])
