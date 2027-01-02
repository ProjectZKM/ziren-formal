"""Replay current generated determinism proofs, one namespace per Lean process."""
import argparse
from contextlib import redirect_stdout
from hashlib import file_digest, sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import tempfile

import counted
import current_inputs as inputs
import library

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "library"))
from proof_only import stage

OMIT = {"Byte", "Program", "Range", "ShaCompressControl", "ShaExtendControl",
        "Global", "KeccakSponge"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CLOSED = re.compile(r"^'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$", re.M)
UNSOUND = re.compile(r"declaration uses ['‘`]sorry|sorryAx|PICUS_OPEN|goal admitted|: error")


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(s):
    return sha256(s.encode()).hexdigest()


def object_digest(folder):
    path = folder / "Current.olean"
    require(path.is_file(), "Missing Lean object")
    with path.open("rb") as obj:
        return file_digest(obj, "sha256").hexdigest()


def modules(text):
    parsed = {}
    for match in re.finditer(r"^namespace (\w+)\n", text, re.M):
        key = match[1]
        end = text.index(f"\nend {key}\n", match.end())
        require(key not in parsed, f"Duplicate namespace {key}")
        parsed[key] = text[match.end():end]
    return parsed


def strict(body):
    """Retain the generated proof search. Fail if all alternatives fail."""
    marker = "  picus_safe (\n"
    require(body.count(marker) == 1 and body.count("theorem deterministic\n") == 1,
            "Unexpected replay grammar")
    prefix, rest = body.split(marker)
    proof, suffix = rest.split("\n  )\n", 1)
    require(not suffix.strip(), "Unexpected trailing declaration")
    text = re.sub(r"\bsorry\b", "fail", prefix + proof + "\n" + suffix)
    require(not re.search(r"\b(?:sorry|sorryAx|admit|axiom|picus_safe|native_decide)\b", text),
            "Unexpected admission")
    return text


def source(chip, text, module, body, parts=None):
    outer = "ZirenDet.Chips." + chip
    head = text[:text.index(f"namespace {outer}\n")] + f"namespace {outer}\n\nopen ZirenDet\n"
    if parts is None:
        parts = modules(text)
    keep = {k: v for k, v in parts.items() if "\nopaque rel " in v}
    keep[module] = body
    sections = "".join(f"\nnamespace {key}\n{part}\nend {key}\n" for key, part in keep.items())
    full = head + sections + f"\nend {outer}\n"
    require("sorry" not in full and "picus_safe" not in full, "Unexpected admission in module")
    return stage(full)


def audited_axioms(log, name):
    found = CLOSED.findall(log)
    require(not UNSOUND.search(log) and len(found) == 1 and found[0][0] == name,
            f"Missing, duplicated or invalid audit for {name}")
    axioms = sorted(a.strip() for a in found[0][1].split(",") if a.strip())
    require(set(axioms) <= ALLOWED, f"Unexpected axiom for {name}")
    return axioms


def failure(log, code):
    evidence = next((line for line in log.splitlines() if UNSOUND.search(line)), "")
    return evidence[:320] or f"Lean exited with code {code}"


# On Lean v4.37.0 `grind` can close a goal with a ring certificate that the kernel rejects only
# by exhausting its stack. Lean v4.35.0 gave up on those goals and `first` took the next attempt.
# Checking declarations synchronously turns the rejection into a failure of that attempt instead
# of an error reported after the proof. The rejection takes time proportional to the thread
# stack (about 650 s at the former 4 GB, 5 s at 64 MB), so the stack is smaller as well.
LEAN = ["lean", "-j1", "--tstack=65536", "-DElab.async=false"]


def run_one(job):
    folder, row, timeout = job
    before = time.monotonic()
    name = row["name"]
    env = dict(os.environ, LEAN_PATH=str(folder) + os.pathsep + os.environ["LEAN_PATH"],
               LEAN_NUM_THREADS="1")
    status, axioms = "pass", []
    print("START", name, flush=True)
    try:
        for label, args, seconds in [("build", ["-o", "Current.olean", "Current.lean"], timeout),
                                     ("audit", ["Check.lean"], 120)]:
            log = folder / (label + ".log")
            with log.open("w") as out:
                result = subprocess.run([*LEAN, *args],
                                        stdout=out, stderr=subprocess.STDOUT,
                                        cwd=folder, env=env, timeout=seconds)
            text = log.read_text(errors="replace")
            if result.returncode or UNSOUND.search(text):
                status = "error" if label == "build" else "audit"
                row["reason"] = failure(text, result.returncode)
                break
            if label == "build":
                compiled = object_digest(folder)
            if label == "audit":
                axioms = audited_axioms(text, name)
                require(object_digest(folder) == compiled, "Lean object changed during audit")
    except subprocess.TimeoutExpired:
        status = "timeout"
        row["reason"] = f"{label} exceeded {seconds} seconds"
    except ValueError as err:
        status = "audit"
        row["reason"] = str(err)
    if digest((folder / "Current.lean").read_text()) != row["source_sha256"]:
        status, row["reason"] = "audit", "Source changed during replay"
    if status == "pass":
        row["object_sha256"] = compiled
    row.update(status=status, seconds=round(time.monotonic() - before, 1), axioms=axioms)
    (folder / "result.json").write_text(json.dumps(row, indent=2) + "\n")
    print("END", name, status, row["seconds"], flush=True)
    return row


def prepare(archive, generated, dest, timeout):
    chips = sorted(p.stem for p in archive.glob("*.lean") if p.stem not in OMIT)
    require(len(chips) == 55, "Expected 55 historical chip names")
    jobs = []
    for chip in chips:
        filename = chip + ".lean"
        text = (generated / filename).read_text()
        data = modules(text)
        claims = {k: v for k, v in data.items() if "theorem deterministic\n" in v}
        historical = modules((archive / filename).read_text())
        previous = {k for k, v in historical.items() if "theorem deterministic\n" in v}
        require(claims.keys() == previous and claims and len(claims) == text.count("theorem deterministic\n"),
                f"Unexpected claim set for {chip}")
        for key, unmodified in claims.items():
            body = strict(unmodified)
            if chip == "SyscallInstrs":
                body = counted.prove(body)
            name = f"ZirenDet.Chips.{chip}.{key}.deterministic"
            folder = dest / chip / key
            folder.mkdir(parents=True, exist_ok=False)
            program = source(chip, text, key, body, data)
            (folder / "Current.lean").write_text(program)
            (folder / "Check.lean").write_text(f"import Current\n#print axioms {name}\n")
            row = dict(chip=chip, module=key, name=name, module_sha256=digest(body),
                       source_sha256=digest(program), bytes=len(program.encode()))
            jobs.append((folder, row, timeout))
        print("PREPARED", chip, len(claims), flush=True)
    require(len(jobs) == 102, "Expected exactly 102 current determinism statements")
    # Run large generated gadgets first to limit the tail of the batch.
    return sorted(jobs, key=lambda job: -job[1]["bytes"])


def report(rows, signatures):
    names = {row["name"] for row in rows}
    require(len(rows) == len(names) == 102 and names == signatures.keys(),
            "Missing or duplicated current result")
    evidence = {}
    for row in rows:
        name = row["name"]
        evidence[name] = dict(signatures[name], source=row["source_sha256"],
                              status=row["status"], axioms=row["axioms"])
        if row.get("split"):
            evidence[name].update(parts=row["parts"], parts_sha256=row["parts_sha256"],
                                  facade=row.get("facade_sha256"))
        if row["status"] != "pass":
            evidence[name]["reason"] = row["reason"]
    return dict(generated=inputs.DERIVED, results=evidence)


def cpu_range(spec, workers):
    if spec is None:
        return None
    match = re.fullmatch(r"(\d+)-(\d+)", spec)
    require(match and hasattr(os, "sched_getaffinity"), "Use a Linux CPU range such as 0-3")
    start, end = map(int, match.groups())
    selected = set(range(start, end + 1))
    require(workers <= len(selected) and selected <= os.sched_getaffinity(0),
            "Not enough available CPUs for this worker count")
    return selected


def validate_receipt(text):
    document = json.loads(text)
    entries = document["results"]
    require(document["generated"] == inputs.DERIVED and len(entries) == 102 and
            all(name.endswith(".deterministic") and row["status"] == "pass" and
                set(row["axioms"]) <= ALLOWED for name, row in entries.items()),
            "Expected the 102 current claims with successful axiom audits")


def reference(path):
    require(path.is_file(), f"Missing reviewed receipt at {path}")
    text = path.read_text()
    validate_receipt(text)
    return text


def replace_text(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, delete=False) as handle:
        handle.write(text)
    os.replace(handle.name, path)


def publish(path, root):
    """Publish only a fully audited run. The consumer reads one absolute path."""
    replace_text(path, str(root.resolve()) + "\n")


def accept(path, receipt, record):
    validate_receipt(receipt)
    if record:
        replace_text(path, receipt)
    else:
        require(reference(path) == receipt, "Current proof receipt changed")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--workers", type=int, default=4)
    p.add_argument("--timeout", type=int, default=7200, help="Lean build seconds per namespace or split module")
    p.add_argument("--output", type=Path, default=inputs.WORK / "current-dets")
    p.add_argument("--stage", type=Path, help="reuse checked derived/ containing base/ and ZirenDet/")
    p.add_argument("--cpus", help="Linux CPU range, one CPU per worker")
    p.add_argument("--worker-limit-file", type=Path,
                   help="read the current concurrency limit here before dispatching ready work")
    p.add_argument("--reserve-gib", type=int, default=0,
                   help="defer new jobs when Linux MemAvailable is below this threshold")
    p.add_argument("--run-file", type=Path, help="publish the run path after all 102 pass")
    p.add_argument("--record", action="store_true", help="write a new receipt for review")
    p.add_argument("--sample", nargs="+", metavar="CHIP",
                   help="replay only these chips and leave the receipt and run file alone")
    args = p.parse_args()
    require(not args.sample or not (args.record or args.run_file),
            "A sample cannot record a receipt or publish a run")
    require(args.workers > 0 and args.timeout > 0, "Use positive limits")
    require(args.reserve_gib >= 0, "Memory reserve must be nonnegative")
    path = HERE / "current.json"
    if not args.record:
        reference(path)
    from current_split import batch, capacity
    initial = capacity(args.workers, args.worker_limit_file, args.reserve_gib)
    require(initial > 0, "Insufficient memory to start proof replay")
    cpus = cpu_range(args.cpus, args.workers)
    if cpus:
        os.sched_setaffinity(0, cpus)
    os.environ["LEAN_NUM_THREADS"] = "1"
    version = subprocess.check_output(["lean", "--version"], text=True)
    require("version 4.37.0," in version, "Run in the pinned Lake environment")
    args.output.mkdir(parents=True, exist_ok=True)
    root = Path(tempfile.mkdtemp(dir=args.output.resolve(), prefix="run-"))
    print("Replay directory", root, flush=True)
    (root / "version.txt").write_text(version)
    lean4, archive, base, generated = inputs.inputs(root, args.stage)
    build = root / "support"
    graph = library.prepare(lean4, build)
    with (root / "library.log").open("w") as log, redirect_stdout(log):
        library.compile_library(build, graph, initial)
        library.audit(build, graph)
    os.environ["LEAN_PATH"] = library.environment(build)["LEAN_PATH"]
    dest = root / "direct"
    jobs = prepare(archive, generated, dest, args.timeout)
    scanner = inputs.scanner(lean4, archive, base)
    signatures = inputs.correspondence(scanner, archive, base, generated, dest)
    (root / "interfaces.json").write_text(json.dumps(signatures, sort_keys=True, indent=2) + "\n")
    if args.sample:
        chosen = [job for job in jobs if job[1]["chip"] in args.sample]
        require({job[1]["chip"] for job in chosen} == set(args.sample), "Unknown sample chip")
        jobs = chosen
    slots = iter(sorted(cpus)) if cpus else None

    def init():
        if slots is not None:
            os.sched_setaffinity(0, {next(slots)})

    rows = batch(jobs, lean4, scanner, args.workers, init,
                 limit_file=args.worker_limit_file, reserve=args.reserve_gib)
    (dest / "results.json").write_text(json.dumps(dict(rows=rows), indent=2) + "\n")
    if args.sample:
        passed = sum(row["status"] == "pass" for row in rows)
        print(f"Audited {passed}/{len(rows)} sampled determinism theorems on {len(args.sample)} chips")
        return int(passed != len(rows))
    receipt = json.dumps(report(rows, signatures), sort_keys=True, indent=2) + "\n"
    (root / "current.json").write_text(receipt)
    passed = sum(row["status"] == "pass" for row in rows)
    print(f"Audited {passed}/{len(rows)} determinism theorems on 55 chips")
    if passed != len(rows):
        return 1
    accept(path, receipt, args.record)
    if args.run_file:
        publish(args.run_file, root)
    return 0


if __name__ == "__main__":
    sys.exit(main())
