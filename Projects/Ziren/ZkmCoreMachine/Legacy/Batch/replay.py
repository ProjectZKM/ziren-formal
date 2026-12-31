"""Replay a fixed list of archived deterministic proofs in current.py's audited contexts."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile

import adapt
from adapt import require
import current

HERE = Path(__file__).resolve().parent


def source(chip, key, history, text, mode):
    namespace = f"ZirenDet.Chips.{chip}.{key}"
    present = adapt.module(text, key)
    header, body = adapt.theorem(history, archived=True)
    require(header == adapt.theorem(present)[0], "Changed deterministic header")
    if mode == "adapted":
        body = (adapt.relink(history, present)
                or adapt.relink(history, present, branches=True))
        require(body is not None, f"Cannot map the archived proof of {namespace}")
    else:
        require(mode == "direct", f"Unknown transfer mode {mode}")
    # The imported context contains the freshly generated theorem. Use a
    # distinct declaration name and prohibit dependencies on that theorem
    # in every new declaration, including private tactic-generated lemmas.
    options = text[text.index("set_option maxRecDepth"):text.index("namespace ZirenDet.Chips.")]
    header = header.replace("theorem deterministic\n", "theorem archived\n", 1)
    return f"""import Current
{options}
namespace {namespace}
open ZirenDet
{header}{body}

end {namespace}
open Lean in
run_cmd do
  let state ← getEnv
  let env := state.checked.get
  let some owner := state.getModuleIdx? `Current
    | throwError "missing Current module"
  let some (.thmInfo target) := env.find? `{namespace}.deterministic
    | throwError "missing current theorem"
  let some (.thmInfo transferred) := env.find? `{namespace}.archived
    | throwError "missing archived replay"
  unless target.type == transferred.type do throwError "changed proposition"
  unless state.getModuleIdxFor? target.name == some owner do
    throwError "unexpected current theorem owner"
  let mut pending := env.constants.foldStage2 (fun names n _ => n :: names) []
  let mut visited : NameSet := {{}}
  while let n :: rest := pending do
    pending := rest
    if visited.contains n then continue
    visited := visited.insert n
    if n == target.name then throwError "circular replay"
    if let some idx := state.getModuleIdxFor? n then
      if idx != owner then continue
    let some info := env.find? n | throwError "missing dependency"
    for used in info.getUsedConstantsAsSet do
      if !visited.contains used then pending := used :: pending
  IO.println "CLOSED_INDEPENDENTLY"
#print axioms {namespace}.archived
"""


def audit(code, log, name):
    require(code == 0, f"Lean failed on {name} with status {code}")
    require(log.splitlines().count("CLOSED_INDEPENDENTLY") == 1, f"Missing dependency check for {name}")
    return current.audited_axioms(log, name)


def run_one(job):
    path, folder, name, expected, timeout = job
    env = dict(os.environ, LEAN_NUM_THREADS="1",
               LEAN_PATH=os.pathsep.join((str(folder), os.environ["LEAN_PATH"])))
    log = path.with_suffix(".log")
    try:
        with log.open("w") as out:
            result = subprocess.run(["lean", "-j1", "--tstack=4000000", path.name], cwd=path.parent,
                                    env=env, stdout=out, stderr=subprocess.STDOUT, timeout=timeout)
        axioms = audit(result.returncode, log.read_text(errors="replace"), name)
        require(axioms == expected["axioms"], f"Changed axioms for {name}")
        require(current.digest(path.read_text()) == expected["proof"], f"Changed source for {name}")
    except (ValueError, subprocess.TimeoutExpired) as error:
        print(f"FAIL {name} {error} (log {log})", flush=True)
        return False
    print(f"PASS {expected['mode']} {name}", flush=True)
    return True


def context(folder, row, pair):
    job = json.loads((folder / "result.json").read_text())
    require(job["status"] == "pass" and job["source_sha256"] == row["source"]
            and job["name"] == f"ZirenDet.Chips.{pair}.deterministic"
            and job["axioms"] == row["axioms"], f"Changed audit for {pair}")
    require(not job.get("split"), f"Review split context for {pair}")
    obj = folder / "Current.olean"
    require(obj.is_file() and sha256(obj.read_bytes()).hexdigest() == job.get("object_sha256"),
            f"Missing or stale current object for {pair}")
    return folder


def coverage(claims):
    counts = Counter(entry["mode"] for entry in claims.values())
    require(counts == Counter(direct=6, adapted=40, current=56), "Changed historical proof coverage")
    return counts


def prepare(root, out, timeout):
    receipt = (root / "current.json").read_bytes()
    require(receipt == (HERE / "current.json").read_bytes(), "Unrecognized current proof receipt")
    actual = json.loads(receipt)["results"]
    plan = json.loads((HERE / "replay.json").read_text())
    counts = coverage(plan["claims"])
    require(len(plan["archive"]) == 55, "Incomplete migration plan")
    require({pair.split(".")[0] for pair in plan["claims"]} == plan["archive"].keys(),
            "Missing or extra archive chips")
    names = {f"ZirenDet.Chips.{key}.deterministic" for key in plan["claims"]}
    require(names == actual.keys(), "Current theorem inventory differs from the migration plan")
    archive = root / "ziren-fv-lean-20261001b/generated"
    jobs = []
    for chip, expected in sorted(plan["archive"].items()):
        old = (archive / f"{chip}.lean").read_text()
        require(current.digest(old) == expected, f"Changed archive file for {chip}")
        for pair, claim in plan["claims"].items():
            group, key = pair.split(".")
            if group != chip:
                continue
            row = actual[f"ZirenDet.Chips.{pair}.deterministic"]
            require(row["status"] == "pass", f"Current context did not pass for {pair}")
            folder = root / "direct" / chip / key
            text = (folder / "Current.lean").read_text()
            require(current.digest(text) == row["source"], f"Stale current source for {pair}")
            history, present = adapt.module(old, key), adapt.module(text, key)
            require(adapt.theorem(history, archived=True)[0] == adapt.theorem(present)[0],
                    f"Changed premise or conclusion for {pair}")
            kinds = ("input", "output")
            previous = [adapt.ports(history, k)[0] for k in kinds]
            fresh = [adapt.ports(present, k)[0] for k in kinds]
            changed = [k + "s" for k, x, y in zip(kinds, previous, fresh) if x != y]
            require(list(map(len, previous)) == claim["archive_ports"]
                    and list(map(len, fresh)) == [row["inputs"], row["outputs"]]
                    and changed == claim["changed_origins"], f"Changed ports for {pair}")
            mode = ("direct" if claim["trial"] == "pass"
                    else "adapted" if claim["relink"] == "pass" else "current")
            require(mode == claim["mode"], f"Inconsistent migration plan for {pair}")
            if mode == "current":
                continue
            folder = context(folder, row, pair)
            program = source(chip, key, history, text, mode)
            require(current.digest(program) == claim["proof"], f"Changed replay source for {pair}")
            path = out / pair / "Replay.lean"
            path.parent.mkdir()
            path.write_text(program)
            jobs.append((path, folder, f"ZirenDet.Chips.{pair}.archived", claim, timeout))
    require(len(jobs) == 46, "Incomplete migration schedule")
    return sorted(jobs, key=lambda x: -x[0].stat().st_size), counts


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("run", type=Path, help="completed run directory written by current.py")
    p.add_argument("--workers", type=int, default=4)
    p.add_argument("--timeout", type=int, default=600, help="wall seconds per selected statement")
    p.add_argument("--cpus", help="Linux CPU range, one CPU per worker")
    args = p.parse_args()
    require(args.workers > 0 and args.timeout > 0, "Positive limits required")
    cpus = current.cpu_range(args.cpus, args.workers)
    slots = iter(sorted(cpus)) if cpus else None
    root = args.run.resolve()
    require("version 4.35.0," in subprocess.check_output(["lean", "--version"], text=True),
            "Run in the pinned Lake environment")
    os.environ["LEAN_PATH"] = current.library.environment(root / "support")["LEAN_PATH"]
    out = Path(tempfile.mkdtemp(dir=root, prefix="historical-"))
    print("Historical proof logs", out, flush=True)
    jobs, counts = prepare(root, out, args.timeout)

    def init():
        if slots is not None:
            os.sched_setaffinity(0, {next(slots)})

    with ThreadPoolExecutor(max_workers=args.workers, initializer=init) as pool:
        passed = sum(pool.map(run_one, jobs))
    require(passed == len(jobs), f"Only {passed}/{len(jobs)} historical proofs passed")
    print(f"PASS 55 chips, {counts['direct']} direct, {counts['adapted']} adapted, "
          f"{counts['current']} current determinism proofs")


if __name__ == "__main__":
    main()
