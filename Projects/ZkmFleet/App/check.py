"""Regenerate Fleet App guards, compile the proofs and audit their dependencies."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from source import ROOT, WORK, unpack_fleet

MODULE = Path(__file__).resolve().parent.relative_to(ROOT)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def generate(repo, *args):
    env = dict(os.environ, CARGO_TARGET_DIR=str(WORK / "fleet-app"), CARGO_BUILD_JOBS="2")
    return subprocess.check_output(
        ["cargo", "run", "--quiet", "--locked", "--manifest-path", MODULE / "Cargo.toml",
         "--", repo, *args], cwd=ROOT, text=True, env=env)


def compile_lean(build, extraction, *, control=False):
    stage = build / MODULE
    stage.mkdir(parents=True)
    (stage / "Extraction.lean").write_text(extraction)
    for name in ("Proofs.lean", "Audit.lean"):
        shutil.copyfile(ROOT / MODULE / name, stage / name)
    env = dict(os.environ, LEAN_PATH=str(build), LEAN_NUM_THREADS="2")
    lean = ["lean", "-j", "2", "-DwarningAsError=true", "-R", "."]
    (build / "Lib").mkdir()
    for lib in ("StateMachine", "Lease"):
        path = Path(f"Lib/{lib}.lean")
        shutil.copyfile(ROOT / path, build / path)
        subprocess.run(lean + ["-o", path.with_suffix(".olean"), path], cwd=build,
                       env=env, check=True)
    for mod in ("Extraction", "Proofs"):
        cmd = lean + ["-o", MODULE / f"{mod}.olean", MODULE / f"{mod}.lean"]
        if control and mod == "Proofs":
            result = subprocess.run(cmd, cwd=build, env=env, text=True, capture_output=True)
            if result.returncode == 0 or "unsolved goals" not in result.stdout:
                raise SystemExit("Expected a failed proof under the stricter capacity guard")
            print("PASS stricter Rust capacity guard invalidates the Lean specification")
            return
        subprocess.run(cmd, cwd=build, env=env, check=True)
    log = subprocess.check_output(lean + [MODULE / "Audit.lean"], cwd=build, env=env, text=True)
    print(log, end="")
    expected = re.findall(r"^theorem (\w+)\b", (stage / "Proofs.lean").read_text(), re.M)
    entries = re.findall(r"^'Fleet\.App\.(\w+)' (?:does not depend on any axioms|"
                         r"depends on axioms: \[([^\]]*)\])$", log, re.M)
    if not expected or sorted(expected) != sorted(name for name, _ in entries):
        raise SystemExit("App theorem audit is incomplete")
    for name, axioms in entries:
        extra = {x.strip() for x in axioms.split(",") if x.strip()} - ALLOWED
        if extra:
            raise SystemExit(f"Unexpected axioms for {name}: {sorted(extra)}")
    print(f"PASS {len(entries)} App theorems and axiom audit")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Update the checked-in extraction")
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        tmp = Path(directory)
        repo = unpack_fleet(tmp)
        source = generate(repo)
        path = ROOT / MODULE / "Extraction.lean"
        if args.write:
            path.write_text(source)
        elif path.read_text() != source:
            raise SystemExit("Stale Fleet App extraction")
        compile_lean(tmp / "baseline", source)
        changed = generate(repo, "--tighten")
        if changed == source:
            raise SystemExit("Missed the capacity guard change")
        compile_lean(tmp / "control", changed, control=True)
