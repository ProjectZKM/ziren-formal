"""Independent pre-migration extraction procedure and corpus comparison."""
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
from native import PINS, WORK, unpack, extract

PICUS = Path("crates/fv/picus/src")


def reference(stage, repo, cap, mutations, seed):
    subprocess.run(["patch", "-p1", "--quiet", "-i", HERE / "extractor/columns.patch"],
                   cwd=repo, check=True)
    shutil.copyfile(HERE / "extractor/trace_rows.rs", repo / PICUS / "trace_rows.rs")
    snippets = stage / "empty"
    snippets.mkdir()
    env = dict(os.environ, CARGO_TARGET_DIR=str(WORK / "vm-target"),
               CARGO_PROFILE_DEV_DEBUG="0", PICUS_SNIPPET_DIR=str(snippets))
    run = ["cargo", "run", "--locked", "--quiet", "-p", "zkm-picus", "--", "--all"]
    with open(stage / "extract.log", "w") as log:
        subprocess.run([*run, "--format", "lean", "--lean-out-dir", stage / "lean",
                        "--columns", stage / "columns"],
                       cwd=repo, env=env, check=True, stdout=log, stderr=log)
        subprocess.run([*run, "--rows", stage / "rows", "--rows-cap", str(cap),
                        "--mutations", str(mutations), "--seed", str(seed)],
                       cwd=repo, env=env, check=True, stdout=log, stderr=log)


def inventory(stage):
    return {path.relative_to(stage): sha256(path.read_bytes()).hexdigest()
            for item in ("lean", "columns", "rows") for path in (stage / item).rglob("*")
            if path.is_file()}


def main():
    rev = PINS["ProjectZKM/Ziren"]["rev"]
    WORK.mkdir(exist_ok=True)
    params = (192, 256, 20261231)
    os.environ["ZF_TRACE_LOOKUP"] = "1"
    with TemporaryDirectory(dir=WORK) as tmp:
        stage = Path(tmp)
        unpack(stage)
        extract(stage, *params)
        expected = inventory(stage)
        if not all(Path("rows", name) in expected for name in ("summary", "lookup_bus", "byte_table")):
            raise ValueError("incomplete native capture")
        cmd = [stage / "collect", stage, rev, WORK / "vm-target", "192", "256", "20261231"]
        result = subprocess.run(cmd, capture_output=True, text=True)
        if result.returncode == 0 or "already staged" not in result.stderr or inventory(stage) != expected:
            raise ValueError("did not preserve the original capture")
        cmd[2] = "../Ziren"
        bad = subprocess.run(cmd, capture_output=True, text=True)
        if bad.returncode == 0 or "expected a full Ziren revision" not in bad.stderr:
            raise ValueError("expected rejection of an invalid revision")
    with TemporaryDirectory(dir=WORK) as tmp:
        stage = Path(tmp)
        unpack(stage)
        reference(stage, stage / f"Ziren-{rev}", *params)
        observed = inventory(stage)
        if expected != observed:
            bad = [p for p in expected.keys() | observed.keys() if expected.get(p) != observed.get(p)]
            raise ValueError(f"capture mismatch in {sorted(bad)[:10]}")
        for item in ("lean", "columns", "rows"):
            count = sum(path.parts[0] == item for path in observed)
            print(f"PASS {item} {count} files byte-identical")
        print("PASS invalid revision rejected, existing capture preserved")


if __name__ == "__main__":
    main()
