"""Reproduce the two local main-column AIRs with the pinned symbolic printer."""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
MACHINE = HERE.parents[1]
sys.path[:0] = [str(MACHINE / "Hash"), str(MACHINE.parents[2] / "tools")]
from check import SHARED, toolchain
from probe import run, unpack_ziren
from sources import WORK, require

CHIPS = ("Jump", "MemoryBump")


def extract(repo, stable=False):
    driver = repo / "crates/core/machine/src/bin/formal-trace"
    driver.mkdir(parents=True)
    shutil.copyfile(SHARED, driver / "symbolic.rs")
    shutil.copyfile(MACHINE / "Hash/extractor/chips.rs", driver / "chips.rs")
    shutil.copyfile(HERE / "machine.rs", driver / "main.rs")
    if stable:
        binary = repo.parent / "air_driver"
        subprocess.run(["rustc", "--edition=2021", HERE / "air_driver.rs", "-o", binary], check=True)
        with (repo.parent / "formal-trace.log").open("w") as log:
            result = subprocess.run([binary, WORK / "dsl-target"], cwd=repo, stderr=log)
        text = (repo.parent / "formal-trace.log").read_text()
        require(result.returncode == 0, text[-4000:])
        for line in text.splitlines():
            if line.startswith("PASS "):
                print(line)
    else:
        run(repo, "zkm-core-machine", "formal-trace")
    folder = repo / "trace-air"
    require(sorted(f.name for f in folder.iterdir()) == sorted(f"{c}.air" for c in CHIPS),
            "unexpected AIR inventory")
    return {f"{c}.air": (folder / f"{c}.air").read_text() for c in CHIPS}


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--out", type=Path, help="write to a new directory for review")
    args.add_argument("--stable-source", action="store_true",
                      help="compare the fresh sources against a stable Cargo input directory")
    options = args.parse_args()
    out = options.out
    toolchain()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        files = extract(unpack_ziren(Path(tmp)), options.stable_source)
    if out:
        out.mkdir()
    for filename, text in files.items():
        if out:
            (out / filename).write_text(text)
        else:
            require((HERE / filename).read_bytes() == text.encode(), f"stale {filename}")
        print(f"PASS {filename} from Ziren")


if __name__ == "__main__":
    main()
