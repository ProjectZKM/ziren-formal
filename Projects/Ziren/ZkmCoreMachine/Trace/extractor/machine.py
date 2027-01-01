"""Reproduce the two local main-column AIRs with the pinned symbolic printer."""
import argparse
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
MACHINE = HERE.parents[1]
sys.path[:0] = [str(MACHINE / "Hash"), str(MACHINE.parents[2] / "tools")]
from check import SHARED, toolchain
from probe import run, unpack_ziren
from sources import WORK, require

CHIPS = ("Jump", "MemoryBump")


def extract(repo):
    driver = repo / "crates/core/machine/src/bin/formal-trace"
    driver.mkdir(parents=True)
    shutil.copyfile(SHARED, driver / "symbolic.rs")
    # Keep the printer, local scope checks and symbolic builder identical to
    # the SHA exporter. Only the loop's selection changes in this temporary copy.
    source = (MACHINE / "Hash/extractor/chips.rs").read_text()
    loop = "for name in CHIPS {"
    require(source.count(loop) == 1, "Review chip selection in the symbolic exporter")
    names = ", ".join(f'"{chip}"' for chip in CHIPS)
    code = source.replace(loop, "for name in [" + names + "] {")
    code = code.replace("the hash chips have", "the selected chips have")
    (driver / "main.rs").write_text(code)
    result = run(repo, "zkm-core-machine", "formal-trace")
    chunks = result.split("-- FILE ")
    require(chunks.pop(0) == "" and len(chunks) == len(CHIPS), "unexpected chip count")
    files = {}
    for chip, section in zip(CHIPS, chunks, strict=True):
        name, text = section.split("\n", 1)
        require(name == chip, "unexpected chip order")
        files[f"{chip}.air"] = text.rstrip() + "\n"
    return files


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--out", type=Path, help="write to a new directory for review")
    out = args.parse_args().out
    toolchain()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        files = extract(unpack_ziren(Path(tmp)))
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
