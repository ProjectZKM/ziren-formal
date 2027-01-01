"""Negative controls against real cached builds. Use the same environment as capture."""
import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def changed(path, marker):
    with path.open("a") as src:
        src.write(f'\ncompile_error!("{marker}");\n')


def rejected(log, marker, output):
    # The marker must come from rustc's diagnostic, not echoing a source line.
    if f"error: {marker}" not in log.read_text().splitlines() or output.exists():
        raise RuntimeError(f"did not observe the expected rejection for {marker}")
    print(f"PASS rustc rejected {marker}, no {output.name} published")


def picus(stage):
    sys.path.insert(0, str(HERE.parent))
    import native

    native.unpack(stage)
    repo = stage / ("Ziren-" + native.PINS["ProjectZKM/Ziren"]["rev"])
    marker = "intentional_picus_input_change"
    changed(repo / "crates/fv/picus/src/lib.rs", marker)
    try:
        native.extract(stage, 192, 256, 20261231,
                       ("Jump", "MemoryBump", "ShaExtend", "ShaCompress"), "trace")
    except subprocess.CalledProcessError:
        rejected(stage / "extract.log", marker, stage / "rows")
    else:
        raise RuntimeError("Picus reused a stale build")


def air(stage):
    import machine

    machine.toolchain()
    repo = machine.unpack_ziren(stage)
    marker = "intentional_air_input_change"
    changed(repo / "crates/core/machine/src/lib.rs", marker)
    try:
        machine.extract(repo, stable=True)
    except SystemExit:
        rejected(stage / "formal-trace.log", marker, repo / "trace-air")
    else:
        raise RuntimeError("AIR reused a stale build")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", choices=("air", "picus"))
    args = parser.parse_args()
    work = HERE.parents[4] / ".work"
    work.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=work) as stage:
        (air if args.path == "air" else picus)(Path(stage))


if __name__ == "__main__":
    main()
