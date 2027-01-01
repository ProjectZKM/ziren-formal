"""Check scoped capture against the independent, unfiltered Picus invocation."""
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from test_collect import PINS, WORK, extract, inventory, reference, unpack

CHIPS = ("Jump", "MemoryBump", "ShaExtend", "ShaCompress")


def compare(full, selected):
    rows = selected / "rows"
    if (rows / "selected").read_text().splitlines() != list(CHIPS):
        raise ValueError("wrong chip selection")
    baseline = inventory(full)
    expected = {p: v for p, v in baseline.items() if p.parts[0] != "rows"
                or p.name in ("lookup_bus", "byte_table") or p.name.split(".")[0] in CHIPS}
    observed = inventory(selected)
    for name in ("selected", "summary"):
        del observed[Path("rows", name)]
    if observed != expected or not all(Path("rows", name) in expected
                                      for name in ("lookup_bus", "byte_table")):
        raise ValueError("selected capture mismatch")
    lines = (full / "rows/summary").read_text().splitlines()
    wanted = [line for line in lines if not line.startswith("module ")
              or line.split()[1].split(".")[0] in CHIPS]
    if (rows / "summary").read_text().splitlines() != wanted:
        raise ValueError("missing program, height, committed check or module result")
    print(f"PASS {len(expected)} identical artifacts and all selected summary entries")


def main():
    params = (192, 256, 20261231)
    os.environ["ZF_TRACE_LOOKUP"] = "1"
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as first, TemporaryDirectory(dir=WORK) as second:
        full, selected = Path(first), Path(second)
        unpack(full)
        unpack(selected)
        reference(full, full / ("Ziren-" + PINS["ProjectZKM/Ziren"]["rev"]), *params)
        extract(selected, *params, CHIPS)
        compare(full, selected)
        # A scoped result cannot lose an unselected chip's committed comparison.
        summary = selected / "rows/summary"
        lines = summary.read_text().splitlines()
        lines.remove(next(line for line in lines if line.startswith("committed AddSub ")))
        summary.write_text("\n".join(lines) + "\n")
        try:
            compare(full, selected)
        except ValueError as error:
            if not str(error).startswith("missing program"):
                raise
            print("PASS rejected a missing committed comparison outside the selection")
        else:
            raise ValueError("accepted a truncated summary")


if __name__ == "__main__":
    main()
