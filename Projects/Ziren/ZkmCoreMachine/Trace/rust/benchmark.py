"""Time the existing comparator and the independent row interpreter on a validated stage."""

import argparse
import json
from pathlib import Path
import statistics
import struct
import sys
from time import perf_counter

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import air_reference as ref
import compare


def millis(start):
    return (perf_counter() - start) * 1000


def original(stage, chip, table):
    start = perf_counter()
    report = compare.Report((stage / "rows/summary").read_text())
    info = json.loads((stage / f"columns/{chip}.json").read_bytes())
    rows = 0
    for module in info["modules"]:
        if module["opaque"]:
            continue
        stem = stage / f"rows/{chip}.{module['lean']}"
        compare.module(report, info, module, table,
                       *(Path(f"{stem}.{ext}") for ext in ("rows", "rust", "lean")))
        rows += report.covered[f"{chip}.{module['lean']}"][1] + report.covered[f"{chip}.{module['lean']}"][2]
    if report.failures or not rows:
        raise ValueError(report.failures[:3])
    return dict(total_ms=millis(start), rows=rows, backend="compare.py", group="saved", factor=1)


def interpreter(directory, chip, group, factor, evaluate):
    start = perf_counter()
    data = (directory / f"{chip}.{group}.bin").read_bytes()
    magic, width, outputs, n = struct.unpack_from("<4sIII", data)
    shape = ref.SHAPES[chip]
    if (magic, width, outputs) != (b"ZFR1", shape[0], shape[5]) or n == 0 or \
            len(data) != 16 + n * 4 * (width + outputs):
        raise ValueError("invalid batch")
    records = list(struct.iter_unpack(f"<{width+outputs}I", memoryview(data)[16:]))
    inputs = [r[:width] for r in records] * factor
    expected = [list(r[width:]) for r in records]
    begun = perf_counter()
    actual = [evaluate(row) for row in inputs]
    compute = millis(begun)
    for i, row in enumerate(actual):
        if row != expected[i % n]:
            raise ValueError(f"{chip}.{group} row {i} disagrees with native output")
    return dict(total_ms=millis(start), rows=len(actual), evaluate_ms=compute, backend="python",
                group=group, factor=factor)


def series(stage, directory, rounds, limit, machine):
    for chip in (("Jump", "MemoryBump") if machine else ("ShaExtend", "ShaCompress")):
        start = perf_counter()
        table = compare.byte_table(stage / "rows/byte_table")
        yield dict(backend="compare.py", chip=chip, init_ms=millis(start))
        for i in range(rounds + 1):
            yield dict(original(stage, chip, table), chip=chip, trial=i)
        del table
        start = perf_counter()
        evaluate = ref.load(stage, chip)
        yield dict(backend="python", chip=chip, init_ms=millis(start))
        for group in ("real", "mutated", "zero"):
            if group != "real" and not (directory / f"{chip}.{group}.bin").exists():
                continue
            for factor in (1, 2, 4, 8, 16):
                if factor > limit or (group != "real" and factor > 1):
                    break
                for i in range(rounds + 1):
                    yield dict(interpreter(directory, chip, group, factor, evaluate), chip=chip, trial=i)
        del evaluate


def summarize(records):
    groups = {}
    for item in records:
        if item.get("trial", 0) == 0:
            continue
        key = tuple(item[k] for k in ("chip", "group", "factor", "rows", "backend"))
        groups.setdefault(key, []).append(item)
    for (chip, group, factor, rows, backend), run in sorted(groups.items()):
        stats = dict(chip=chip, group=group, factor=factor, rows=rows, backend=backend, rounds=len(run))
        for key in run[0]:
            if key.endswith("_ms"):
                times = [r[key] for r in run]
                stats[key] = dict(median=statistics.median(times), low=min(times), high=max(times))
        yield stats


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--machine", action="store_true")
    parser.add_argument("--rounds", type=int, choices=range(1, 101), default=7, metavar="1..100")
    parser.add_argument("--factor", type=int, choices=(1, 2, 4, 8, 16), default=4)
    args = parser.parse_args()
    records = [json.loads(line) for line in (args.output / "backend.jsonl").read_text().splitlines()]
    with (args.output / "python.jsonl").open("x") as f:
        for record in series(args.stage, args.output / "rows", args.rounds, args.factor, args.machine):
            print(json.dumps(record), file=f, flush=True)
            records.append(record)
    with (args.output / "summary.json").open("x") as f:
        json.dump(list(summarize(records)), f, indent=2)
        print(file=f)

