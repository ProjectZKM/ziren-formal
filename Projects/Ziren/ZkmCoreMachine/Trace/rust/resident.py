"""Run identical resident requests in rotating order with an independently fitted profile."""
import argparse
from contextlib import ExitStack
from copy import copy
from time import perf_counter
import hashlib
import json
from pathlib import Path
import statistics

from experiment import compare, corpus, require
from rotating import Client, paired_profile, profile, rotate, stable_profile


class Worker(Client):
    def __init__(self, args, stack, split, device):
        baseline = device == "baseline"
        directory = args.out / f"worker-{split}-{device}"
        self.directory = directory
        if baseline:
            device = "auto"
        cmd = [str(args.binary.resolve()), "--resident", "--device", device, "--split", split]
        if args.machine:
            cmd.append("--machine")
        if device == "auto":
            cmd.extend(["--profile", str(args.out / ("baseline.txt" if baseline else "cold-costs.txt"))])
        cmd.extend([str(args.stage), str(directory), str(args.workers), "20261231", "0", "1"])
        super().__init__(stack, cmd, directory.with_suffix(".jsonl"))
        guards = [x for x in self.audits if "harmful" in x]
        require(len(guards) == 2 and all(x["ok"] for x in guards), "bad control audit")
        if device in {"both", "cuda"}:
            require(all(x["gpu_checked"] for x in guards), "missing CUDA comparison")


def queue(calibration, sizes, max_factor, setup):
    """Select a legal queue using only the measured costs and the known row counts."""
    choices = []
    for chip, base in sizes.items():
        for i in range(max_factor.bit_length()):
            factor = 2**i
            rows = base * factor
            eligible = [n for c, n in calibration if c == chip and n <= rows < 2*n]
            require(eligible, f"uncovered queue size {chip} {rows}")
            gain = calibration[chip, max(eligible)]
            choices.append((gain, factor, chip))
    gain, factor, chip = max(choices)
    count = min(1024, setup // gain + 2) if gain > 0 else 2
    return chip, factor, count, "cuda" if gain * count > setup else "cpu"


def interleave(args, split, chips, train):
    with ExitStack() as stack:
        order = ["cpu", "cuda", "both"] if split == "train" else ["cpu", "cuda", "auto", "both"]
        if args.compare and split != "train":
            order.append("baseline")
        workers = {mode: Worker(args, stack, split, mode) for mode in order}
        inputs = [{p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in w.directory.glob("*.bin")}
                  for w in workers.values()]
        require(inputs[0] and all(h == inputs[0] for h in inputs), "different benchmark inputs")
        startup = {m: dict(ms=w.start_ms, audits=w.audits) for m, w in workers.items()}
        if split == "train":
            requests = [(chip, "real", 2**i) for chip in chips for i in range(args.factor.bit_length()+1)]
            batch = rotate(workers, requests, args.rounds)
            for c, _, n, factor in batch["cpu"]:
                require(n == corpus(args)[c][0] * factor, "incorrect training count")
            setup = workers["cuda"].audits[0]["init_ms"]
            (args.out / "baseline.txt").write_text(profile(batch, args.workers, setup))
            return paired_profile(batch, args.workers, setup)
        # First a single small request, then a known run of identical jobs.
        # No fabricated future work is supplied to the scheduler.
        one, small_ms = workers["auto"].send(chips[0], "real", 1)
        require(one[0]["selected"] == "cpu", "unexpected cold setup on a small request")
        sizes = {c: pair[1] if split == "test" else sum(pair) for c, pair in corpus(args).items()}
        chip, factor, count, expected = queue(train, sizes, args.factor, args.setup)
        planned, stream_ms = workers["auto"].send(chip, "real", factor, count)
        require(all(x["reason"] in {"measured_cuda", "cpu_or_tie", "cold_start"} for x in planned),
                "missing amortized cost or device")
        require(all(x["selected"] == expected for x in planned), "wrong amortized decision")
        warmup = dict(single=one[0], single_ms=small_ms, count=count, first=planned[0],
                      total_ms=stream_ms, rest_ms=statistics.median(x["total_ms"] for x in planned[1:]))
        # If no queued job justified setup, measure a separate warm context explicitly.
        warmup["explicit_setup_ms"] = workers["auto"].warm()
        if args.compare:
            workers["baseline"].warm()
        groups = [("stage", 1), ("mutated", 1)]
        groups.extend(("real", 2**i) for i in range(args.factor.bit_length()))
        out = rotate(workers, [(c, g, f) for c in chips for g, f in groups], args.rounds)
        result = list(compare(out))
        for row in result:
            require(row["reason"] != "no_sample" or row["group"] != "real", "uncovered calibration size")
            key = tuple(row[k] for k in ("chip", "group", "rows", "factor"))
            row["roundtrip_ms"] = {m: statistics.median(x["ipc_ms"] for x in out[m][key]) for m in workers}
        report = dict(startup=startup, warmup=warmup, series=result, inputs=inputs[0])
        if args.compare:
            report["baseline"] = list(compare({**out, "auto": out["baseline"]}))
        return report


def run(args):
    args.out.mkdir()
    if args.calibrations == 1:
        # Keep single-pass behaviour and the v2 format by default.
        interleave(args, "train", list(corpus(args)), {})
        calibration = (args.out / "baseline.txt").read_text()
    else:
        require(args.rounds >= 4, "paired calibration requires four or more rounds")
        epochs = []
        timings = []
        for i in range(args.calibrations):
            epoch = copy(args)
            epoch.out = args.out / f"epoch-{i}"
            epoch.out.mkdir()
            start = perf_counter()
            epochs.append(interleave(epoch, "train", list(corpus(args)), {}))
            timings.append((perf_counter() - start) * 1000)
            (epoch.out / "paired.txt").write_text(epochs[-1])
        calibration = stable_profile(epochs)
        # Compare against a fresh unpooled v2 calibration from the final epoch.
        (args.out / "baseline.txt").write_bytes((epoch.out / "baseline.txt").read_bytes())
        (args.out / "calibration-ms.json").write_text(json.dumps(timings) + "\n")
    (args.out / "cold-costs.txt").write_text(calibration)
    header, *costs = calibration.splitlines()
    args.setup = int(header.split()[-1])
    margin = 100 if header.startswith("zf-row-cost-v3 ") else 95
    gains = {(c, int(n)): int(x)-int(y) if int(y)*100 < int(x)*margin else 0
             for c, n, x, y in (line.split() for line in costs)}
    result = {}
    for split in ("test", "all"):
        result[split] = interleave(args, split, list(corpus(args)), gains)
    (args.out / "resident.json").write_text(json.dumps(result, indent=2)+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--compare", action="store_true", help="rotate a second Auto with v2 costs")
    parser.add_argument("--calibrations", choices=(1, 3, 5), default=1, type=int,
                        help="fit a paired profile over independent training processes")
    parser.add_argument("--machine", action="store_true")
    parser.add_argument("--binary", type=Path, default=Path("target/release/zf-trace"))
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--rounds", type=int, default=12)
    parser.add_argument("--factor", type=int, default=256)
    args = parser.parse_args()
    require(1 <= args.rounds <= 100 and 1 <= args.factor <= 256 and args.factor.bit_count() == 1,
            "invalid repetition limits")
    run(args)
