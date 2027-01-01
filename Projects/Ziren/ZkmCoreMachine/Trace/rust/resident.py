"""Run identical resident requests in rotating order with an independently fitted profile."""
import argparse
from contextlib import ExitStack
import hashlib
import json
from pathlib import Path
import statistics
import subprocess
from time import perf_counter

from experiment import compare, corpus, fit, measure, require


class Worker:
    def __init__(self, args, stack, split, device):
        directory = args.out / f"worker-{split}-{device}"
        self.directory = directory
        cmd = [str(args.binary.resolve()), "--resident", "--device", device, "--split", split]
        if args.machine:
            cmd.append("--machine")
        if device == "auto":
            cmd.extend(["--profile", str(args.out / "cold-costs.txt")])
        cmd.extend([str(args.stage), str(directory), str(args.workers), "20261231", "0", "1"])
        self.log = stack.enter_context(directory.with_suffix(".jsonl").open("x"))
        start = perf_counter()
        self.process = stack.enter_context(subprocess.Popen(
            cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True))
        stack.callback(self.process.stdin.close)
        self.audits = []
        while not (entry := self.read()).get("ready"):
            self.audits.append(entry)
        self.start_ms = (perf_counter() - start) * 1000
        guards = [x for x in self.audits if "harmful" in x]
        require(len(guards) == 2 and all(x["ok"] for x in guards), "bad control audit")
        if device in {"both", "cuda"}:
            require(all(x["gpu_checked"] for x in guards), "missing CUDA comparison")

    def read(self):
        raw = self.process.stdout.readline()
        require(raw, "resident process terminated before completing request")
        self.log.write(raw)
        return json.loads(raw)

    def send(self, chip, group, factor, count=1):
        start = perf_counter()
        self.process.stdin.write(f"{chip} {group} {factor} {count}\n")
        self.process.stdin.flush()
        records = [self.read() for _ in range(count)]
        for i, r in enumerate(records, 1):
            require((r["chip"], r["group"], r["factor"], r["trial"]) == (chip, group, factor, i),
                    "unexpected response")
        return records, (perf_counter() - start) * 1000

    def finish(self):
        self.process.stdin.close()
        require(self.process.wait(timeout=60) == 0, "resident process failure")


def interleave(args, split, chips, train):
    with ExitStack() as stack:
        order = ["cpu", "cuda", "auto", "both"]
        workers = {mode: Worker(args, stack, split, mode) for mode in order}
        inputs = [{p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in w.directory.glob("*.bin")}
                  for w in workers.values()]
        require(inputs[0] and all(h == inputs[0] for h in inputs), "different benchmark inputs")
        startup = {m: dict(ms=w.start_ms, audits=w.audits) for m, w in workers.items()}
        out = {m: {} for m in workers}
        # First a single small request, then a known run of identical jobs.
        # No fabricated future work is supplied to the scheduler.
        one, small_ms = workers["auto"].send(chips[0], "real", 1)
        require(one[0]["selected"] == "cpu", "unexpected cold setup on a small request")
        best = max(train, key=lambda row: train[row])
        chip, train_size = best
        base = next(n for c, n in sorted(train) if c == chip)
        factor = train_size // base
        if split == "all":
            factor = max(1, factor // 2)
        count = min(1024, int(args.setup / train[best]) + 2) if train[best] > 0 else 2
        planned, stream_ms = workers["auto"].send(chip, "real", factor, count)
        require(all(x["reason"] in {"measured_cuda", "cpu_or_tie", "cold_start"} for x in planned),
                "missing amortized cost or device")
        if not args.machine:
            require(all(x["selected"] == "cuda" for x in planned), "no amortized device reuse")
        warmup = dict(single=one[0], single_ms=small_ms, count=count, first=planned[0],
                      total_ms=stream_ms, rest_ms=statistics.median(x["total_ms"] for x in planned[1:]))
        for chip in chips:
            groups = [("stage", 1), ("mutated", 1)]
            groups.extend(("real", 2**i) for i in range(args.factor.bit_length()))
            for group, factor in groups:
                for trial in range(args.rounds + 1):
                    order.append(order.pop(0))
                    for mode in order:
                        records, ipc = workers[mode].send(chip, group, factor)
                        r = records[0]
                        if trial:
                            key = (chip, group, r["rows"], factor)
                            out[mode].setdefault(key, []).append(dict(r, ipc_ms=ipc))
        for worker in workers.values():
            worker.finish()
        result = list(compare(out))
        for row in result:
            require(row["reason"] != "no_sample" or row["group"] != "real", "uncovered calibration size")
            key = tuple(row[k] for k in ("chip", "group", "rows", "factor"))
            row["roundtrip_ms"] = {m: statistics.median(x["ipc_ms"] for x in out[m][key]) for m in workers}
        return dict(startup=startup, warmup=warmup, series=result, inputs=inputs[0])


def run(args):
    args.out.mkdir()
    cpu, a = measure(args, "train", "cpu")
    gpu, b = measure(args, "train", "cuda")
    require(a["batches"] == b["batches"], "different calibration inputs")
    args.setup = round(b["init_ms"] * 1e6)
    costs = fit(cpu, gpu, args.workers).splitlines()[1:]
    with (args.out / "cold-costs.txt").open("x") as f:
        print(f"zf-row-cost-v2 {args.workers} {args.setup}", *costs, sep="\n", file=f)
    gains = {(c, int(n)): int(x)-int(y) for c, n, x, y in (line.split() for line in costs)}
    result = {}
    for split in ("test", "all"):
        available = {k:v for k,v in gains.items() if split == "all" or
                     k[1] < max(n for c,n in gains if c == k[0])}
        result[split] = interleave(args, split, list(corpus(args)), available)
    (args.out / "resident.json").write_text(json.dumps(result, indent=2)+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--machine", action="store_true")
    parser.add_argument("--binary", type=Path, default=Path("target/release/zf-trace"))
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--rounds", type=int, default=12)
    parser.add_argument("--factor", type=int, default=256)
    args = parser.parse_args()
    require(1 <= args.rounds <= 100 and 1 <= args.factor <= 256 and args.factor.bit_count() == 1,
            "invalid repetition limits")
    run(args)
