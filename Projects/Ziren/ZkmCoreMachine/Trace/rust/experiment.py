"""Calibrate on even executor rows and report independent timings on odd rows."""
import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
from statistics import median
import subprocess
from time import perf_counter


def require(test, message):
    if not test:
        raise ValueError(message)


def median_cost(items):
    return median(r["total_ms"] for r in items)


def measure(args, split, device):
    label = f"{split}-{device}"
    folder = args.out / label
    cmd = [str(args.binary.resolve()), "--device", device, "--split", split]
    if device == "auto":
        cmd += ["--profile", str(args.out / "costs.txt")]
    cmd += [str(args.stage), str(folder), str(args.workers), "20261231", str(args.rounds), str(args.factor)]
    start = perf_counter()
    with (args.out / (label+".jsonl")).open("x") as f:
        subprocess.run(cmd, stdout=f, check=True)
    elapsed = (perf_counter() - start) * 1000
    rows = [json.loads(line) for line in (args.out / (label+".jsonl")).read_text().splitlines()]
    inventory = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in folder.glob("*.bin")}
    controls = [r for r in rows if "harmful" in r]
    require(len(controls) == 2 and all(r["ok"] for r in controls), "mutation audit")
    require(device not in {"cuda", "both"} or all(r["gpu_checked"] for r in controls), "missing GPU audit")
    observed = defaultdict(list)
    for r in rows:
        if r.get("trial", 0) == 0:
            continue
        require(r["selected"] == device or (device == "auto" and r["selected"] in {"cpu", "cuda"}),
                f"unexpected backend in {label}")
        observed[r["chip"], r["group"], r["rows"], r["factor"]].append(r)
    require(observed and all(len(trials) == args.rounds for trials in observed.values()), "missing trial")
    return observed, dict(mode=device, split=split, process_ms=elapsed, init_ms=rows[0]["init_ms"],
                          batches=inventory, cold=[r for r in rows if r.get("trial") == 0])


def fit(cpu, cuda, workers):
    require(cpu.keys() == cuda.keys(), "calibration inputs")
    lines = [f"zf-row-cost-v1 {workers}"]
    for key in sorted(cpu):
        chip, group, n, _ = key
        # Avoid using held-out tags via the mixed full stage or the controls.
        if group == "real":
            require(all(r["split"] == "train" for r in cpu[key]+cuda[key]), "training split")
            lines.append(f"{chip} {n} {round(median_cost(cpu[key])*1e6)} {round(median_cost(cuda[key])*1e6)}")
    return "\n".join(lines)+"\n"


def compare(results):
    require(all(m.keys() == results["cpu"].keys() for m in results.values()), "missing batches")
    for key in sorted(results["cpu"]):
        chip, group, n, factor = key
        records = {k: v[key] for k, v in results.items()}
        stats = {k: dict(median=median_cost(v), low=min(r["total_ms"] for r in v),
                         high=max(r["total_ms"] for r in v)) for k, v in records.items()}
        best = min(("cpu", "cuda"), key=lambda k: stats[k]["median"])
        selection = {(r["selected"], r["reason"]) for r in records["auto"]}
        require(len(selection) == 1, "unstable decision")
        selected, reason = selection.pop()
        extra = stats["auto"]["median"] - stats[best]["median"]
        yield dict(chip=chip, group=group, rows=n, factor=factor, selected=selected,
                   reason=reason, best=best, miss=best != selected, extra_ms=extra,
                   relative=extra / stats[best]["median"], times_ms=stats)


def run(args):
    args.out.mkdir()
    records = []
    result = {}
    for split, modes in [("train", ["cpu", "cuda"]), ("test", ["cuda", "auto", "both", "cpu"]),
                         ("all", ["cpu", "both", "auto", "cuda"])]:
        samples = {}
        batches = None
        for device in modes:
            print(split, device, flush=True)
            samples[device], log = measure(args, split, device)
            if batches is not None:
                require(log["batches"] == batches, "unequal inputs or expected words")
            batches = log["batches"]
            records.append(log)
        if split == "train":
            (args.out / "costs.txt").write_text(fit(samples["cpu"], samples["cuda"], args.workers))
        else:
            result[split] = list(compare(samples))
    result["runs"] = records
    (args.out / "comparison.json").write_text(json.dumps(result, indent=2)+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--binary", type=Path, default=Path("target/release/zf-trace"))
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--rounds", type=int, default=7)
    parser.add_argument("--factor", type=int, default=128)
    run(parser.parse_args())

