"""Calibrate on even executor rows and report independent timings on odd rows."""
import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
from statistics import median
import subprocess
from time import perf_counter


def corpus(args):
    # MemoryBump has fewer odd rows. Calibrate with the smaller half so
    # that holdout counts fall inside the measured budget bands.
    return {"Jump": (11, 11), "MemoryBump": (88, 95)} if args.machine else {
        "ShaExtend": (24, 24), "ShaCompress": (48, 48)}


def require(test, message):
    if not test:
        raise ValueError(message)


def median_cost(items):
    return median(r["total_ms"] for r in items)


def measure(args, split, device):
    label = f"{split}-{device}"
    folder = args.out / label
    cmd = [str(args.binary.resolve()), "--device", device, "--split", split]
    if args.machine:
        cmd.append("--machine")
    if device == "auto":
        cmd += ["--profile", str(args.out / "costs.txt")]
    # A half-sized calibration corpus needs one extra doubling to cover
    # the largest all-rows comparison without extrapolating.
    factor = args.factor * (2 if split == "train" else 1)
    cmd += [str(args.stage), str(folder), str(args.workers), "20261231", str(args.rounds), str(factor)]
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
    require(set((k[0], k[1]) for k in observed) ==
            {(chip, kind) for chip in corpus(args) for kind in ("real", "stage", "mutated")},
            "missing chip or group")
    for (chip, group, n, repeat), trials in observed.items():
        require({r["trial"] for r in trials} == set(range(1, args.rounds+1)), "duplicate trial")
        if group == "real":
            train, test = corpus(args)[chip]
            base = dict(train=train, test=test, all=train+test)[split]
            require(n == base * repeat, "unexpected training corpus")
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


def cold(args, mode, index):
    cmd = [str(args.binary.resolve()), "--device", mode]
    if args.machine:
        cmd.append("--machine")
    if mode == "auto":
        cmd += ["--profile", str(args.out / "costs.txt")]
    cmd += [str(args.stage), str(args.out / f"cold-{index}-{mode}"), str(args.workers), "20261231", "0", "1"]
    start = perf_counter()
    raw = subprocess.check_output(cmd)
    elapsed = (perf_counter() - start) * 1000
    records = [json.loads(line) for line in raw.splitlines()]
    audits = [r for r in records if r.get("group") == "audit"]
    require(len(audits) == 2, "incomplete cold audit")
    return dict(mode=mode, trial=index, init_ms=records[0]["init_ms"], process_ms=elapsed, audits=audits)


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
    for chip in corpus(args):
        sizes = {k[2] for k in samples["auto"] if k[0] == chip and k[1] == "real"}
        largest = sum(corpus(args)[chip]) * args.factor
        require(largest in sizes, "largest comparison batch not run")
        require(all(r["reason"] != "no_sample" for k, v in samples["auto"].items()
                    if k[0] == chip and k[1] == "real" for r in v),
                "uncovered evaluation size")
    result["runs"] = records
    result["process_cold"] = [cold(args, mode, i) for i in range(3)
                              for mode in ("cpu", "cuda", "both", "auto")]
    (args.out / "comparison.json").write_text(json.dumps(result, indent=2)+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--machine", action="store_true")
    parser.add_argument("--binary", type=Path, default=Path("target/release/zf-trace"))
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--rounds", type=int, default=7)
    parser.add_argument("--factor", type=int, default=128)
    options = parser.parse_args()
    require(1 <= options.factor <= 256 and options.factor.bit_count() == 1 and
            1 <= options.rounds <= 100, "expected a power of two up to 256 and 1..100 rounds")
    run(options)
