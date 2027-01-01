"""Train a local Lookup cost profile and compare hardware on held-out messages."""
import argparse
from contextlib import ExitStack
from hashlib import sha256
import json
from pathlib import Path
from statistics import median
import struct
import subprocess
import sys
from time import perf_counter

from verify import RUST, compare, digest, lean, prepare, require

sys.path.insert(0, str(RUST))
from rotating import Client, profile, rotate

MODES = ("cpu", "cuda", "auto", "both")


def split_of(row):
    # Repeat occurrences in other programs and shards stay on the same side.
    return sha256(struct.pack("<5I", *row[:5])).digest()[0] & 1


def write_batch(target, rows):
    require(0 < len(rows) <= 65536, "empty or oversized input")
    with target.open("xb") as out:
        out.write(struct.pack("<4s3I", b"ZFR1", 9, 4, len(rows)))
        for record in rows:
            out.write(struct.pack("<13I", *record))


def batches(directory, split, source, records):
    directory.mkdir()
    parity = {"train": 0, "test": 1, "all": None}[split]
    selected = {"real": [], "mutated": []}
    for item, record in zip(source, records, strict=True):
        index = item["original"]
        if index is None:  # Exclude the SLL table fixture from all timing results.
            continue
        if parity is not None and split_of(records[index]) != parity:
            continue
        selected["real" if item["kind"] == "executor" else "mutated"].append(record)
    real = selected["real"]
    jobs = {}
    for n in (64, 128, 256, 512, 1024, 2048, 4096):
        if n < len(real):
            name = f"prefix{n}"
            write_batch(directory / f"Lookup.{name}.bin", real[:n])
            jobs[name, 1] = n
    write_batch(directory / "Lookup.real.bin", real)
    factor = 1
    while len(real) * factor <= 65536:
        jobs["real", factor] = len(real) * factor
        factor *= 2
    if split != "train":
        write_batch(directory / "Lookup.mutated.bin", selected["mutated"])
        jobs["mutated", 1] = len(selected["mutated"])
    (directory / "batches").write_text("".join(f"{name} {k}\n" for name, k in jobs))
    return jobs


def command(args, device, directory, extra=()):
    cmd = [args.binary.resolve(), "lookup", *extra, "--device", device]
    if device == "auto" and not args.cpu_only:
        cmd.extend(["--profile", args.out / "costs.txt"])
    return [*cmd, directory, str(args.workers)]


def timed(cmd, log):
    start = perf_counter()
    raw = subprocess.check_output(cmd)
    elapsed = (perf_counter() - start) * 1000
    log.write_bytes(raw)
    return [json.loads(line) for line in raw.splitlines()], elapsed


def validate_route(record, mode):
    require(record["chip"] == "Lookup" and
            (record["selected"] in {"cpu", "cuda"} if mode == "auto" else record["selected"] == mode),
            "incorrect device")


def interleave(args, split, folder, order, jobs):
    processes = {}
    with ExitStack() as stack:
        clients = {}
        for mode in order:
            cmd = command(args, mode, folder, ["resident", split, "0"])
            worker = Client(stack, cmd, args.out / f"{split}-{mode}.jsonl")
            clients[mode] = worker
            processes[mode] = dict(start_ms=worker.start_ms, init_ms=worker.audits[0]["init_ms"])
        if "auto" in clients:
            client = clients["auto"]
            [cold], elapsed = client.send("Lookup", "real", 1)
            validate_route(cold, "auto")
            processes["auto"].update(first=cold, first_roundtrip_ms=elapsed)
            if not args.cpu_only:
                processes["auto"]["explicit_setup_ms"] = client.warm()
        raw = rotate(clients, [("Lookup", group, n) for group, n in jobs], args.rounds)
        for mode, samples in raw.items():
            for (_, group, n, repeat), batch in samples.items():
                require(jobs[group, repeat] == n and all(x["split"] == split for x in batch),
                        "wrong count or split")
                if mode == "auto" and group != "mutated" and not args.cpu_only:
                    require(all(x["reason"] != "no_sample" for x in batch), "missing calibration")
    return raw, processes


def cost(rows):
    return median(r["total_ms"] for r in rows)


def comparison(jobs, results):
    rows = []
    for (group, repeat), n in jobs.items():
        sample = {mode: raw[group, repeat] for mode, raw in results.items()}
        routes = {(r["selected"], r["reason"]) for r in sample["auto"]}
        require(len(routes) == 1, "unstable selection")
        device, reason = routes.pop()
        category = ("mutated" if group == "mutated" else
                    "repeated" if repeat > 1 else "real" if group == "real" else "prefix")
        times = {mode: dict(median=cost(run),
                            roundtrip=median(r.get("ipc_ms", r["total_ms"]) for r in run),
                            evaluate=median(r["evaluate_ms"] for r in run),
                            low=min(r["total_ms"] for r in run), high=max(r["total_ms"] for r in run))
                 for mode, run in sample.items()}
        row = dict(group=group, category=category, factor=repeat, rows=n, times_ms=times,
                   selected=device, reason=reason)
        if "cuda" in sample:
            best = min(("cpu", "cuda"), key=lambda mode: times[mode]["median"])
            row.update(best=best, miss=device != best,
                       extra_ms=times["auto"]["median"] - times[best]["median"])
        rows.append(row)
    return rows


def misses(rows):
    if not rows or "miss" not in rows[0]:
        return None
    def summary(samples):
        missed = sum(int(x["miss"]) for x in samples)
        return dict(misses=missed, total=len(samples), rate=missed / len(samples))
    return dict(overall=summary(rows), categories={
        category: summary([r for r in rows if r["category"] == category])
        for category in sorted({r["category"] for r in rows})})


def run(args):
    out = args.out
    out.mkdir(parents=True)
    start = perf_counter()
    corpus = prepare(args.stage, out)
    corpus["lean"] = lean(out)
    setup_ms = (perf_counter() - start) * 1000
    labels = [json.loads(line) for line in (out / "sources.jsonl").read_text().splitlines()]
    lines = (out / "lookup.rows").read_text().splitlines()
    expected = (out / "lookup.expected").read_text().splitlines()
    records = [tuple(map(int, (a + " " + b).split())) for a, b in zip(lines, expected, strict=True)]
    modes = ("cpu", "auto") if args.cpu_only else MODES
    report = dict(corpus=corpus, workers=args.workers, rounds=args.rounds, setup_ms=setup_ms,
                  cpu_only=args.cpu_only, splits={}, process_audit={})
    for split in ["train", "test", "all"]:
        folder = out / split
        jobs = batches(folder, split, labels, records)
        order = (["cpu"] if args.cpu_only else ["cpu", "cuda", "both"]) if split == "train" else modes
        def hashes():
            return {p.name: digest(p) for p in folder.iterdir() if p.is_file()}
        manifest = hashes()
        raw, processes = interleave(args, split, folder, order, jobs)
        samples = {mode: {(g, f): v for (_, g, _, f), v in table.items()} for mode, table in raw.items()}
        require(hashes() == manifest, "compact inputs changed")
        evidence = dict(manifest=manifest, process=processes, real=jobs["real", 1])
        if split == "train":
            if not args.cpu_only:
                (out / "costs.txt").write_text(profile(raw, args.workers, processes["cuda"]["init_ms"]))
        else:
            evidence["batches"] = comparison(jobs, samples)
            evidence["auto"] = misses(evidence["batches"])
        report["splits"][split] = evidence
    require(report["splits"]["train"]["real"] + report["splits"]["test"]["real"]
            == report["splits"]["all"]["real"] == corpus["classes"]["executor"], "incomplete split")
    # Measure process startup and full raw-column reaggregation separately.
    for mode in modes:
        times = []
        for trial in range(3):
            records, elapsed = timed(command(args, mode, out), out / f"audit-{trial}-{mode}.jsonl")
            [record] = records
            validate_route(record, mode)
            require(record["rows"] == corpus["rows"] and digest(out / "lookup.rows") == corpus["input"],
                    "wrong audit batch")
            compare(out / "lookup.expected", out / f"{mode}.rows", mode)
            times.append(elapsed)
        report["process_audit"][mode] = dict(median_ms=median(times), process_ms=times)
    (out / "comparison.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(dict(test=report["splits"]["test"]["auto"], process=report["process_audit"])))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--binary", type=Path, default=RUST / "target/release/zf-trace")
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--rounds", type=int, default=7)
    parser.add_argument("--cpu-only", action="store_true", help="smoke test without GPU measurements")
    opts = parser.parse_args()
    require(1 <= opts.rounds <= 100 and 1 <= opts.workers <= 256, "invalid rounds or workers")
    run(opts)
