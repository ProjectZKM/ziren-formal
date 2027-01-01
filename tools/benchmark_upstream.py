"""Measure the seven registered checks against three real upstream histories."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
from statistics import mean
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools.reports import contract as c, plan
from tools.reports.upstream_run import GOAT, METIS, SDK

FORMAL = "60e8d5eeed3d33d53ece5ee0de664ea5b461a454"
CASES = [
    ("goat", GOAT, "89dbee25eefe9545f465919515ea441e582cd141",
     "3fff0bc2aa2bf791a91fca0a3c4f0a695eee0a24"),
    ("metis", METIS, "dd5c8f75d136c2a20acc4ff3da377fd37f6f4459",
     "78c17d3428dbe4d914fc4533866397822b3a49d2"),
    ("hyperliquid", SDK, "67902e1e4de7eb7a6e2dd03191b557da696fe30f",
     "8d8e554faf30b53be91deb69679aba4ee8cdf626"),
]


def benchmark(root, histories, out):
    out.mkdir(parents=True, exist_ok=False)
    cmd = [ROOT/"zf", "--root", root]
    print("Full formal warmup", flush=True)
    with (out/"warm.json").open("wb") as stream:
        subprocess.run([*cmd, "verify", "--full", "--commit", FORMAL, "--output", out/"warm", "--json"],
                       check=True, stdout=stream)
    receipt = out/"warm/receipt.json"
    digest = sha256(receipt.read_bytes()).hexdigest()
    previous = plan.read_receipt(receipt, FORMAL, digest)
    cached = ["--receipt", receipt, "--receipt-sha256", digest]
    report = dict(scope=plan.SCOPE, controller=plan.controller(), formal=FORMAL,
                  affinity=sorted(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else None,
                  settings={k:os.environ.get(k) for k in ("LEAN_NUM_THREADS","CARGO_BUILD_JOBS")},
                  baseline_sha256=digest, cases=[])
    for name, repo, base, target in CASES:
        args = ["--repository", repo, "--checkout", histories/name, "--base", base, "--commit", target, "--json"]
        expected = {key for key in plan.COMMANDS if key.startswith(name+"-")}
        preview = subprocess.run([*cmd, "impact", *args, *cached], capture_output=True, check=False)
        (out/(name+"-plan.json")).write_bytes(preview.stdout)
        data = json.loads(preview.stdout)
        c.require(preview.returncode == int(data["status"]=="unknown"), "impact exit")
        tasks = data["plan"]["tasks"][1:]
        c.require(data["plan"]["provisional"] and {t["id"] for t in tasks if t["action"]=="run"} == expected,
                  "incorrect source plan")
        runs = []
        for n, mode in enumerate(("full", "incremental", "incremental", "full")):
            label = f"{name}-{n}-{mode}"
            argv = [*cmd, "verify", *args, "--output", out/label,
                    *(["--full"] if mode=="full" else cached)]
            print(label, time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), flush=True)
            with (out/(label+".json")).open("wb") as stream:
                start = time.perf_counter()
                subprocess.run(argv, stdout=stream, check=True)
                elapsed = time.perf_counter()-start
            r = plan.read_receipt(out/label/"receipt.json", FORMAL)
            jobs = {k for k,v in r["checks"].items() if v["action"]=="run"}
            c.require(jobs == (set(plan.COMMANDS) if mode=="full" else expected), "unexpected actual checks")
            c.require(not r["plan"]["provisional"] and r["environment"] == previous["environment"], "environment drift")
            source = r["source"]
            c.require(source["target"] == target and source["base"] == base and source["binding"]["paths"]
                      and source["recheck"] == sorted(expected), "source binding")
            if not runs:
                binding = source
            c.require(binding == source, "inconsistent upstream evidence")
            for key, v in r["checks"].items():
                original = previous["checks"][key]
                for field in ("status", "exit", "command", "inputs", "proofs"):
                    c.require(v[field] == original[field], f"{key} disagrees on {field}")
                if key not in jobs:
                    c.require(v["log"] == original["log"], "reused log changed")
            runs.append(dict(label=label, mode=mode, seconds=round(elapsed,4),
                             analysis_seconds=r["analysis_seconds"], executed=sorted(jobs),
                             reused=sorted(plan.COMMANDS.keys()-jobs)))
            print(round(elapsed,3), "seconds", len(jobs), "executed", flush=True)
        means = {k:mean(run["seconds"] for run in runs if run["mode"]==k) for k in ("full","incremental")}
        report["cases"].append(dict(project=name, source=binding, runs=runs, means=means,
                                    speedup=means["full"]/means["incremental"]))
        (out/"summary.json").write_text(json.dumps(report, indent=2)+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, help="trusted formal checkout at "+FORMAL)
    parser.add_argument("histories", type=Path, help="local upstream checkouts named goat, metis and hyperliquid")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    benchmark(args.root.resolve(), args.histories.resolve(), args.output.resolve())
