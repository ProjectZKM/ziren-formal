"""Compare registered property checks on trusted, pre-warmed Git worktrees."""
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
from tools.reports import contract as c, impact, plan

BASE = "42a00f95f2547172d2e950acc12ef77b53c3749c"
BRIDGES = "4a7489aa6c33b89f442222cddefbb5e88c66699f"
BTC = "60e8d5eeed3d33d53ece5ee0de664ea5b461a454"
PAIRS = [
    ("bridges", BASE, BRIDGES, {"goat-settlement", "metis-settlement"}),
    ("btc", BRIDGES, BTC, {"hyperliquid-margin", "hyperliquid-liquidation"}),
]


def benchmark(work, output, warmed):
    output.mkdir(parents=True, exist_ok=False)
    suite = dict(scope=plan.SCOPE, controller=plan.controller(), resources={
        k: os.environ.get(k) for k in ("LEAN_NUM_THREADS", "CARGO_BUILD_JOBS")},
        affinity=sorted(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else None,
        pairs=[])
    warm = {}
    for name, commit in (("data", BASE), ("bridges", BRIDGES), ("btc", BTC)):
        root = work/name
        c.require(impact._resolve(root, commit) == commit, "missing target")
        folder = (warmed or output)/(name+"-warm")
        if not warmed:
            subprocess.run([ROOT/"zf", "--root", root, "verify", "--full", "--commit", commit,
                            "--output", folder], check=True)
        path = folder/"receipt.json"
        digest = sha256(path.read_bytes()).hexdigest()
        r = plan.read_receipt(path, commit, digest)
        c.require(all(t["action"] == "run" for t in r["checks"].values()), "need full warmup")
        warm[commit] = path, digest, r

    for name, base, commit, expected in PAIRS:
        path, digest, prior = warm[base]
        target = warm[commit][2]
        c.require(target["base"] == base and target["environment"] == prior["environment"],
                  "inconsistent warmups")
        runs = []
        for i, mode in enumerate(("full", "incremental", "incremental", "full")):
            label = f"{name}-{i}-{mode}"
            argv = [ROOT/"zf", "--root", work/name, "verify", "--commit", commit, "--base", base,
                    "--output", output/label, "--json"]
            if mode == "full":
                argv.append("--full")
            else:
                argv.extend(["--receipt", path, "--receipt-sha256", digest])
            print(label, time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), flush=True)
            with (output/(label+".json")).open("wb") as log:
                start = time.perf_counter()
                subprocess.run(argv, stdout=log, check=True)
                wall = time.perf_counter()-start
            r = plan.read_receipt(output/label/"receipt.json", commit)
            c.require(r["environment"] == target["environment"] and r["base"] == base
                      and r["impact"] == "affected" and not r["plan"]["provisional"], "invalid comparison")
            rerun = {k for k,v in r["checks"].items() if v["action"] == "run"}
            c.require(rerun == (set(plan.COMMANDS) if mode == "full" else expected), str(rerun))
            claims = set()
            for key, item in r["checks"].items():
                for field in ("inputs", "proofs", "status", "exit", "command"):
                    c.require(item[field] == target["checks"][key][field], f"mismatch {key}.{field}")
                claims.update(item["proofs"])
                c.require(item["origin"] == (commit if key in rerun else base), "wrong evidence origin")
                if key not in rerun:
                    c.require(item["log"] == prior["checks"][key]["log"], "wrong log")
            c.require(len(claims) == 16, "incomplete claim coverage")
            runs.append(dict(label=label, mode=mode, seconds=round(wall, 4),
                             analysis_seconds=r["analysis_seconds"], ran=sorted(rerun),
                             reused=sorted(plan.COMMANDS.keys()-rerun), claims=len(claims)))
            print(runs[-1], flush=True)
        averages = {mode: mean(x["seconds"] for x in runs if x["mode"] == mode)
                    for mode in ("full", "incremental")}
        suite["pairs"].append(dict(base=base, target=commit, baseline_sha256=digest, runs=runs,
                                   means=averages, speedup=averages["full"]/averages["incremental"]))
        (output/"summary.json").write_text(json.dumps(suite, indent=2)+"\n")
        print(name, averages, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path, help="parent of data, bridges and btc worktrees")
    parser.add_argument("output", type=Path, help="new directory outside all three worktrees")
    parser.add_argument("--warmed", type=Path, help="reuse this driver's full warmups")
    args = parser.parse_args()
    benchmark(args.work.resolve(), args.output.resolve(), args.warmed and args.warmed.resolve())
