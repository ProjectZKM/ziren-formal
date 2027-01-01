"""Replay a frozen history and compare all distinct five-action schedules to fresh EVM runs."""
import argparse
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))

from Composition.BitVM.History import replay
from Composition.BitVM.Settlement.proxy import OPENING, PATHS, OBSERVATIONS, collect
from Projects.BitVML2Contracts.sources import REV, check

FIXTURE = HERE / "bitvm-foundry.json"
COUNTS = ("escrow", "refund", "burn")
FIELDS = ("success", "withdrawal", "pegin", *COUNTS)
OUTCOMES = {(1, 0, 1): 18, (1, 1, 0): 3, (2, 1, 1): 3, (2, 1, 0): 3, (1, 0, 0): 3}
# The proxy fixture requests 1,000,000 sats. pegBTC has 18 decimals.
UNIT = 1_000_000 * 10**10


def history():
    plan = replay.profile()
    trace = replay.load(FIXTURE)
    rows = replay.expected(plan)
    match = replay.compare(trace, plan, rows)
    check(match["result"] == "Match" and len(rows) == 13, f"Unexpected original verdict {match}")
    variants = {}
    for name in ("lockPlusOne", "swap", "truncate", "duplicateTail", "version"):
        changed = deepcopy(trace)
        calls = changed["calls"]
        if name == "lockPlusOne":
            calls[6]["observed"][replay.FIELDS.index("lock")] += 1
        elif name == "swap":
            calls[5], calls[6] = calls[6], calls[5]
        elif name == "truncate":
            calls.pop()
        elif name == "duplicateTail":
            calls.append(deepcopy(calls[-1]))
        else:
            changed["binding"]["profile"] = "foundry-single-graph-v2"
        variants[name] = replay.compare(changed, plan, rows)
    lock = rows[6][replay.FIELDS.index("lock")]
    first = variants["lockPlusOne"]
    check(first == {"result": "Mismatch", "index": 6, "call": "unlock",
                    "differences": {"lock": {"expected": lock, "observed": lock + 1}}},
          f"Expected the first difference at unlock, got {first}")
    for name, index in (("swap", 5), ("truncate", 12), ("duplicateTail", 13), ("version", 0)):
        verdict = variants[name]
        check(verdict["result"] == "Unknown" and verdict["index"] == index,
              f"Unexpected {name} result {verdict}")
    # Preserve decimal precision in browser clients as well as the original verdict.
    calls = [{"index": call["index"], "call": call["call"],
              "expected": list(map(str, row)), "observed": list(map(str, call["observed"]))}
             for call, row in zip(trace["calls"], rows, strict=True)]
    return {"binding": trace["binding"], "sha256": sha256(FIXTURE.read_bytes()).hexdigest(),
            "match": match, "controls": variants, "fields": replay.FIELDS, "calls": calls,
            "firstDifference": {"index": 6, "call": "unlock", "field": "lock",
                                "expected": str(lock), "observed": str(lock + 1)}}


def model():
    out = subprocess.check_output(["lean", "-DwarningAsError=true", "--run", "tests/GoatSettlement.lean"],
                                  cwd=ROOT, text=True)
    reports = re.findall(r"^'([\w.]+)' (?:does not depend on any axioms|"
                         r"depends on axioms: \[([^\]]*)\])$", out, re.M)
    names = {"Composition.BitVM.Settlement." + name
             for file in HERE.glob("*.lean") for name in re.findall(r"^theorem ([\w.]+)", file.read_text(), re.M)}
    check(len(reports) == len(names) >= 7 and {n for n, _ in reports} == names, "Incomplete axiom report")
    audited = {}
    for name, axioms in reports:
        used = {s.strip() for s in axioms.split(",") if s.strip()}
        extra = used - {"Classical.choice", "Quot.sound", "propext"}
        check(not extra, f"Unexpected axioms in {name}: {extra}")
        audited[name] = sorted(used)
    opening, *rows = [json.loads(line) for line in out.splitlines() if line.startswith("[")]
    check(tuple(r[0] for r in opening) == OPENING and all(r[1] == 1 for r in opening), "Bad opening")
    paths = {tuple(r[0] for r in path): path for path in rows}
    check(len(rows) == len(paths) == 30 and set(paths) == set(PATHS), "Missing or repeated schedules")
    print(f"Audited {len(names)} theorems and all 30 distinct schedules")
    return opening, paths, audited


def classify(before, after):
    # Infer the event solely from observed pegBTC deltas, independently of action and status.
    movement = tuple(x - y for x, y in zip(after[4:7], before[4:7], strict=True))
    moves = {(UNIT, -UNIT, 0): (1, 0, 0), (-UNIT, UNIT, 0): (0, 1, 0),
             (-UNIT, 0, -UNIT): (0, 0, 1), (0, 0, 0): (0, 0, 0)}
    check(movement in moves, f"Unexpected pegBTC movement {movement}")
    return moves[movement]


def balances(row):
    return dict(zip(OBSERVATIONS[4:], map(str, row[4:]), strict=True))


def compare(opening, model_paths, observed):
    check(set(observed) == set(model_paths), "Model and proxy paths differ")
    schedules, histogram = [], Counter()
    accepted = 0
    initial = observed[PATHS[0]][:4]
    check([row[:4] for row in initial] == opening, "Opening mismatch")
    check(initial[-1][7:] == [10**18] * 3, "Unexpected collateral prestate")
    for order in PATHS:
        rows = observed[order]
        check(rows[:4] == initial, f"Inconsistent opening for {order}")
        counts, prior, steps = (0, 0, 0), initial[-1], []
        for i, (want, got) in enumerate(zip(model_paths[order], rows[4:], strict=True)):
            label = f"{order} step {i}"
            check(got[7:] == prior[7:], f"Collateral changed at {label}")
            delta = classify(prior, got)
            counts = tuple(x + y for x, y in zip(counts, delta, strict=True))
            escrow, refund, burn = counts
            check(burn + refund <= escrow and burn <= 1, f"Unbacked event at {label}")
            check(got[1] or got[2:] == prior[2:], f"Revert changed state at {label}")
            actual = got[:4] + list(counts)
            check(actual == want, f"First difference at {label}: expected {want}, observed {actual}")
            accepted += got[1]
            steps.append({"expected": want[1:], "observed": actual[1:], "balances": balances(got)})
            prior = got
        histogram[counts] += 1
        schedules.append({"actions": [replay.NAMES[k] for k in order], "steps": steps})
    check(histogram == OUTCOMES, f"Unexpected final counts {histogram}")
    outcomes = [dict(zip(COUNTS, c, strict=True), schedules=n) for c, n in histogram.items()]
    total = sum(len(s["steps"]) for s in schedules)
    check(total == 150 and 0 < accepted < total, "Incomplete transaction coverage")
    return {"scheduleCount": len(schedules), "postStateCount": total, "outcomes": outcomes,
            "opening": [replay.NAMES[k] for k in OPENING], "fields": FIELDS, "schedules": schedules,
            "differential": {"result": "Match", "accepted": accepted, "rejected": total - accepted,
                             "initialBalances": balances(initial[-1]), "escrowUnit": str(UNIT)}}


def revision(explicit):
    if explicit is None:
        try:
            git = subprocess.run(["git", "rev-parse", "--show-toplevel", "HEAD"], cwd=ROOT,
                                 capture_output=True, text=True)
        except FileNotFoundError:
            return "unknown"
        lines = git.stdout.splitlines()
        if git.returncode or len(lines) != 2 or Path(lines[0]).resolve() != ROOT:
            return "unknown"
        explicit = lines[1]
    check(re.fullmatch("[0-9a-f]{40}", explicit), "Expected a full verification commit")
    return explicit


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", help="Verification commit for a source archive without Git metadata")
    commit = revision(parser.parse_args().revision)
    record = history()
    opening, paths, audited = model()
    fresh, observed = collect()
    check(replay.same(fresh, replay.load(FIXTURE)), "Local capture diverged from the frozen history")
    result = {"schema": "goat-settlement-v1", "source": REV, "verification_revision": commit,
              "history": record, "axioms": audited,
              "scope": {"environment": "local Foundry proxies", "headers": "fixture",
                        "graphs": 1, "operators": 1, "variables": ["operator pegBTC", "stake collateral"],
                        "excluded": ["BTC principal delivery", "rewards", "Bitcoin finality"]},
              **compare(opening, paths, observed)}
    destination = ROOT / ".work/goat-settlement.json"
    destination.write_text(json.dumps(result, sort_keys=True) + "\n")
    print("Matched 13 calls and five controls, 30 proxy schedules, 150 poststates"
          f" ({result['differential']['accepted']} accepted, {result['differential']['rejected']} rejected)")
    print(destination.relative_to(ROOT))


if __name__ == "__main__":
    main()
