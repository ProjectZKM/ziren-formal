"""Supply the fixed plan and independent Foundry observations separately to Lean."""
from copy import deepcopy
from pathlib import Path
import argparse
import subprocess

import replay


def check(trace, plan):
    if not isinstance(trace, dict) or trace.keys() != plan.keys() or not isinstance(trace["calls"], list):
        return "missing 0"
    if any(not replay.same(trace[k], plan[k]) for k in ("binding", "initial", "evidence")):
        return "missing 0"
    lines = [" ".join(map(str, plan["initial"][2:]))]
    for index, command in enumerate(plan["calls"]):
        if index >= len(trace["calls"]):
            return f"missing {index}"
        row = trace["calls"][index]
        if (not isinstance(row, dict) or row.keys() != command.keys() | {"observed"} or
                not replay.same(command, {k: row[k] for k in command})):
            return f"missing {index}"
        obs = row["observed"]
        if (not isinstance(obs, list) or len(obs) != len(replay.FIELDS) or
                any(type(n) is not int or not 0 <= n < 2**256 for n in obs) or
                obs[0] > 1 or obs[1] > 5 or obs[2] > 6):
            return f"missing {index}"
        fields = [replay.NAMES.index(command["call"]), command["amount"],
                  replay.NAMES.index(row["call"]), row["amount"], *obs]
        lines.append(" ".join(map(str, fields)))
    if len(trace["calls"]) != len(plan["calls"]):
        return f"missing {len(plan['calls'])}"
    return subprocess.check_output(["lean", "--run", "tests/ObservedHistory.lean"], cwd=replay.ROOT,
                                   text=True, input="\n".join(lines)+"\n").strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("history", type=Path)
    args = parser.parse_args()
    trace, plan = replay.load(args.history), replay.profile()
    result = check(trace, plan)
    if result != "matched":
        raise SystemExit(result)
    if replay.compare(trace, plan, replay.expected(plan))["result"] != "Match":
        raise SystemExit("Independent history comparison disagrees")
    bad = deepcopy(trace)
    bad["calls"][6]["observed"][replay.FIELDS.index("lock")] += 1
    result = check(bad, plan)
    if result != "differs 6":
        raise SystemExit(f"Unexpected mismatch control {result}")
    bad["calls"].pop()
    if check(bad, plan) != f"missing {len(plan['calls'])-1}":
        raise SystemExit("Partial input must take precedence")
    print(f"PASS {len(plan['calls'])} independent observations, differing lock at 6 and incomplete plan")


if __name__ == "__main__":
    main()
