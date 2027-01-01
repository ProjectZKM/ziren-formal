"""Compare independent observations to Lean under a pinned offline input profile."""
import argparse
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
NAMES = ["request", "answer", "pegin", "graph", "init", "cancel", "proceed", "unlock", "unstake", "lock"]
FIELDS = ["success", "withdrawal", "pegin", "stake", "lock", "custody", "wallet", "gatewayBalance"]


def unique(pairs):
    if len(dict(pairs)) != len(pairs):
        raise ValueError("Duplicate JSON key")
    return dict(pairs)


def load(path):
    return json.loads(path.read_text(), object_pairs_hook=unique)


def same(a, b):
    # Python's native equality would accept True in place of the integer 1.
    return json.dumps(a, sort_keys=True) == json.dumps(b, sort_keys=True)


def profile():
    plan = load(HERE / "inputs.json")
    rev = load(ROOT / "sources.json")["GOATNetwork/bitvm-L2-contracts"]["rev"]
    if (plan["binding"]["source"] != rev or plan["binding"]["profile"] != "foundry-single-graph-v1"
            or plan["initial"][:2] != [0, 0] or not plan["calls"]):
        raise ValueError("Stale or unsupported input profile")
    return plan


def expected(plan):
    # The model sees only the independently reviewed prestate and ordered commands.
    lines = [" ".join(map(str, plan["initial"][2:]))]
    for call in plan["calls"]:
        lines.append(f'{NAMES.index(call["call"])} {call["amount"]}')
    stdout = subprocess.check_output(["lean", "--run", "tests/BitVMHistory.lean"], cwd=ROOT,
                                     input="\n".join(lines) + "\n", text=True)
    rows = [json.loads(s) for s in stdout.splitlines()]
    if len(rows) != len(plan["calls"]) or any(len(row) != len(FIELDS) for row in rows):
        raise RuntimeError("Incomplete Lean result")
    return rows


def unknown(index, reason):
    return {"result": "Unknown", "index": index, "reason": reason}


def compare(trace, plan, rows):
    if not isinstance(trace, dict) or trace.keys() != plan.keys():
        return unknown(0, "trace schema")
    for field in ("binding", "initial", "evidence"):
        if not same(trace[field], plan[field]):
            return unknown(0, field)
    calls = trace["calls"]
    if not isinstance(calls, list):
        return unknown(0, "calls")
    for i, (cmd, want) in enumerate(zip(plan["calls"], rows, strict=True)):
        if i >= len(calls):
            return unknown(i, "incomplete history")
        actual = calls[i]
        if not isinstance(actual, dict) or set(actual) != set(cmd) | {"observed"}:
            return unknown(i, "call schema")
        if not same({k: actual[k] for k in cmd}, cmd):
            return unknown(i, "input, order or calldata")
        got = actual["observed"]
        if (not isinstance(got, list) or len(got) != len(FIELDS)
                or any(type(x) is not int or not 0 <= x < 2**256 for x in got)
                or got[0] > 1 or got[1] > 5 or got[2] > 6):
            return unknown(i, "missing or invalid observation")
        if got != want:
            changes = {k: {"expected": x, "observed": y}
                       for k, x, y in zip(FIELDS, want, got, strict=True) if x != y}
            return {"result": "Mismatch", "index": i, "call": cmd["call"], "differences": changes}
    if len(calls) != len(rows):
        return unknown(len(rows), "unbound suffix")
    return {"result": "Match", "profile": plan["binding"]["profile"], "calls": len(rows)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("history", type=Path)
    args = parser.parse_args()
    plan = profile()
    try:
        trace = load(args.history)
    except (OSError, ValueError):
        result = unknown(0, "missing or invalid JSON")
    else:
        result = compare(trace, plan, expected(plan))
    print(json.dumps(result, sort_keys=True))
    return {"Match": 0, "Mismatch": 1, "Unknown": 2}[result["result"]]


if __name__ == "__main__":
    raise SystemExit(main())
