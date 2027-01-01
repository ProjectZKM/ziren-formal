"""Project the proxy run into event counts. Reward and BTC delivery are outside the profile."""
from collections import Counter
from itertools import permutations

from contract import require


def bound(row, raw):
    return raw["source"] == row["sources"]["bitvm-l2"]["GOATNetwork/bitvm-L2-contracts"]


def normalize(raw):
    require(raw["schema"] == "goat-settlement-v1", "Unknown proxy report")
    fields = raw["fields"]
    require(fields == ["success", "withdrawal", "pegin", "escrow", "refund", "burn"], "Unknown fields")
    expected = set(permutations(["init", "init", "cancel", "proceed", "proceed"]))
    schedules, totals, commits = [], Counter(), 0
    for order in raw["schedules"]:
        key = tuple(order["actions"])
        require(key in expected, "Invalid or repeated schedule")
        expected.remove(key)
        frames = []
        for action, step in zip(key, order["steps"], strict=True):
            want = dict(zip(fields, step["expected"], strict=True))
            got = dict(zip(fields, step["observed"], strict=True))
            commits += want["success"]
            frames.append(dict(action=action, ledger={k: want[k] for k in fields[3:]},
                               ok=want["success"], expected=want, observed=got, balances=step["balances"]))
        last = frames[-1]["ledger"]
        totals[tuple(last.values())] += 1
        schedules.append(dict(name="withdrawal", frames=frames, retries=[]))
    require(not expected and raw["scheduleCount"] == len(schedules)
            and raw["postStateCount"] == 5*len(schedules), "Incomplete proxy run")
    histogram = [dict(escrow=e, refund=r, burn=b, schedules=n) for (e,r,b),n in sorted(totals.items())]
    require(all(x in histogram for x in raw["outcomes"]) and len(histogram) == len(raw["outcomes"]),
            "Inconsistent escrow histogram")
    history = raw["history"]
    calls = [dict(action=x["call"], expected=dict(zip(history["fields"], x["expected"], strict=True)),
                  observed=dict(zip(history["fields"], x["observed"], strict=True))) for x in history["calls"]]
    require(len(calls) == 13, "Incomplete history")
    return dict(summary=dict(schedules=len(schedules), post_states=raw["postStateCount"],
                             committed=commits, rolled_back=raw["postStateCount"]-commits),
                ledger=histogram, recovery={}, history=calls, controls=history["controls"],
                scope=raw["scope"], schedules=schedules, axioms=raw.get("axioms", {}),
                opening=raw["opening"], command="make check-goat-settlement",
                observed=raw["differential"]["result"] == "Match")
