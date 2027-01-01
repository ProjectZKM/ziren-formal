"""Keep projected principal and independently sampled fixture balances separate."""
from itertools import permutations

from contract import require


def bound(row, raw):
    return raw["sources"] == row["sources"]["metis-erc20"]


def totals(rows):
    result = dict(delivered=0, refunded=0, pending=0)
    for row in rows:
        for key, field in (("delivered", "delivered"), ("refunded", "refunded"), ("pending", "outstanding")):
            result[key] += int(row["ledger"][field] != 0)
    return result


def normalize(raw):
    require(raw["schema_version"] == 1 and raw["amount"] == 30, "Unknown transfer profile")
    remaining = {(d, p) for d in ("deposit", "withdrawal")
                 for p in permutations(["strict", "non_strict", "cancel", "refund", "refund"])}
    evidence = raw["evidence"]
    native = all(evidence[k]["status"] == "passed" for k in ("contracts", "balances"))
    schedules = []
    for trace in raw["traces"]:
        identity = trace["direction"], tuple(trace["actions"])
        require(identity in remaining, "Unexpected or repeated transfer order")
        remaining.remove(identity)
        expected = trace["expected"]
        observed = trace.get("native")
        require(native == bool(observed), "Inconsistent native evidence")
        entry = dict(name=identity[0], send=dict(action="send", expected=expected["send"],
                     observed=observed["send"] if observed else None))
        for key, actions in (("frames", trace["actions"]), ("retries", ["refund"]*2)):
            values = observed[key] if observed else [None]*len(actions)
            entry[key] = []
            for action, item, want, got in zip(actions, trace[key], expected[key], values, strict=True):
                require(item["action"] == action, "Unexpected input")
                ledger = {k:item[k] for k in ("delivered", "refunded", "outstanding")}
                require(sum(ledger.values()) == item["principal"] == raw["amount"]
                        and all(v in (0, raw["amount"]) for v in ledger.values()), "Invalid principal")
                entry[key].append(dict(action=action, ledger=ledger, ok=item["ok"],
                                       changed=item["changed"], expected=want, observed=got))
        schedules.append(entry)
    require(not remaining, "Missing transfer orders")
    summary = dict(schedules=len(schedules), post_states=len(schedules)*5,
                   unchanged_successes=sum(f["ok"] and not f["changed"] for s in schedules for f in s["frames"]),
                   **totals(s["frames"][-1] for s in schedules))
    recovery = dict(post_states=len(schedules)*2, **totals(s["retries"][-1] for s in schedules))
    require(summary == raw["summary"] and recovery == raw["after_retries"], "Inconsistent transfer totals")
    pending = [i for i,s in enumerate(schedules) if s["frames"][-1]["ledger"]["outstanding"]]
    return dict(summary=summary, ledger={"amount": raw["amount"], "pending_schedules": pending},
                recovery=recovery, history=[], controls={}, schedules=schedules, opening=["send"],
                scope={k:evidence[k] for k in ("contracts","balances")}, observed=native,
                command="make check-metis-settlement"+("-native" if native else ""),
                axioms=evidence["model"]["axioms"])
