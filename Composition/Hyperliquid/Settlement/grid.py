"""One-tenth dollar entry-price hypothesis. Test separately from the original four."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
import json

from cohort import HERE, MICRO, RULES, load, projections, require, units
from collect_cohort import VAULT, project, read

PIN = "0c58d83176e17b231e6fb169c0d1257046fac72a83a916df381148a467ad86e4"
AUGUST = (1785542400000, 1788220800000)


def predict(trades, side):
    """A BTC lot times one tenth of a dollar is one micro-USDC."""
    require(side in ("Long", "Short"), "position side")
    position = cost = 0
    closes = []
    for _, _, role, _, sz, px in trades:
        n = units(sz, 100000)
        value = units(Q(px) * n / 100000, MICRO)
        if role == "open":
            cost += value
            position += n
        else:
            require(role in ("market", "backstop") and 0 < n <= position, "bad close")
            # Round only the displayed price used for realized PnL. Carry
            # the integer allocation remainder into any subsequent closes.
            entry = cost // position
            closes.append((value - n * entry) * (1 if side == "Long" else -1))
            cost -= (cost * n) // position
            position -= n
    require(position == cost == 0, "incomplete close")
    return closes


def validate(data, seen):
    ids = set()
    slots = set()
    blocks = {b["time"]: b for b in data["blocks"]}
    require(len(blocks) == len(data["blocks"]) and
            len({b["height"] for b in blocks.values()}) == len(blocks), "duplicate height")
    require(len(data["positions"]) + sum(data["excluded"].values()) == data["candidates"],
            "incomplete population")
    seen = set(seen)
    for c in data["positions"]:
        require(c["accountDigest"] not in seen and c["tx"] not in ids, "overlapping sample")
        seen.add(c["accountDigest"])
        ids.add(c["tx"])
        require(c["time"] in blocks, "block time")
        b = blocks[c["time"]]
        slot = b["height"], c["index"]
        require(AUGUST[0] <= c["time"] < AUGUST[1] and 0 <= c["index"] < b["count"]
                and slot not in slots, "invalid August action")
        slots.add(slot)
        # Independent position, trade order and vault checks.
        require(len(projections(c)) == len(c["observed"]), "incomplete observation")


def summarize(cases):
    errors = Counter()
    examples = []
    strata = Counter()
    matched = Counter()
    for c in cases:
        expected = predict(c["trades"], c["side"])
        deltas = [p - Q(o) * MICRO for p, o in zip(expected, c["observed"], strict=True)]
        errors.update(deltas)
        path = c["side"] + (" book and backstop" if len(expected) > 1 else " backstop")
        strata[path] += 1
        if any(deltas):
            j = next(j for j, e in enumerate(deltas) if e)
            examples.append(dict(tx=c["tx"], close=j, expected=expected[j], deltaMicro=str(deltas[j])))
        else:
            matched[path] += 1
    return dict(positions=len(cases), matched=matched.total(), fills=errors.total(),
                exact=errors[0], discrepancies=examples, errorCounts={str(n): f for n, f in errors.items()},
                submicro=sum(f for n, f in errors.items() if 0 < abs(n) < 1),
                paths=dict(strata), matchedPaths=dict(matched),
                byBlock=dict(Counter(c["time"] for c in cases)))


def baselines(cases):
    # Compare the original controls with the same unrounded ledger decimals.
    outcomes = [(projections(c), [Q(x) * MICRO for x in c["observed"]]) for c in cases]
    results = {}
    for j, name in enumerate(RULES):
        errors = [[pred[j] - obs for pred, obs in zip(rows, observed, strict=True)]
                  for rows, observed in outcomes]
        results[name] = dict(matched=sum(not any(row) for row in errors),
                             exact=sum(x == 0 for row in errors for x in row))
    return results


def sample():
    data = (HERE / "august.json").read_bytes()
    require(sha256(data).hexdigest() == PIN, "changed August observations")
    return json.loads(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--online", action="store_true")
    args = parser.parse_args()
    exploration = load()["positions"]
    fresh = sample()
    validate(fresh, {x["accountDigest"] for x in exploration})
    if args.online:
        page = read("userFillsByTime", user=VAULT, startTime=AUGUST[0], endTime=AUGUST[1] - 1,
                    aggregateByTime=False)
        selected = [x for x in page if x["coin"] == "BTC" and
                    x["dir"].startswith("Liquidated Isolated ")]
        require(project(selected) == fresh, "projection changed or public history expired")
    print(json.dumps(dict(exploration=summarize(exploration), excluded=fresh["excluded"],
                          validation=summarize(fresh["positions"]),
                          controls=baselines(fresh["positions"])), indent=2))


if __name__ == "__main__":
    main()
