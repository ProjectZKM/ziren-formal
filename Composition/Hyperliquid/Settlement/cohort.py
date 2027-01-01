"""Offline BTC liquidation replay. All monetary comparisons use exact rationals."""
from collections import Counter
from datetime import datetime, timezone
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
DISCOVERY = "2026-12-26"
MICRO = 10**6
RULES = ("exact", "micro_price", "remaining_cost", "whole_dollar")
PIN = "505d5e9ee951e682c39681ab8731d8a616e9f76bd1713576da3237986a42dc18"


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def units(x, scale):
    v = Q(x) * scale
    require(v.denominator == 1, "off-grid value")
    return int(v)


def projections(case):
    """Compute all candidates before looking at reported PnL. Fees are separate."""
    side = case["side"]
    require(side in ("Long", "Short"), "position side")
    sign = 1 if side == "Long" else -1
    pos = cost = remaining = 0
    last = -1
    trades = set()
    predicted = []
    for t, tid, action, start, quantity, price in case["trades"]:
        require(t >= last and tid not in trades, "time order or duplicate trade")
        trades.add(tid)
        last = t
        n = units(quantity, 100000)
        px = Q(price)
        require(n > 0 and px > 0 and units(start, 100000) == sign * pos, "position continuity")
        value = units(px * n / 100000, MICRO)
        if action == "open":
            require(not predicted, "opening after liquidation")
            pos += n
            cost += value
            remaining = cost
            continue
        require(0 < n <= pos and action in ("market", "backstop"), "invalid close")
        require((action == "backstop") == (n == pos), "residual must end flat in a backstop")
        if not predicted:
            average = Q(cost, pos * 10)  # USDC/BTC
        share = remaining * n // pos
        remaining -= share
        pos -= n

        def pnl(avg):
            return int(sign * (px - avg) * n * 10)

        predicted.append([pnl(average), pnl(Q(int(average * MICRO), MICRO)),
                          sign * (value - share), pnl(int(average))])
    require(pos == remaining == 0 and predicted, "not a closed position")
    time, tid, action, _, n, px = case["trades"][-1]
    require(case["vault"] == [time, tid, n, px] and action == "backstop", "vault counterfill")
    require(time == case["time"] and case["mode"] == {"Isolated": {"asset": 0}},
            "isolated BTC transaction")
    return predicted


def replay(case):
    predicted = projections(case)
    observed = case["observed"]
    require(len(observed) == len(predicted), "missing close observation")
    return [[pred[i] - units(obs, MICRO) for pred, obs in zip(predicted, observed, strict=True)]
            for i in range(len(RULES))]


def utc(ts):
    return datetime.fromtimestamp(ts / 1000, timezone.utc).date().isoformat()


def scores(pairs):
    result = {}
    for i, name in enumerate(RULES):
        errors = [es[i] for _, es in pairs]
        residuals = Counter(x for row in errors for x in row)
        result[name] = dict(positions=sum(not any(row) for row in errors),
                            exact_fills=residuals[0], fills=residuals.total(),
                            min=min(residuals), max=max(residuals),
                            negative=sum(n for d, n in residuals.items() if d < 0),
                            positive=sum(n for d, n in residuals.items() if d > 0),
                            within_one=sum(residuals[x] for x in (-1, 0, 1)),
                            max_abs_position=max(abs(sum(row)) for row in errors),
                            first_error=next(([c["tx"], j, x] for c, es in pairs
                                              for j, x in enumerate(es[i]) if x), None))
    return result


def report(data):
    cases = data["positions"]
    for key in ("accountDigest", "tx"):
        require(len({c[key] for c in cases}) == len(cases), f"duplicate {key}")
    blocks = {b["time"]: b for b in data["blocks"]}
    require(len(blocks) == len(data["blocks"]), "duplicate block time")
    seen = set()
    groups = {"validation": [], "exploration": []}
    for c in cases:
        block = blocks[c["time"]]
        index = c["index"]
        key = (block["height"], index)
        require(0 <= index < block["count"] and key not in seen, "block position")
        seen.add(key)
        day = utc(c["time"])
        group = "exploration" if day >= DISCOVERY else "validation"
        groups[group].append((c, replay(c)))
    require(data["candidates"] == len(cases) + sum(data["excluded"].values()), "coverage")
    result = {"candidates": data["candidates"], "excluded": data["excluded"]}
    for label, pairs in groups.items():
        by_day = Counter(utc(c["time"]) for c, _ in pairs)
        by_block = Counter(blocks[c["time"]]["height"] for c, _ in pairs)
        by_stratum = Counter(c["side"] + (" market+backstop" if len(e[0]) > 1 else " backstop")
                             for c, e in pairs)
        strata = {}
        for name in sorted(by_stratum):
            group = [(c, e) for c, e in pairs if c["side"] + (
                " market+backstop" if len(e[0]) > 1 else " backstop") == name]
            strata[name] = {rule: stats["positions"] for rule, stats in scores(group).items()}
        result[label] = dict(matches_by_stratum=strata, positions=len(pairs), days=by_day, blocks=by_block, strata=by_stratum,
                             rules=scores(pairs))
    return result


def load():
    raw = (HERE / "cohort.json").read_bytes()
    require(hashlib.sha256(raw).hexdigest() == PIN, "changed cohort")
    return json.loads(raw)


if __name__ == "__main__":
    print(json.dumps(report(load()), indent=2))
