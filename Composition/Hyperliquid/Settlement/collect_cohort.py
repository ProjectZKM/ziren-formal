"""Explicit public API refresh. Project only the fills belonging to one position."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
import json

from capture import read, require, select
from cohort import load

VAULT = '0xb0a55f13d22f66e6d495ac98113841b2326e9540'
DAY = 86_400_000


def liquidations():
    start = 1790812800000
    while start < 1798800000000:
        page = read('userFillsByTime', user=VAULT, startTime=start,
                    endTime=1798800000000, aggregateByTime=False)
        yield from page
        if len(page) < 2000:
            return
        start = max(t['time'] for t in page) + 1


def victim(peer):
    owner = peer["liquidation"]["liquidatedUser"]
    for days in (60, 3):
        rows = read('userFillsByTime', user=owner, startTime=peer["time"] - days * DAY,
                    endTime=peer["time"] + 1, aggregateByTime=False)
        if any(t["hash"] == peer["hash"] for t in rows):
            break
    return [t for t in rows if t["coin"] == "BTC"]


def block(time, hashes):
    height = read("txDetails", hash=hashes[0])["tx"]["block"]
    b = read("blockDetails", height=height)["blockDetails"]
    require(b["height"] == height and len(b["txs"]) == b["numTxs"], "partial block")
    return dict(hash=b["hash"], height=height, time=b["blockTime"], count=b["numTxs"],
                rows=[dict(position=j, **select(t, "hash", "action", "error"))
                      for j, t in enumerate(b["txs"]) if t["hash"] in hashes])


def project(fills, fetch=victim, at=block):
    peers = {}
    for f in fills:
        if f["coin"] == "BTC" and f.get("liquidation"):
            require(peers.setdefault(f["hash"], f) == f, "ambiguous backstop")
    excluded = Counter()
    included = {}
    for key, peer in sorted(peers.items()):
        if peer["dir"].startswith("Liquidated Cross "):
            excluded["cross"] += 1
            continue
        side = peer["dir"].split()[-1]
        require(peer["dir"] == "Liquidated Isolated " + side, "margin mode")
        owner = peer["liquidation"]["liquidatedUser"]
        rows = fetch(peer)
        ends = [i for i, t in enumerate(rows) if (t["hash"], t["tid"]) == (key, peer["tid"])]
        if not ends:
            excluded["missing backstop"] += 1
            continue
        end, = ends
        starts = [i for i, t in enumerate(rows[:end]) if Q(t["startPosition"]) == 0]
        if not starts:
            excluded["no flat entry"] += 1
            continue
        legs = rows[starts[-1]:end+1]
        if any(t["dir"] != "Open " + side and
               t.get("liquidation", {}).get("liquidatedUser") != owner for t in legs):
            excluded["other closes"] += 1
            continue
        endfill = legs[-1]
        require(endfill["dir"] == peer["dir"] and endfill["liquidation"] == peer["liquidation"]
                and endfill["side"] != peer["side"], "counterparty")
        trades, observed = [], []
        for t in legs:
            require(t["coin"] == "BTC" and t["feeToken"] == "USDC", "unexpected market")
            opening = t["dir"] == "Open " + side
            require((t["side"] == "B") == (opening == (side == "Long")), "side")
            kind = "open" if opening else t["liquidation"]["method"]
            trades.append([t["time"], t["tid"], kind, t["startPosition"], t["sz"], t["px"]])
            if not opening:
                observed.append(t["closedPnl"])
        if any(prev[2] != "open" and nxt[2] == "open" for prev, nxt in zip(trades, trades[1:])):
            excluded["added after liquidation began"] += 1
            continue
        included[key] = dict(accountDigest=sha256(owner.encode()).hexdigest(), tx=key,
                             side=side, time=peer["time"], trades=trades, observed=observed,
                             vault=[peer["time"], peer["tid"], peer["sz"], peer["px"]])
    blocks = []
    for time in sorted({c["time"] for c in included.values()}):
        keys = [k for k, c in included.items() if c["time"] == time]
        b = at(time, keys)
        require(b["time"] == time and sorted(t["hash"] for t in b["rows"]) == keys, "block binding")
        blocks.append(select(b, "height", "hash", "time", "count"))
        for t in b["rows"]:
            a = t["action"]
            case = included[t["hash"]]
            require(a["type"] == "liquidate" and t["error"] is None and a["defaultLiquidator"] == VAULT
                    and sha256(a["user"].encode()).hexdigest() == case["accountDigest"], "action")
            case.update(index=t["position"], mode=a["request"])
    return dict(candidates=len(peers), excluded=dict(excluded),
                blocks=blocks, positions=list(included.values()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--online", action="store_true", required=True)
    parser.parse_args()
    require(project(liquidations()) == load(), "projection differs or public history expired")
    print("PASS public BTC fill and isolated-liquidation projections")
