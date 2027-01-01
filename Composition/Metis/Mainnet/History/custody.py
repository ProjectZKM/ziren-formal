"""Explain a historical difference between total USDT custody and one deposits key."""
import argparse
from hashlib import sha256
import json

import observe as o
import verify as v

PIN = "bf8fa334cdd7d289dae1622523a5d26fdb9c46e5c4572eb3d9c189eb1c5ce457"
DEPOSIT = "0x718594027abd4eaed59f95162563e0cc6d0e8d5b86b1c7be8b1b0ac3343d0396"
KEY = (1088, o.L2_USDT)
OTHER = "0x7c6b91d9be155a6db01f749217d76ff02a7227f2"
CASES = [
    (13652939, 40_000_000, (1088, OTHER)),
    (15615129, 20_000_000, (1, o.L2_USDT)),
    (18983723, 5_000_000_000, (59901, o.L2_USDT)),
    (24255779, 666, None),
    (24273452, 2040, None),
]
PAYMENT = (26746334, 26746335)


def capture(read=o.rpc):
    o.require(int(read(1, "eth_chainId"), 16) == 1, "Ethereum")
    target = "0x" + o.word(o.L1)
    rows = []
    for height, _, key in CASES:
        def at(h):
            header = read(1, "eth_getBlockByNumber", hex(h), False)
            o.require(int(header["number"], 16) == h, "block number")
            row = dict(number=h, hash=header["hash"], parentHash=header["parentHash"])
            if h <= height:
                row["balance"] = o.uint(read, 1, hex(h), o.USDT, "0x70a08231" + o.word(o.L1))
                row["deposits"] = deposits(read, h, KEY)
            if key:
                row["alternate"] = deposits(read, h, key)
            return row

        def events(address, topics=None):
            return o.logs(read, 1, height, height, address, topics)

        incoming = events(o.USDT, [o.TRANSFER, None, target])
        outgoing = events(o.USDT, [o.TRANSFER, target])
        [event] = incoming
        tx = read(1, "eth_getTransactionByHash", event["transactionHash"])
        receipt = read(1, "eth_getTransactionReceipt", tx["hash"])
        o.require(receipt["transactionHash"] == tx["hash"] and receipt["blockHash"] == tx["blockHash"],
                  "transaction receipt")
        rows.append(dict(tx=o.fields(tx, "hash to from input blockNumber blockHash transactionIndex"),
                         status=receipt["status"], incoming=incoming, outgoing=outgoing, bridge=events(o.L1),
                         logs=[o.fields(e, o.EVENT) for e in receipt["logs"] if e["address"] in (o.L1, o.USDT)],
                         states=[at(h) for h in (height - 1, height, *(PAYMENT if key else ()))]))
    return rows


def deposits(read, height, key):
    domain, remote = key
    return o.uint(read, 1, hex(height), o.L1,
                  "0xf4a13814" + o.word(o.USDT) + o.word(hex(domain)) + o.word(remote))


def decode(row, quantity, key):
    tx = row["tx"]
    raw = tx["input"]
    payer = "0x" + o.word(tx["from"])
    [move] = row["incoming"]
    o.require(move["address"] == o.USDT and move["topics"] == [o.TRANSFER, payer, "0x" + o.word(o.L1)]
              and move["data"] == "0x" + o.word(hex(quantity)), "USDT transfer")
    o.require(row["outgoing"] == [] and row["logs"] == [move, *row["bridge"]], "block and receipt logs")
    for log in row["logs"]:
        v.anchor(log, tx)
    if not key:
        o.require(not row["bridge"] and tx["to"] == o.USDT and
                  raw == "0xa9059cbb" + o.word(o.L1) + o.word(hex(quantity)), "direct transfer")
        return
    domain, remote = key
    o.require(tx["to"] == o.L1 and all(x["address"] == o.L1 for x in row["bridge"]),
              "bridge address")
    selector, slot = ("0xa396a59c", 3) if remote == OTHER else ("0xef808be2", 4)
    args = [int(raw[i:i+64], 16) for i in range(10, len(raw), 64)]
    o.require(raw[:10] == selector and args[:3] == [domain, int(o.USDT, 16), int(remote, 16)]
              and args[slot] == quantity, "deposit arguments")
    _, event = row["bridge"]
    recipient = tx["from"] if slot == 3 else hex(args[3])
    o.require(event["topics"] == [DEPOSIT, "0x" + o.word(o.USDT), "0x" + o.word(remote), payer]
              and event["data"][2:130] == o.word(recipient) + o.word(hex(quantity)), "deposit event")


def verify(rows, paid):
    gap = 0
    seen = set()
    for row, (height, qty, key) in zip(rows, CASES, strict=True):
        a, b, *later = row["states"]
        tx = row["tx"]
        o.require(tx["hash"] not in seen and tx["blockHash"] == b["hash"] and
                  int(tx["blockNumber"], 16) == b["number"] == height and a["number"] == height - 1
                  and a["hash"] == b["parentHash"] and row["status"] == "0x1", "identity or block join")
        seen.add(tx["hash"])
        decode(row, qty, key)
        o.require(a["balance"] == a["deposits"] + gap and a["deposits"] == b["deposits"]
                  and a["balance"] + qty == b["balance"], "custody delta")
        if key:
            o.require(key != KEY and a["alternate"] == 0 and b["alternate"] == qty, "other key")
            for state, observed, h in zip(later, (paid["before"], paid["after"]), PAYMENT, strict=True):
                o.require(state["number"] == h and state["hash"] == observed["hash"]
                          and state["parentHash"] == observed["parentHash"] and
                          state["alternate"] == qty, "historical liability")
        else:
            o.require(not later, "unexpected deposit")
        gap += qty
    for tag in ("before", "after"):
        o.require(paid[tag]["escrow"] == paid[tag]["deposits"] + gap, "payment gap")
    return gap


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", action="store_true")
    args = parser.parse_args()
    raw = (o.HERE / "payment.json").read_bytes()
    o.require(sha256(raw).hexdigest() == v.PAYMENT_PIN, "payment evidence")
    pair = json.loads(raw)
    v.validate_pair(pair)
    raw = (o.HERE / "custody.json").read_bytes()
    o.require(sha256(raw).hexdigest() == PIN, "custody evidence")
    rows = json.loads(raw)
    total = verify(rows, pair[1])
    changes = [
        ((0, "states", 0, "balance"), 1), ((0, "states", 1, "alternate"), 0),
        ((1, "states", 2, "hash"), "0x00"), ((1, "states", 1, "deposits"), 1),
        ((2, "states", 3, "alternate"), 0), ((2, "tx", "input"), rows[1]["tx"]["input"]),
        ((3, "outgoing"), rows[3]["incoming"]), ((4, "tx", "to"), o.L1),
        ((3, "logs"), []), ((4, "status"), "0x0"),
    ]
    v.reject_mutations(rows, changes, lambda data: verify(data, pair[1]))
    if args.compare:
        o.require(rows == capture(), "archive comparison")
    print(f"PASS {total} raw USDT units, 3 alternate deposit keys, 2 direct transfers, 10 controls")


if __name__ == "__main__":
    main()
