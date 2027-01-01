"""Continue the bounded USDT payment and refund search after the previous joins."""
import argparse
from hashlib import sha256
import json

import observe as o
import verify as v

ENDS = {1: 26758107, 1088: 23722394}
RELAY = "0x4641df4a962071e12719d8c8c8e5ac7fc4d97b927346a3d7a335b1f7517e133c"
PIN = "836ead39f67cbe7c0611d55105960ca1a3e8b6500124fc489bab686cf10ccede"


def relay(read, event):
    identity = event["transactionHash"]
    tx = read(1, "eth_getTransactionByHash", identity)
    receipt = read(1, "eth_getTransactionReceipt", identity)
    block = read(1, "eth_getBlockByNumber", tx["blockNumber"], False)
    o.require(tx["hash"] == identity == receipt["transactionHash"] and
              tx["blockHash"] == event["blockHash"] == receipt["blockHash"] == block["hash"],
              "relay block or transaction")
    return dict(tx=o.fields(tx, "hash to from input blockNumber blockHash transactionIndex"),
                status=receipt["status"], logs=[o.fields(z, o.EVENT) for z in receipt["logs"]],
                timestamp=block["timestamp"])


def capture(read=o.rpc):
    windows = []
    for chain, _, end, token in o.WINDOWS:
        o.require(int(read(chain, "eth_chainId"), 16) == chain, "chain id")
        windows.append(o.window(read, chain, end + 1, ENDS[chain], token))
    control = o.PAID_PAIR[1][1]
    pages = [[lo, hi, o.logs(read, 1, lo, hi, o.MESSENGER)] for lo, hi, _ in windows[0]["pages"]]
    return dict(providers={str(k): r for k, r in o.RPC.items()}, searches=windows,
                messenger=dict(address=o.MESSENGER, control=o.logs(read, 1, control, control, o.MESSENGER),
                               pages=pages),
                relays=[relay(read, e) for _, _, logs in pages for e in logs])


def identity(row, event):
    tx = row["tx"]
    v.anchor(event, tx)
    o.require(tx["to"] == event["address"] == o.MESSENGER and row["status"] == "0x1"
              and event["data"] == "0x" and event["topics"][0] == RELAY
              and len(event["topics"]) == 2 and row["logs"][-1:] == [event], "receipt binding")
    o.require([e["address"] for e in row["logs"]] == [o.L1, o.MESSENGER], "relay path")
    for e in row["logs"]:
        v.anchor(e, tx)
    raw = bytes.fromhex(tx["input"].removeprefix("0x"))
    o.require(raw[:4].hex() == "eac93b56" and len(raw) >= 4 + 448, "relay layout")
    words = [int.from_bytes(raw[i:i + 32], "big") for i in range(4, 4 + 7 * 32, 32)]
    chain, target, sender, offset, nonce, proof, size = words
    o.require((chain, target, sender, offset, proof, size) ==
              (1088, int(o.L1, 16), int(o.L2, 16), 192, 448, 196), "relay fields")
    o.require(raw[228:232].hex() == "0546aaa9" and not any(raw[424:452]), "message selector or padding")
    return nonce


def verify(previous, current):
    o.require(previous["providers"] == current["providers"], "RPC source")
    for prior, window, (chain, _, end, token) in zip(previous["searches"], current["searches"],
                                                     o.WINDOWS, strict=True):
        o.require(all(prior[key] == window[key] for key in ("chain", "topics", "control", "address")),
                  "query identity")
        start, last = window["start"], window["end"]
        v.endpoint(start, chain, end + 1, token)
        v.endpoint(last, chain, ENDS[chain], token)
        o.require(start["parentHash"] == prior["end"]["hash"] and
                  prior["end"]["balance"] == start["balance"] == last["balance"] == 0, "window join")
        o.require(window["pages"] == [[h, min(h + 49, ENDS[chain]), []]
                                      for h in range(end + 1, ENDS[chain] + 1, 50)],
                  "missing page or new inbound transfer")
    m = current["messenger"]
    o.require(all(m[k] == previous["messenger"][k] for k in ("address", "control")), "control")
    o.require([p[:2] for p in m["pages"]] == [p[:2] for p in current["searches"][0]["pages"]],
              "messenger gap")
    events = []
    for lo, hi, logs in m["pages"]:
        for e in logs:
            o.require(lo <= int(e["blockNumber"], 16) <= hi, "off-page relay")
            events.append(e)
    nonces = [identity(r, e) for r, e in zip(current["relays"], events, strict=True)]
    o.require(nonces == [108489, 108490], "new relay requires attribution")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", action="store_true", help="repeat read-only public RPC queries")
    args = parser.parse_args()
    raw = (o.HERE / "history.json").read_bytes()
    o.require(sha256(raw).hexdigest() == v.PIN, "prior observations")
    prior = json.loads(raw)
    v.validate(prior, list(map(v.legacy.load, o.TXS)))
    raw = (o.HERE / "extension.json").read_bytes()
    o.require(sha256(raw).hexdigest() == PIN, "window digest")
    data = json.loads(raw)
    verify(prior, data)
    tx = data["relays"][0]["tx"]["input"]
    controls = [
        (("searches", 0, "start", "parentHash"), "0x00"),
        (("searches", 0, "pages"), data["searches"][0]["pages"][:-1]),
        (("searches", 1, "end", "balance"), 3098420557),
        (("searches", 1, "pages", 0, 2), [data["searches"][1]["control"][0]]),
        (("messenger", "pages"), data["messenger"]["pages"][1:]),
        (("relays", 0, "tx", "input"), tx[:266] + f"{108498:064x}" + tx[330:]),
        (("relays", 0, "status"), "0x0"),
        (("relays", 0, "tx", "hash"), data["relays"][1]["tx"]["hash"]),
        (("relays", 1, "logs"), []),
        (("relays",), data["relays"][:1]),
    ]
    v.reject_mutations(data, controls, lambda changed: verify(prior, changed))
    if args.compare:
        o.require(capture() == data, "archive observations changed")
    print("PASS 21 + 21 transfer pages, 21 messenger pages, relays 108489 and 108490, 10 controls")
    print("108498 payment and refund Unknown through Ethereum 26758107 and Metis 23722394")


if __name__ == "__main__":
    main()
