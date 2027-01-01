"""Rebuild the public native withdrawal window without changing the pinned review."""
import argparse
import json
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE.parents[1])]
import capture
from check import BRIDGE, FOUNDATION, PAID, WITHDRAW, require, string, words

START, END = 14127939, 18027938
API = "https://explorer.goat.network/api"


def batch(queries):
    replies = capture.request(API + "/eth-rpc", [
        dict(jsonrpc="2.0", id=i, method=m, params=p) for i, (m, p) in enumerate(queries)])
    by_id = {r["id"]: r["result"] for r in replies}
    require(len(replies) == len(by_id) == len(queries), "missing or repeated RPC result")
    return [by_id[i] for i in range(len(queries))]


def receipt(event):
    h, tx = event["blockNumber"], event["transactionHash"]
    before = hex(int(h, 16) - 1)
    pay = event["topics"][0] == PAID
    owner = FOUNDATION if pay else "0x" + event["topics"][2][-40:]
    req = [("eth_getTransactionByHash", [tx]), ("eth_getTransactionReceipt", [tx]),
           ("eth_getBlockByNumber", [h, False])]
    req.extend(("eth_getBalance", [a, block]) for a in (BRIDGE, owner) for block in (before, h))
    req.append(("eth_call", [{"to": BRIDGE, "data": "0x5c6650ac"}, before]))
    x, r, block, m0, m1, w0, w1, params = batch(req)
    require(tx in block["transactions"], "transaction absent")
    return dict(event=event, tx=x, receipt=r, block=block, account=owner,
                balances=[[int(m0, 16), int(m1, 16)], [int(w0, 16), int(w1, 16)]],
                params=params)


def project(record, changes):
    e, tx, r, b = (record[k] for k in ("event", "tx", "receipt", "block"))
    pay = e["topics"][0] == PAID
    require(e["address"] == tx["to"] == BRIDGE and r["status"] == "0x1", "contract")
    require(tx["hash"] == r["transactionHash"] == e["transactionHash"] and
            tx["blockHash"] == r["blockHash"] == e["blockHash"] == b["hash"] and
            tx["blockNumber"] == r["blockNumber"] == e["blockNumber"] == b["number"],
            "transaction binding")
    logs = r["logs"]
    require(len(logs) == 1 + pay and all(not a["removed"] and a["blockHash"] == b["hash"]
            and a["transactionHash"] == tx["hash"] for a in logs), "receipt events")
    require(all(logs[-1][k] == e[k] for k in ("topics", "data", "address", "logIndex")),
            "log mismatch")
    item = dict(tx=tx["hash"], height=int(b["number"], 16), block=b["hash"],
                call=tx["input"], value=int(tx["value"], 16), data=e["data"],
                bridge=record["balances"][0])
    if not pay:
        require(e["topics"][0] == WITHDRAW and int(e["topics"][2], 16) ==
                int(tx["from"], 16) == int(record["account"], 16), "request sender")
        return dict(**item, payer=tx["from"], debit=record["balances"][1],
                    gas=int(r["gasUsed"], 16) * int(r["effectiveGasPrice"], 16),
                    params=words(record["params"]))
    require(logs[0]["address"] == FOUNDATION and logs[0]["topics"] ==
            ["0x0553260a2e46b0577270d8992db02d30856ca880144c72d6e9503760946aef13"],
            "treasury event")
    require(changes["next_page_params"] is None, "partial balance page")
    balances = {}
    for c in changes["items"]:
        a = c["address"]["hash"].lower()
        if c["type"] == "coin" and a in (BRIDGE, FOUNDATION):
            pair = [int(c[k]) for k in ("balance_before", "balance_after")]
            require(a not in balances and pair[1] - pair[0] == int(c["change"]), "state change")
            balances[a] = pair
    return dict(**item, taxEvent=logs[0]["data"], release=balances[BRIDGE],
                treasury=balances[FOUNDATION])


def bitcoin(b):
    require(b["status"]["confirmed"], "unconfirmed payment")
    return dict(txid=b["txid"], block=b["status"]["block_hash"], height=b["status"]["block_height"],
                inputs=[v["prevout"]["value"] for v in b["vin"]], fee=b["fee"],
                outputs=[[v["value"], v.get("scriptpubkey_address")] for v in b["vout"]])


def window(events, read, changes, btc):
    seen, chain, payments = set(), [], {}
    for e in events:
        require(e["address"] == BRIDGE and e["topics"][0] in (WITHDRAW, PAID)
                and not e["removed"] and START <= int(e["blockNumber"], 16) <= END, "window")
        n, pay = int(e["topics"][1], 16), e["topics"][0] == PAID
        require((n, pay) not in seen, "duplicate event")
        seen.add((n, pay))
        r = read(e)
        require(r["event"] == e, "scan and receipt")
        row = project(r, changes(e) if pay else None)
        chain.append(dict(id=n, paid=pay, **row))
        if pay:
            key = words(e["data"])[0].to_bytes(32, "little").hex()
            if key not in payments:
                payment = bitcoin(btc(key))
                require(payment["txid"] == key, "Bitcoin identity")
                payments[key] = payment
    return dict(chain=2345, interval=[START, END],
                events=sorted(chain, key=lambda r: (r["id"], r["paid"])),
                bitcoin=[payments[k] for k in sorted(payments)])


def scan():
    for start in range(START, END + 1, 100000):
        yield from capture.rpc("eth_getLogs", dict(address=BRIDGE, topics=[[WITHDRAW, PAID]],
                              fromBlock=hex(start), toBlock=hex(start + 99999)))


def refresh():
    require(int(capture.rpc("eth_chainId"), 16) == int(batch([("eth_chainId", [])])[0], 16)
            == 2345, "chain")

    def get(url):
        time.sleep(1)
        return capture.request(url)

    return window(scan(), receipt, lambda e: get(
        API + "/v2/transactions/" + e["transactionHash"] + "/state-changes"),
        lambda key: get(capture.BTC + key))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", action="store_true", required=True)
    parser.add_argument("--cache", type=Path)
    args = parser.parse_args()
    if args.cache:
        args.cache.mkdir(parents=True, exist_ok=True)
        capture.CACHE = args.cache
    require(refresh() == json.loads((HERE / "batch.json").read_text()), "changed observation")
    print("PASS public withdrawal projection")
