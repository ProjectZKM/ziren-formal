"""Opt-in, public mainnet comparison. Never replace the offline evidence."""
import json
import time
from urllib.request import Request, urlopen
from check import HERE, require, units

INFO = "https://api.hyperliquid.xyz/info"
EXPLORER = "https://rpc.hyperliquid.xyz/explorer"


def read(url, kind, **params):
    request = Request(url, json.dumps(dict(type=kind, **params)).encode(), {"Content-Type": "application/json"})
    with urlopen(request, timeout=30) as r:
        return json.load(r)


def main():
    d = json.loads((HERE/"mainnet.json").read_bytes())
    users = set()
    for key, order in d["orders"].items():
        t = read(EXPLORER, "txDetails", hash=key)["tx"]
        users.add(t["user"])
        o, = t["action"]["orders"]
        require(t["hash"] == key and t["error"] is None and o["a"] == 0 and
                order == dict(time=t["time"], block=t["block"], size=o["s"], buy=o["b"]), "order")
    user, = users
    window = dict(user=user, startTime=d["start"], endTime=d["snapshots"][-1]["time"])
    fs = [x for x in read(INFO, "userFillsByTime", **window) if x["coin"] == "BTC"]
    require([{k: x[k] for k in d["fills"][0]} for x in fs] == d["fills"], "fill or account history unavailable")
    funding = [x for x in read(INFO, "userFunding", **window) if x["delta"]["coin"] == "BTC"]
    for h, y in zip(d["hours"], funding, strict=True):
        require(h["time"] == y["time"] and all(y["delta"][k] == v for k, v in h["observed"].items()),
                "ledger")
        b = read(EXPLORER, "blockDetails", height=h["block"])["blockDetails"]
        require(b["hash"] == h["blockHash"] and b["blockTime"] == h["time"], "hour block")
        for q in h["updates"]:
            time.sleep(0.3)
            t = read(EXPLORER, "txDetails", hash=q["hash"])["tx"]
            require(t["block"] == q["block"] and t["time"] == q["time"] and t["hash"] == q["hash"]
                    and t["action"]["type"] == "validatorL1UpdateReferenceOracle"
                    and units(dict(t["action"]["oraclePxs"])["BTC"]) == units(q["price"]), "validator quote")
    print("Orders, fills, funding entries, hour blocks and validator reports agree.")
    print("Historical concurrent snapshots cannot be refreshed through the live state endpoint.")


if __name__ == "__main__":
    main()
