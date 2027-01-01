"""Reproduce compact legacy bridge observations from public archive RPC calls."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
from urllib.request import Request, urlopen

HERE = Path(__file__).resolve().parent
RPC = {1: "https://eth-pokt.nodies.app", 1088: "https://metis-pokt.nodies.app"}
L1 = "0x3980c9ed79d2c191a89e02fa3529c60ed6e9c04b"
L2 = "0x4200000000000000000000000000000000000010"
DISPATCHER = "0x4200000000000000000000000000000000002000"
IMPL = "0xa0cfe8af2ab5c9232714647702dbacf862ea4798"
LINK = "0x514910771af9ca656af840dff83e8264ecf986ca"
L2_LINK = "0xf5f66d5daa89c090a7afa10e6c1553b2887a9a33"
L2_USDT = "0xbb06dca3ae6887fabf931640f67cab3e3a16f4dc"
TXS = [
    ("lock", 1, 26754660, "0x9fa014254694c87f34777183bfaec558410a3b5665a535f4fda77533c33b44bd"),
    ("mint", 1088, 23719758, "0xf916ccdfb4ebe8b51857f30da0db0a44d953f4b649cc36e042c76054d1c27300"),
    ("burn", 1088, 23716896, "0x750e9f887357f80e124a2f92768f0f7f609a87dce5c0cedcaaa40596e6e3fabd"),
]
SLOTS = {
    "impl": "0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc",
    "admin": "0xb53127684a568b3173ae13b9f8a6016e243e63b6e8ee1178d6a717850b5d6103",
    "beacon": "0xa3f0ad74e5423aebfd80d3ef4346578335a9a72aeaee59ff6cb3582b35133d50",
    "legacyImplementation": "0x7050c9e0f4ca769c69bd3a8ef740bc37934f8e2c036e5a723fd8ee048ed3f8c3",
    "slot0": "0x0", "slot1": "0x1",
}
UPGRADES = [
    "0xbc7cd75a20ee27fd9adebab32041f755214dbc6bffa90cc0225b39da2e5c2d3b",
    "0x5d611f318680d00598bb735d61bacf0c514c6b50e1e5ad30040a4df2b12791c7",
    "0xcfbf4028add9318bbf716f08c348595afb063b0e9feed1f86d33681a4b3ed4d3",
]


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(code):
    return sha256(bytes.fromhex(code.removeprefix("0x"))).hexdigest()


def fields(obj, names):
    return {key: obj[key] for key in names.split()}


def compact(case, raw, dep, transfers=None):
    name, chain, height, identity = case
    t, r = raw["tx"], raw["receipt"]
    require(t["hash"] == identity == r["transactionHash"] and int(r["status"], 16) == 1, "Transaction")
    require(int(t["blockNumber"], 16) == height and t["blockHash"] == dep["historicalBlockHash"], "Block")
    anchor = "blockHash blockNumber transactionIndex"
    require(fields(t, anchor + " from to") == fields(r, anchor + " from to"), "Receipt")
    payload = "address topics data logIndex"
    for log in r["logs"]:
        require(not log["removed"] and log["transactionHash"] == identity and
                fields(log, anchor) == fields(t, anchor), "Log identity")
    require(int(dep["chain"], 16) == chain and dep["previousCode"] == dep["code"] and
            dep["previousImpl"] == dep["impl"], "Historical deployment")
    require(dep["slot0"] == dep["messenger"] and dep["slot1"] == dep["opposite"], "Bridge getters")
    require(dep["code"] == raw["code" if chain == 1 else "legacy"], "Runtime")
    deployment = dict(address=L1 if chain == 1 else L2, runtime=digest(dep["code"]),
                      previousRuntime=digest(dep["previousCode"]), previousImpl=dep["previousImpl"],
                      slots={k: dep[k] for k in SLOTS}, emitters=dep["emitters"],
                      **fields(dep, "messenger opposite upgrades since"))
    out = dict(chain=chain, previousBlockHash=dep["priorBlockHash"], deployment=deployment,
               tx=fields(t, anchor + " hash from to input value"), status=r["status"],
               logs=[fields(x, payload) for x in r["logs"]])
    if chain == 1:
        require(dep["getOwner"] == dep["admin"] and dep["getImplementation"] == dep["impl"], "Proxy getters")
        deployment.update(implementationRuntime=digest(dep["implCode"]), **fields(dep, "getOwner getImplementation"))
        require(len(transfers) == 2 and fields(transfers[1], payload + " transactionHash") ==
                fields(r["logs"][0], payload + " transactionHash"), "Unexpected LINK transfers")
        for log in transfers:
            require(not log["removed"] and log["blockHash"] == t["blockHash"] and
                    log["blockNumber"] == t["blockNumber"], "LINK block")
        out.update(account=t["from"], token=LINK, deposits=dep["deposits"],
                   incoming=fields(transfers[0], payload + " transactionIndex transactionHash"),
                   **fields(raw, "from-1 from0 to-1 to0"))
    else:
        require(raw["dispatcher"] == dep["dispatcher"], "Dispatcher")
        deployment.update(dispatcher=DISPATCHER, dispatcherCode=dep["dispatcher"])
        out["tx"].update(fields(t, "l1BlockNumber l1Timestamp l1TxOrigin queueIndex queueOrigin"))
        out.update(token=raw["asset"], account="0x" + raw["acct"], **fields(raw, "balance-1 balance0 supply-1 supply0"))
    return out


def collect(case):
    name, chain, height, identity = case
    bridge = L1 if chain == 1 else L2
    tag, prev = hex(height), hex(height - 1)

    def rpc(method, *params):
        query = dict(jsonrpc="2.0", method=method, params=params, id=1)
        req = Request(RPC[chain], json.dumps(query).encode(), {"Content-Type": "application/json"})
        with urlopen(req, timeout=30) as response:
            return json.load(response)["result"]

    def call(to, data, block=tag):
        return rpc("eth_call", dict(to=to, data=data), block)

    t = rpc("eth_getTransactionByHash", identity)
    r = rpc("eth_getTransactionReceipt", identity)
    raw = dict(tx=t, receipt=r)
    d = dict(chain=rpc("eth_chainId"), historicalBlockHash=rpc("eth_getBlockByNumber", tag, False)["hash"],
             priorBlockHash=rpc("eth_getBlockByNumber", prev, False)["hash"],
             previousImpl=rpc("eth_getStorageAt", bridge, SLOTS["impl"], prev),
             previousCode=rpc("eth_getCode", bridge, prev), code=rpc("eth_getCode", bridge, tag),
             messenger=call(bridge, "0x3cb747bf"), opposite=call(bridge, "0x91c49bf8" if chain == 1 else "0x36c717c1"),
             since=height - 49, upgrades=rpc("eth_getLogs", dict(address=bridge, fromBlock=hex(height - 49),
                                                              toBlock=tag, topics=[UPGRADES])))
    d.update({k: rpc("eth_getStorageAt", bridge, v, tag) for k, v in SLOTS.items()})
    d["emitters"] = {a: digest(rpc("eth_getCode", a, tag)) for a in {x["address"] for x in r["logs"]}}
    transfers = None
    if chain == 1:
        d.update(getOwner=call(L1, "0x893d20e8"), getImplementation=call(L1, "0xaaf10f42"),
                 implCode=rpc("eth_getCode", IMPL, tag))
        raw["code"] = d["code"]
        transfer = r["logs"][0]["topics"]
        logs = rpc("eth_getLogs", dict(address=LINK, fromBlock=tag, toBlock=tag, topics=[transfer[0]]))
        transfers = [log for log in logs if set(log["topics"][1:]) & set(transfer[1:])]
        data = "0xf4a13814" + LINK[2:].zfill(64) + hex(1088)[2:].zfill(64) + L2_LINK[2:].zfill(64)
        d["deposits"] = [int(call(L1, data, h), 16) for h in (prev, tag)]
        for label, h in [("-1", prev), ("0", tag)]:
            for field in ["from", "to"]:
                raw[field + label] = call(LINK, "0x70a08231" + t[field][2:].zfill(64), h)
    else:
        token = L2_LINK if name == "mint" else L2_USDT
        owner = r["logs"][0]["topics"][2 if name == "mint" else 1][-40:]
        d["dispatcher"] = rpc("eth_getCode", DISPATCHER, tag)
        raw.update(dispatcher=d["dispatcher"], legacy=d["code"], asset=token, acct=owner)
        for label, h in [("-1", prev), ("0", tag)]:
            raw["balance" + label] = call(token, "0x70a08231" + owner.zfill(64), h)
            raw["supply" + label] = call(token, "0x18160ddd", h)
    return compact(case, raw, d, transfers)


if __name__ == "__main__":
    with ThreadPoolExecutor(3) as pool:
        for case, fresh in zip(TXS, pool.map(collect, TXS), strict=True):
            saved = json.loads((HERE / "evidence" / (case[0] + ".json")).read_text())
            require(fresh == saved, f"RPC drift for {case[0]}")
            print(f"PASS public RPC comparison {case[0]}")
