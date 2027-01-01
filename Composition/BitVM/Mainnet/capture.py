"""Fetch a new read-only public projection. Never overwrite the reviewed fixture."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
RPC = "https://rpc.goat.network"
BTC = "https://blockstream.info/api/tx/"
START = 17908009
END = 18022496
CACHE = None
NATIVE = "0xbc10000000000000000000000000000000000003"
SLOTS = {
    "implementation": "0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc",
    "beacon": "0xa3f0ad74e5423aebfd80d3ef4346578335a9a72aeaee59ff6cb3582b35133d50",
}


def request(url, body=None):
    args = ["curl", "-q", "--fail", "--silent", "--show-error", "--max-time", "20",
            "--retry", "2", "--max-filesize", "5000000"]
    if body is not None:
        args += ["-H", "Content-Type: application/json", "--data", json.dumps(body, separators=(",", ":"))]
    key = sha256((url + json.dumps(body)).encode()).hexdigest()
    if CACHE and (CACHE / key).exists():
        return json.loads((CACHE / key).read_text())
    raw = subprocess.check_output([*args, url])
    data = json.loads(raw)
    if "error" in data:
        raise ValueError(data["error"])
    if CACHE:
        (CACHE / key).write_bytes(raw)
    return data


def rpc(method, *params):
    response = request(RPC, dict(jsonrpc="2.0", id=1, method=method, params=params))
    if response.get("id") != 1 or response.get("result") is None:
        raise ValueError(f"no {method} result")
    return response["result"]


def native_receipt(record):
    tx = rpc("eth_getTransactionByHash", record["hash"])
    receipt = rpc("eth_getTransactionReceipt", record["hash"])
    block = rpc("eth_getBlockByNumber", tx["blockNumber"], False)
    if (receipt["transactionHash"], receipt["blockHash"], block["hash"]) != (
            tx["hash"], tx["blockHash"], tx["blockHash"]):
        raise ValueError("native transaction block mismatch")
    fields = ("hash", "blockNumber", "blockHash", "from", "to", "input", "value")
    return dict(transaction={k: tx[k] for k in fields}, transactions=block["transactions"],
                gasUsed=receipt["gasUsed"], price=receipt["effectiveGasPrice"],
                status=receipt["status"], logs=receipt["logs"])


def capture():
    templates = (HERE / "templates.json").read_bytes()
    native = (HERE.parent / "NativeBridge/mainnet.json").read_bytes()
    d = json.loads(native)
    block = rpc("eth_getBlockByNumber", hex(END), False)
    out = dict(chain=int(rpc("eth_chainId"), 16), start=START, end=int(block["number"], 16),
               block=block["hash"], timestamp=int(block["timestamp"], 16),
               templates=sha256(templates).hexdigest(), native_pin=sha256(native).hexdigest())
    topics = sorted(t for contract in json.loads(templates)["contracts"].values()
                    for t in contract["topics"].values())
    scope = dict(fromBlock=hex(START), toBlock=hex(END))
    out["events"] = dict(topics=topics, logs=rpc("eth_getLogs", dict(scope, topics=[topics])))
    controls = [d[s]["event"]["topics"][0] for s in ("withdraw", "paid")]
    out["controls"] = rpc("eth_getLogs", dict(scope, topics=[controls, d["paid"]["event"]["topics"][1]]))
    code = bytes.fromhex(rpc("eth_getCode", NATIVE, hex(END))[2:])
    out["native_runtime"] = dict(address=NATIVE, size=len(code), sha256=sha256(code).hexdigest(),
                                 slots={k: rpc("eth_getStorageAt", NATIVE, v, hex(END))
                                        for k, v in SLOTS.items()})
    out["native"] = {step: native_receipt(d[step]) for step in ("withdraw", "paid")}
    tx = request(BTC + d["btc"]["txid"])
    vin, = tx["vin"]
    prev = request(BTC + vin["txid"])
    out["bitcoin"] = dict(txid=tx["txid"], status=tx["status"], fee=tx["fee"],
                           input=[vin["txid"], vin["vout"], vin["prevout"]["value"]],
                           prev=[prev["txid"], vin["vout"], prev["vout"][vin["vout"]]["value"]],
                           outputs=[{k: output[k] for k in ("value", "scriptpubkey", "scriptpubkey_address")}
                                    for output in tx["vout"]])
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--online", required=True, action="store_true")
    parser.add_argument("--cache", type=Path, help="optional public response cache for retries")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    CACHE = args.cache
    if CACHE:
        CACHE.mkdir(parents=True, exist_ok=True)
    result = capture()
    with args.output.open("x") as f:
        json.dump(result, f, indent=2)
        f.write("\n")
