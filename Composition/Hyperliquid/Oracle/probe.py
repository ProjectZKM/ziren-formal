"""Read-only reproducibility check for BTC HyperCore precompiles on HyperEVM."""
from pathlib import Path
import json
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parent
RPC = "https://rpc.hyperliquid.xyz/evm"


def rpc(method, *params):
    data = json.dumps(dict(jsonrpc="2.0", id=1, method=method, params=params)).encode()
    with urlopen(Request(RPC, data, {"Content-Type": "application/json"}), timeout=20) as r:
        return json.load(r)["result"]


def header(n):
    response = rpc("eth_getBlockByNumber", hex(n), False)
    if int(response["number"], 16) != n:
        raise ValueError("Unexpected block number")
    return int(response["timestamp"], 16), response["hash"]


def locate(t):
    # Public block timestamps have second resolution. Find the last block
    # strictly before the second of settlement. This is only a diagnostic.
    n = 55431000 + t - 1798779578
    lo, hi = 1, 55435000
    while lo < hi:
        stamp, _ = header(n)
        if stamp < t:
            lo = n + 1
        else:
            hi = n
        n = max(lo, min(n + t - stamp - 1, hi - 1))
    return lo - 1


def precompile(address, n):
    data = "0x" if address == 0x809 else "0x" + "0"*64
    word = rpc("eth_call", {"to": f"0x{address:040x}", "data": data}, hex(n))
    if len(word) != 66:
        raise ValueError("Missing result word")
    return int(word, 16)


def sample(n):
    before = precompile(0x809, n)
    oracle = precompile(0x807, n)
    after = precompile(0x809, n)
    return dict(before=before, oracleE1=oracle, after=after)


def capture(row):
    t = row["time"] // 1000
    n = locate(t)
    stamp, block = header(n)
    next_stamp, _ = header(n + 1)
    a, b = sample(n), sample(n)
    if header(n) != (stamp, block):
        raise ValueError("Block identity changed")
    return dict(core=row["block"], time=row["time"], height=n, hash=block,
                stamp=stamp, nextStamp=next_stamp, reads=[a, b])


if __name__ == "__main__":
    if int(rpc("eth_chainId"), 16) != 999:
        raise SystemExit("Expected HyperEVM mainnet")
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(2) as pool:
        records = list(pool.map(capture, json.loads((ROOT.parent/"mainnet.json").read_bytes())["hours"]))
    print(json.dumps(records, indent=2))
