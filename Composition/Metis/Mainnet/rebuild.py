"""Rebuild the historical bridge runtimes using public verified source bundles."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from urllib.request import urlopen

from capture import IMPL, L1, L2, require
from check import ROOT, RUNTIME

SOLC = "solc-linux-amd64-v0.8.9+commit.e5eed63a"
COMPILER = "f851f11fad37496baabaf8d6cb5c057ca0d9754fddb7a351ab580d7fd728cb94"
CONTRACTS = [
    ("L1", 1, L1, "13857111", "contracts/chugsplash/L1ChugSplashProxy.sol:L1ChugSplashProxy",
     "27893d75ef8d34a4133957c3d66a889e11ab6187a6ea99c30b4d17e490b2dbb2"),
    ("impl", 1, IMPL, "2831563", "contracts/L1/messaging/L1StandardBridge.sol:L1StandardBridge",
     "d6a2b32699ae16b41d4e2626029e47b55060dc0574efc5fbf5b5f2dc0248b06b"),
    ("L2", 1088, L2, "7418428", "contracts/L2/messaging/L2StandardBridge.sol:L2StandardBridge",
     "2ed3a71ec501588c88cd43b0f33354276cbe3061e8dbe8331212b27651d810e6"),
]


def rebuild(cache):
    cache.mkdir(exist_ok=True, parents=True)

    def fetch(name, url):
        path = cache / name
        if not path.exists():
            with urlopen(url, timeout=60) as response:
                path.write_bytes(response.read())
        return path

    compiler = fetch("solc-0.8.9", f"https://binaries.soliditylang.org/linux-amd64/{SOLC}")
    require(sha256(compiler.read_bytes()).hexdigest() == COMPILER, "Wrong compiler")
    compiler.chmod(0o755)
    for label, chain, address, match, contract, pin in CONTRACTS:
        url = f"https://sourcify.dev/server/v2/contract/{chain}/{address}?fields=all"
        response = json.loads(fetch(label + "-sourcify.json", url).read_bytes())
        require(response["matchId"] == match and response["address"].lower() == address, "Source record")
        data = response["stdJsonInput"]
        if address == L2:
            explorer = f"https://andromeda-explorer.metis.io/api/v2/smart-contracts/{L2}"
            data["settings"] = json.loads(fetch("L2-blockscout.json", explorer).read_bytes())["compiler_settings"]
        data["settings"]["outputSelection"] = {"*": {"*": [
            "evm.deployedBytecode.object", "evm.methodIdentifiers", "storageLayout"]}}
        encoded = json.dumps(data, sort_keys=True, separators=(",", ":")).encode()
        require(sha256(encoded).hexdigest() == pin, f"Unreviewed compiler input for {label}")
        result = json.loads(subprocess.check_output([compiler, "--standard-json"], input=encoded))
        path, name = contract.split(":")
        compiled = result["contracts"][path][name]
        code = bytes.fromhex(compiled["evm"]["deployedBytecode"]["object"])
        require(sha256(code).hexdigest() == RUNTIME[address], f"Runtime mismatch for {label}")
        if address != L1:
            slots = [(item["slot"], item["label"]) for item in compiled["storageLayout"]["storage"]]
            opposite = "l1TokenBridge" if address == L2 else "l2TokenBridge"
            require(slots[:2] == [("0", "messenger"), ("1", opposite)], "Unexpected layout")
        print(f"PASS {name} chain {chain} at {address}, {len(code)} runtime bytes including CBOR")


if __name__ == "__main__":
    args = argparse.ArgumentParser()
    args.add_argument("--cache", type=Path, default=ROOT / ".work/metis-mainnet/sources")
    rebuild(args.parse_args().cache.resolve())
