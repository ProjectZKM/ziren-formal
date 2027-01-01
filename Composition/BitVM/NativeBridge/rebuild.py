"""Recompile the explorer's public standard JSON and bind only constructor immutables."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from urllib.request import urlopen

from check import BRIDGE, CODE, require

SOURCE = "48e48ac39be292cce5f1eb9d7044d0433c96a4477cba97635e7727602007aec1"
COMPILER = "b9977d500c17cba6f0032ca939ef98c4decf6363f19f386d05fb02f708115264"


def fetch():
    with urlopen("https://explorer.goat.network/api/v2/smart-contracts/"+BRIDGE, timeout=30) as r:
        c = json.load(r)
    sources = {s["file_path"]: {"content": s["source_code"]} for s in [c, *c["additional_sources"]]}
    value = dict(language="Solidity", sources=sources, settings=c["compiler_settings"])
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solc", type=Path)
    parser.add_argument("--input", type=Path, help="Use a local standard JSON capture instead of the explorer")
    args = parser.parse_args()
    compiler = args.solc.resolve()
    require(sha256(compiler.read_bytes()).hexdigest() == COMPILER, "unexpected Linux solc")
    src = args.input.read_bytes() if args.input else fetch()
    require(sha256(src).hexdigest() == SOURCE, "unexpected source or build settings")
    raw = subprocess.check_output([compiler, "--standard-json"], input=src, timeout=60)
    compiled = json.loads(raw)
    evm = compiled["contracts"]["contracts/bridge/Bridge.sol"]["Bridge"]["evm"]
    body = evm["deployedBytecode"]
    code = bytearray.fromhex(body["object"])
    ast = compiled["sources"]["contracts/library/utils/RateLimiter.sol"]["ast"]
    fields = {str(v["id"]): v["name"] for n in ast["nodes"] if n.get("name") == "RateLimiter"
              for v in n["nodes"] if v.get("mutability") == "immutable"}
    # Pinned Bridge.sol calls RateLimiter(32, false). No runtime bytes are inputs.
    params = {"REQUEST_PER_BLOCK": 32, "CHECK_SENDER": 0}
    refs = body["immutableReferences"]
    require(set(fields.values()) == params.keys() and fields.keys() == refs.keys(), "immutable inventory")
    for key, offsets in refs.items():
        for slot in offsets:
            start = slot["start"]
            require(slot["length"] == 32 and code[start:start+32] == bytes(32), "invalid placeholder")
            code[start:start+32] = params[fields[key]].to_bytes(32, "big")
    require(sha256(code).hexdigest() == CODE, "different runtime")
    print(f"PASS all {len(code)} bytes of GOAT native Bridge, sha256 {CODE}")


if __name__ == "__main__":
    main()
