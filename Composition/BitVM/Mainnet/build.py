"""Rebuild the BitVM deployment candidates in a clean Foundry project."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from Projects.BitVML2Contracts import sources

CONTRACTS = {
    "GatewayUpgradeable": "Gateway",
    "StakeManagement": "StakeManagement",
    "UpgradeableProxy": "UpgradeableProxy",
    "MerkleProof": "libraries/MerkleProof",
}


def abi_type(item):
    ty = item["type"]
    if ty.startswith("tuple"):
        return "(" + ",".join(map(abi_type, item["components"])) + ")" + ty[5:]
    return ty


def runtime(bytecode):
    # Replace only compiler-declared links and immutables. These digests
    # identify templates. An address-specific runtime requires the actual values.
    text = bytecode["object"].removeprefix("0x")
    slots = {}
    for file, libs in bytecode["linkReferences"].items():
        for name, refs in libs.items():
            slots[f"{file}:{name}"] = refs
    for index, refs in enumerate(bytecode.get("immutableReferences", {}).values()):
        slots[f"immutable-{index}"] = refs
    for refs in slots.values():
        for ref in refs:
            i, n = ref["start"]*2, ref["length"]*2
            if not (0 <= i < i+n <= len(text)):
                raise ValueError("out-of-bounds link")
            text = text[:i] + "0"*n + text[i+n:]
    code = bytes.fromhex(text)
    return dict(size=len(code), template_sha256=sha256(code).hexdigest(), substitutions=slots)


def record(project):
    contracts = {}
    for name, unit in CONTRACTS.items():
        artifact = project / "out" / (Path(unit).name + ".sol") / (name + ".json")
        data = json.loads(artifact.read_text())
        settings = data["metadata"]["settings"]
        if not (settings["optimizer"] == {"enabled": True, "runs": 100} and
                settings["evmVersion"] == "prague" and settings["viaIR"]):
            raise ValueError(f"unexpected {name} compilation profile")
        item = runtime(data["deployedBytecode"])
        item["source"] = f"src/{unit}.sol"
        item["source_sha256"] = sha256((project / item["source"]).read_bytes()).hexdigest()
        item["topics"] = {}
        if name in ("GatewayUpgradeable", "StakeManagement"):
            for entry in data["abi"]:
                if entry["type"] == "event" and entry["name"] != "Initialized":
                    sig = entry["name"] + "(" + ",".join(map(abi_type, entry["inputs"])) + ")"
                    item["topics"][sig] = subprocess.check_output(
                        ["cast", "keccak", sig], text=True).strip()
        contracts[name] = item
    return dict(repository=sources.CONTRACT, pin=sources.PIN, forge=sources.FORGE,
                compiler=sources.SOLC, settings=dict(via_ir=True, runs=100, evm="prague"),
                contracts=contracts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--downloads", type=Path, help="pinned archive cache")
    args = parser.parse_args()
    if args.downloads:
        sources.CACHE = args.downloads.resolve()
    for tool in ("forge", "cast"):
        if sources.FORGE not in subprocess.check_output([tool, "--version"], text=True):
            raise SystemExit(f"unexpected {tool} version")
    with TemporaryDirectory() as tmp:
        project = sources.stage(Path(tmp), full=True)
        subprocess.run(["forge", "build", "--offline", "--quiet", "-j", "2"],
                       cwd=project, check=True, env={**os.environ, "HOME": tmp})
        actual = record(project)
    if actual != json.loads((HERE / "templates.json").read_text()):
        raise SystemExit("BitVM deployment templates or event signatures differ")
    print("PASS pinned templates and event signatures. Addresses and links remain unbound.")


if __name__ == "__main__":
    main()
