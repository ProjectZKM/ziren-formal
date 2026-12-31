"""Compose pinned Rust and Solidity declarations, then replay the ABI boundary."""
import argparse
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import tomllib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from Projects.BitVMNode.BitvmGc.source import ROOT, WORK, unpack_bitvm
from Projects.BitVML2Contracts.sources import FORGE, check, stage
from extract import project

VECTORS = HERE / "vectors.json"


def build(repo):
    target = WORK / "settle-rust"
    subprocess.run(["cargo", "build", "--locked"], check=True, cwd=HERE,
                   env=dict(os.environ, BITVM_NODE=str(repo), CARGO_TARGET_DIR=str(target)))
    return target / "debug/take2-boundary"


def native(repo, probe):
    # Extend the pinned integration test to retain its actual constructor outputs.
    tests = repo / "crates/bitvm-gc/tests"
    common = (tests / "transaction_graph_invariants.rs").read_text()
    origin = subprocess.check_output([probe, "--origin"], text=True)
    fixture = (HERE / "src/fixture.rs").read_text()
    (tests / "settlement.rs").write_text(common + """
mod boundary {
    use super::*;
    use serde::{Serialize, Deserialize};
    use anyhow::{Result, anyhow};
    use bitcoin::hashes::Hash;
    use bitvm_gc::transactions::base::BaseTransaction;
""" + origin + "\n" + fixture + "\n}\n")
    output = repo / "settlement.json"
    toolchain = tomllib.loads((repo / "rust-toolchain.toml").read_text())["toolchain"]
    env = dict(os.environ, CARGO_TARGET_DIR=str(WORK / "bitvm-native"),
               RUSTUP_TOOLCHAIN=toolchain["channel"], SETTLEMENT_VECTORS=str(output))
    env.setdefault("CARGO_PROFILE_TEST_DEBUG", "0")
    subprocess.run(["cargo", "test", "--locked", "-p", "bitvm-gc", "--test", "settlement",
                    "settlement_vectors"], cwd=repo, env=env, check=True)
    check(json.loads(output.read_text()) == json.loads(VECTORS.read_text()),
          "Take2 fixtures differ from the upstream graph constructors")


def replay(probe, path):
    version = subprocess.check_output(["forge", "--version"], text=True)
    check(FORGE in version, "Expected the pinned Forge build")
    shutil.copyfile(HERE / "Harness.sol", path / "test/Harness.sol")
    pairs = subprocess.check_output([probe, VECTORS], text=True).splitlines()
    check(len(pairs) == 8, "Expected two graph sizes on each of four networks")
    cases = ['// SPDX-License-Identifier: MIT', 'pragma solidity ^0.8.28;',
             'import {Harness} from "./Harness.sol";', 'contract SettlementTest {']
    for i, pair in enumerate(pairs):
        graph, call = pair.split()
        bytes.fromhex(graph)
        bytes.fromhex(call)
        cases.append(f'function test_vector_{i}() external {{ new Harness().run(hex"{graph}", hex"{call}"); }}')
    (path / "test/Settlement.t.sol").write_text("\n".join(cases + ['}']))
    result = subprocess.check_output(["forge", "test", "--offline", "--match-contract", "SettlementTest",
                                      "--code-size-limit", "100000", "--json"], cwd=path, text=True)
    suite, = json.loads(result).values()
    tests = suite["test_results"]
    check(len(tests) == len(pairs) and all(t["status"] == "Success" for t in tests.values()),
          "Settlement replay failed")
    print(f"Checked txid, four outpoints and Gateway settlement for {len(tests)} transactions")


def audit():
    subprocess.run(["lake", "build", "+Claims.Settlement"], cwd=ROOT, check=True)
    output = subprocess.check_output(["lean", ROOT / "tests/Settlement.lean"], cwd=ROOT, text=True)
    print(output, end="")
    expected = set()
    for ns, path in [("Composition.BitVM", HERE / "Proofs.lean"),
                     ("Formal", ROOT / "Claims/Settlement.lean")]:
        for name in re.findall(r"^theorem (\w+)\b", path.read_text(), re.M):
            expected.add(f"{ns}.{name}")
    entries = re.findall(r"^'([.\w]+)' (?:does not depend on any axioms|"
                         r"depends on axioms: \[([^\]]*)\])$", output, re.M)
    check(expected and expected == {n for n, _ in entries}, "Incomplete settlement audit")
    for name, axioms in entries:
        extra = {x.strip() for x in axioms.split(",") if x.strip()} - {
            "Classical.choice", "Quot.sound", "propext"}
        check(not extra, f"Unexpected axioms in {name} {extra}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", action="store_true", help="also regenerate upstream fixtures")
    parser.add_argument("--write", action="store_true", help="update the Lean projection")
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        repo = unpack_bitvm(Path(tmp))
        probe = build(repo)
        if args.native:
            native(repo, probe)
        path = stage(Path(tmp), full=True)
        replay(probe, path)
        bindings = subprocess.check_output([probe, "--roles"], text=True)
        lean = project(path / "out", bindings)
        target = HERE / "Extraction.lean"
        if args.write:
            target.write_text(lean)
        check(lean == target.read_text(), "Stale settlement extraction")
    audit()


if __name__ == "__main__":
    main()
