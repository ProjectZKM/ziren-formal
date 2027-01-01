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
from Composition.BitVM.Execution.differential import differential
from Composition.BitVM.History.capture import regression
from entries import project_dispute, project_machine
from extract import project, project_happy

VECTORS = HERE / "vectors.json"
TAKE1_VECTORS = HERE / "Happy/vectors.json"
DISPUTE_VECTORS = HERE / "Disprove/vectors.json"


def build(repo):
    target = WORK / "settle-rust"
    subprocess.run(["cargo", "build", "--locked"], check=True, cwd=HERE,
                   env=dict(os.environ, BITVM_NODE=str(repo), CARGO_TARGET_DIR=str(target)))
    return target / "debug/take2-boundary"


def native(repo, probe, write):
    # Extend the pinned integration test to retain its actual constructor outputs.
    tests = repo / "crates/bitvm-gc/tests"
    common = (tests / "transaction_graph_invariants.rs").read_text()
    origin = subprocess.check_output([probe, "--origin"], text=True)
    fixture = "\n".join((HERE / name).read_text() for name in ("src/fixture.rs", "Disprove/fixture.rs"))
    (tests / "settlement.rs").write_text(common + """
mod boundary {
    use super::*;
    use serde::{Serialize, Deserialize};
    use anyhow::{Result, anyhow};
    use bitcoin::hashes::Hash;
    use bitvm_gc::transactions::base::BaseTransaction;
""" + origin + "\n" + fixture + "\n}\n")
    output = repo / "settlement.json"
    happy = repo / "settlement-take1.json"
    disputes = repo / "settlement-disputes.json"
    toolchain = tomllib.loads((repo / "rust-toolchain.toml").read_text())["toolchain"]
    env = dict(os.environ, CARGO_TARGET_DIR=str(WORK / "bitvm-native"),
               RUSTUP_TOOLCHAIN=toolchain["channel"], SETTLEMENT_VECTORS=str(output),
               SETTLEMENT_TAKE1_VECTORS=str(happy), SETTLEMENT_DISPUTE_VECTORS=str(disputes))
    env.setdefault("CARGO_PROFILE_TEST_DEBUG", "0")
    subprocess.run(["cargo", "test", "--locked", "-p", "bitvm-gc", "--test", "settlement",
                    "boundary::settlement_"], cwd=repo, env=env, check=True)
    check(json.loads(output.read_text()) == json.loads(VECTORS.read_text()),
          "Take2 fixtures differ from the upstream graph constructors")
    check(json.loads(happy.read_text()) == json.loads(TAKE1_VECTORS.read_text()),
          "Take1 fixtures differ from the upstream graph constructors")
    if write:
        DISPUTE_VECTORS.write_bytes(disputes.read_bytes())
    check(json.loads(disputes.read_text()) == json.loads(DISPUTE_VECTORS.read_text()),
          "Dispute fixtures differ from the upstream graph constructors")


def replay(probe, path, name, *fixtures):
    version = subprocess.check_output(["forge", "--version"], text=True)
    check(FORGE in version, "Expected the pinned Forge build")
    shutil.copyfile(HERE / "Harness.sol", path / "test/Harness.sol")
    pairs = subprocess.check_output([probe, *fixtures], text=True).splitlines()
    check(len(pairs) == 8, "Expected two graph sizes on each of four networks")
    cases = ['// SPDX-License-Identifier: MIT', 'pragma solidity ^0.8.28;',
             'import {Harness} from "./Harness.sol";', f'contract {name} {{']
    for i, pair in enumerate(pairs):
        graph, call = pair.split()
        bytes.fromhex(graph)
        bytes.fromhex(call)
        cases.append(f'function test_vector_{i}() external {{ new Harness().run(hex"{graph}", hex"{call}"); }}')
    (path / f"test/{name}.t.sol").write_text("\n".join(cases + ['}']))
    result = subprocess.check_output(["forge", "test", "--offline", "--match-contract", name,
                                      "--code-size-limit", "100000", "--json"], cwd=path, text=True)
    suite, = json.loads(result).values()
    tests = suite["test_results"]
    check(len(tests) == len(pairs) and all(t["status"] == "Success" for t in tests.values()),
          "Settlement replay failed")
    print(f"Checked txid, outpoints, Gateway settlement and rejections for {len(tests)} {name} transactions")


def compare(probe, path):
    """Run the production contracts through every entry and compare both status maps."""
    shutil.copyfile(HERE / "Machine/Replay.sol", path / "test/Replay.sol")
    rows = subprocess.check_output([probe, VECTORS, TAKE1_VECTORS, DISPUTE_VECTORS], text=True).splitlines()
    check(len(rows) == 8, "Expected two graph sizes on each of four networks")
    subprocess.run(["lake", "build", "+Composition.BitVM.Execution.Fixture",
                    "+Composition.BitVM.Execution.Proofs"], check=True, cwd=ROOT)
    original, table = (subprocess.check_output(["lean", ROOT / "tests" / name], cwd=ROOT, text=True).strip()
                       for name in ("GatewayTable.lean", "ExecutionTable.lean"))
    check(len(bytes.fromhex(table)) == 462 * 3 and original == table, "Gateway model disagreement")
    print("Checked 462 execution cells against the independent Gateway table")
    layout = json.loads((path / "out/Gateway.sol/GatewayUpgradeable.json").read_text())["storageLayout"]
    slots = {v["label"]: int(v["slot"]) for v in layout["storage"]}
    for record in ("PeginDataInner", "WithdrawData"):
        kind, = (t for t in layout["types"].values() if t["label"].endswith(f".{record}"))
        first = kind["members"][0]
        check((first["label"], first["slot"], first["offset"]) == ("status", "0", 0), "Unexpected status slot")
    cases = ['// SPDX-License-Identifier: MIT', 'pragma solidity ^0.8.28;',
             'import {Replay} from "./Replay.sol";', 'contract Machine is Replay {']
    for i, row in enumerate(rows):
        calls = [bytes.fromhex(call).hex() for call in row.split()]
        cases.append(f"function row_{i}() private pure returns (bytes[] memory r) {{ r = new bytes[]({len(calls)});")
        cases += [f'r[{j}] = hex"{call}";' for j, call in enumerate(calls)]
        chain = 2345 if i < 2 else 48816  # the peg-in magic of Bitcoin and of the test networks
        cases.append("}")
        for name in ("shared", "disputes"):
            cases.append(f"function test_{name}_{i}() external {{ deploy({chain}, row_{i}()); {name}(); }}")
    cases.append(f'function test_matrix() external {{ deploy(2345, row_0()); matrix(hex"{table}", '
                 f'{slots["peginDataMap"]}, {slots["withdrawDataMap"]}); }}')
    (path / "test/Machine.t.sol").write_text("\n".join(cases + ['}']))
    result = subprocess.run(["forge", "test", "--offline", "--match-contract", "^Machine$", "--json",
                             "--code-size-limit", "1000000", "--gas-limit", "100000000000"],
                            cwd=path, text=True, stdout=subprocess.PIPE)
    suite, = json.loads(result.stdout).values()
    tests = suite["test_results"]
    failed = {name: t["reason"] for name, t in tests.items() if t["status"] != "Success"}
    check(len(tests) == 17 and not failed, f"Gateway replay failed {failed}")
    differential(path, rows[0].split())
    regression(path, rows[0].split())
    print("Checked 56 dispute transactions under every type, shared peg-ins and 462 status transitions")
    from Composition.BitVM.Coverage.guards import compare_coverage
    compare_coverage(path, layout, rows[0], table)


def audit():
    subprocess.run(["lake", "build", "+Claims.Settlement", "+Claims.HappySettlement",
                    "+Claims.DisproveSettlement", "+Claims.Gateway", "+Claims.GoatBridge",
                    "+Composition.BitVM.Execution.Fixture"], cwd=ROOT, check=True)
    output = "".join(subprocess.check_output(["lean", ROOT / "tests" / name], cwd=ROOT, text=True)
                     for name in ("Settlement.lean", "HappySettlement.lean", "DisproveSettlement.lean",
                                  "Gateway.lean", "Execution.lean", "ExecutionFramework.lean",
                                  "GoatBridge.lean"))
    print(output, end="")
    expected = set()
    for ns, path in [("Composition.BitVM", HERE / "Proofs.lean"),
                     ("Composition.BitVM.Happy", HERE / "Happy/Proofs.lean"),
                     ("Composition.BitVM", HERE / "Ledger.lean"),
                     ("Composition.BitVM.Disprove", HERE / "Disprove/Proofs.lean"),
                     ("Composition.BitVM.Machine", HERE / "Machine/Proofs.lean"),
                     ("Lib.Execution.Model", ROOT / "Lib/Execution.lean"),
                     ("Composition.BitVM.Execution", HERE / "Execution/Adapters.lean"),
                     ("Composition.BitVM.Execution", HERE / "Execution/Proofs.lean"),
                     ("Composition.BitVM.Bridge", HERE / "Bridge.lean"),
                     ("Formal", ROOT / "Claims/GoatBridge.lean"),
                     ("Formal", ROOT / "Claims/Settlement.lean"),
                     ("Formal", ROOT / "Claims/HappySettlement.lean"),
                     ("Formal", ROOT / "Claims/DisproveSettlement.lean"),
                     ("Formal", ROOT / "Claims/Gateway.lean")]:
        for name in re.findall(r"^theorem ([.\w]+)", path.read_text(), re.M):
            expected.add(f"{ns}.{name}")
    entries = re.findall(r"^'([.\w]+)' (?:does not depend on any axioms|"
                         r"depends on axioms: \[([^\]]*)\])$", output, re.M)
    check(expected and len(entries) == len(expected) and expected == {n for n, _ in entries},
          "Missing or duplicate settlement audit")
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
            native(repo, probe, args.write)
        path = stage(Path(tmp), full=True)
        replay(probe, path, "UnhappyPath", VECTORS)
        replay(probe, path, "HappyPath", VECTORS, TAKE1_VECTORS)
        compare(probe, path)
        bindings = subprocess.check_output([probe, "--roles"], text=True)
        for target, lean in [(HERE / "Extraction.lean", project(path / "out", bindings)),
                             (HERE / "Happy/Extraction.lean", project_happy(path / "out")),
                             (HERE / "Disprove/Extraction.lean", project_dispute(path / "out", bindings)),
                             (HERE / "Machine/Extraction.lean", project_machine(path / "out"))]:
            if args.write:
                target.write_text(lean)
            check(lean == target.read_text(), f"Stale settlement extraction {target}")
    audit()


if __name__ == "__main__":
    main()
