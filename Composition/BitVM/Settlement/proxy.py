"""Re-capture the fixed history and observe each schedule against isolated local proxies."""
from itertools import permutations
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(ROOT), str(HERE.parent)]

from Composition.BitVM.check import VECTORS, TAKE1_VECTORS, DISPUTE_VECTORS, build
from Composition.BitVM.History.capture import capture, words
from Projects.BitVML2Contracts.sources import FORGE, check, stage
from Projects.BitVMNode.BitvmGc.source import WORK, unpack_bitvm

OPENING = (0, 1, 2, 3)
PATHS = sorted(set(permutations((4, 4, 5, 6, 6))))
OBSERVATIONS = ("action", "success", "withdrawal", "pegin", "gatewayPegBTC", "operatorPegBTC",
                "pegBTCSupply", "lockedStake", "staked", "stakeCustody")


def generate(path, row):
    """Generate one fresh deployment per path, without expected values in the EVM."""
    shutil.copyfile(HERE / "Schedule.sol", path / "test/Schedule.sol")
    src = ['// SPDX-License-Identifier: MIT', 'pragma solidity ^0.8.28;',
           'import {Schedule} from "./Schedule.sol";',
           'contract SettlementSchedules is Schedule {',
           'function runPath(bytes calldata actions) external {',
           f'bytes[] memory r = new bytes[]({len(row)});']
    src.extend(f'r[{i}] = hex"{bytes.fromhex(call).hex()}";' for i, call in enumerate(row))
    src.append('deploy(2345, r); play(actions); }')
    for i, order in enumerate(PATHS):
        data = bytes(OPENING + order).hex()
        src.append(f'function test_order_{i}() external {{ this.runPath(hex"{data}"); }}')
    (path / "test/Orders.t.sol").write_text("\n".join(src + ['}']))


def run(path):
    result = subprocess.run(["forge", "test", "--offline", "--match-contract", "^SettlementSchedules$",
                             "--code-size-limit", "1000000", "--gas-limit", "100000000000",
                             "-vv", "--json"], cwd=path, text=True, stdout=subprocess.PIPE)
    suites = json.loads(result.stdout)
    tests = suites["test/Orders.t.sol:SettlementSchedules"]["test_results"]
    check(set(tests) == {f"test_order_{i}()" for i in range(len(PATHS))}, "Missing Solidity schedules")
    observations = {}
    for i, order in enumerate(PATHS):
        test = tests[f"test_order_{i}()"]
        check(test["status"] == "Success", f"Foundry failed for {order}: {test['reason']}")
        rows = [words(line, len(OBSERVATIONS)) for line in test["decoded_logs"]]
        check(tuple(row[0] for row in rows) == OPENING + order, f"Incomplete EVM path {order}")
        observations[order] = rows
    result.check_returncode()
    return observations


def collect():
    WORK.mkdir(exist_ok=True)
    check(FORGE in subprocess.check_output(["forge", "--version"], text=True), "Use pinned Forge")
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        probe = build(unpack_bitvm(Path(tmp)))
        data = subprocess.check_output([probe, VECTORS, TAKE1_VECTORS, DISPUTE_VECTORS], text=True)
        rows = data.splitlines()
        check(len(rows) == 8, "Expected two graph sizes on four networks")
        row = rows[0].split()
        path = stage(Path(tmp), full=True)
        shutil.copyfile(HERE.parent / "Machine/Replay.sol", path / "test/Replay.sol")
        generate(path, row)
        return capture(path, row), run(path)
