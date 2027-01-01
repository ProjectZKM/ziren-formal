"""Capture both settlement paths and every intermediate balance from fresh proxies."""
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
from Composition.BitVM.History.capture import words
from Projects.BitVML2Contracts.sources import FORGE, check, stage
from Projects.BitVMNode.BitvmGc.source import WORK, unpack_bitvm


def collect():
    WORK.mkdir(exist_ok=True)
    check(FORGE in subprocess.check_output(["forge", "--version"], text=True), "Use pinned Forge")
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        probe = build(unpack_bitvm(Path(tmp)))
        data = subprocess.check_output([probe, VECTORS, TAKE1_VECTORS, DISPUTE_VECTORS], text=True)
        rows = data.splitlines()
        check(len(rows) == 8, "Missing graph fixtures")
        row = rows[0].split()
        path = stage(Path(tmp), full=True)
        shutil.copyfile(HERE.parent / "Machine/Replay.sol", path / "test/Replay.sol")
        shutil.copyfile(HERE / "Observe.sol", path / "test/Observe.sol")
        src = ['// SPDX-License-Identifier: MIT', 'pragma solidity ^0.8.28;',
               'import {Observe} from "./Observe.sol";', 'contract Principal is Observe {',
               'function runPath(uint256 take) external {',
               f'bytes[] memory r = new bytes[]({len(row)});']
        src.extend(f'r[{i}] = hex"{bytes.fromhex(call).hex()}";' for i, call in enumerate(row))
        src.extend(['deploy(2345, r); play(take); }', 'function test_take1() external { this.runPath(8); }',
                    'function test_take2() external { this.runPath(9); }', '}'])
        (path / "test/Principal.t.sol").write_text("\n".join(src))
        result = subprocess.run(["forge", "test", "--offline", "--match-contract", "^Principal$",
                                 "--code-size-limit", "1000000", "-vv", "--json"], cwd=path, text=True,
                                stdout=subprocess.PIPE)
        if result.returncode:
            raise SystemExit(result.stdout[:1500] or "Forge failed")
        tests = json.loads(result.stdout)["test/Principal.t.sol:Principal"]["test_results"]
        check(set(tests) == {"test_take1()", "test_take2()"}, "Unexpected principal suite")
        records = []
        for name in ("test_take1()", "test_take2()"):
            test = tests[name]
            check(test["status"] == "Success", f"Foundry failed: {test['reason']}")
            header, *lines = test["decoded_logs"]
            records.append((words(header, 11), [words(line, 15) for line in lines]))
        return records
