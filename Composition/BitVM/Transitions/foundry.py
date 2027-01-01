"""Run trace inputs alone through fresh proxies using the settlement fixture."""
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(ROOT), str(HERE.parent)]

from Composition.BitVM.Settlement.proxy import (DISPUTE_VECTORS, FORGE, OBSERVATIONS,
    OPENING, TAKE1_VECTORS, VECTORS, WORK, build, check, stage, unpack_bitvm, words)

SAT = 10**10


def generate(project, fixture, calls):
    """The generated Foundry test has no expected success flags, states or balances."""
    folder = project / "test"
    shutil.copyfile(HERE.parent / "Settlement/Schedule.sol", folder / "Schedule.sol")
    shutil.copyfile(HERE.parent / "Machine/Replay.sol", folder / "Replay.sol")
    source = ["// SPDX-License-Identifier: MIT", "pragma solidity ^0.8.28;",
              'import {Schedule} from "./Schedule.sol";', "contract TlcTrace is Schedule {",
              "function test_play() external {", f"bytes[] memory r = new bytes[]({len(fixture)});"]
    source.extend(f'r[{i}] = hex"{bytes.fromhex(data).hex()}";' for i, data in enumerate(fixture))
    source.extend(["deploy(2345, r);", f'play(hex"{bytes(calls).hex()}");', "}", "}"])
    test = folder / "TlcTrace.t.sol"
    test.write_text("\n".join(source) + "\n")
    artifact = WORK / "goat-transitions" / sha256(test.read_bytes()).hexdigest()
    artifact.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(test, artifact / test.name)


def run(project, calls):
    result = subprocess.run(["forge", "test", "--offline", "--match-contract", "^TlcTrace$",
                             "--code-size-limit", "1000000", "--gas-limit", "100000000000",
                             "-vv", "--json"], cwd=project, text=True, stdout=subprocess.PIPE)
    tests = json.loads(result.stdout)["test/TlcTrace.t.sol:TlcTrace"]["test_results"]
    check(set(tests) == {"test_play()"}, "Missing TLC test")
    test = tests["test_play()"]
    check(test["status"] == "Success", f"TLC test failed: {test['reason']}")
    result.check_returncode()
    rows = [words(line, len(OBSERVATIONS)) for line in test["decoded_logs"]]
    check([r[0] for r in rows] == calls, "Unexpected native input order")
    return rows


def project(row):
    # Convert raw pegBTC token balances to exact satoshis before comparison.
    check(all(amount % SAT == 0 for amount in row[4:7]), "Fractional satoshi in proxy observation")
    return row[:4] + [balance // SAT for balance in row[4:7]]


def observe(actions, opening):
    check(FORGE in subprocess.check_output(["forge", "--version"], text=True), "Use pinned Forge")
    WORK.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        probe = build(unpack_bitvm(Path(tmp)))
        vectors = subprocess.check_output([probe, VECTORS, TAKE1_VECTORS, DISPUTE_VECTORS],
                                          text=True).splitlines()
        check(len(vectors) == 8, "Expected two graph sizes on four networks")
        project_dir = stage(Path(tmp), full=True)
        calls = list(OPENING) + actions
        generate(project_dir, vectors[0].split(), calls)
        rows = run(project_dir, calls)
    check([r[:4] for r in rows[:len(OPENING)]] == opening, "Native and Lean openings disagree")
    initial = rows[len(OPENING) - 1]
    check(initial[7:] == [10**18] * 3, "Unexpected collateral prestate")
    path = rows[len(OPENING):]
    check(all(r[7:] == initial[7:] for r in path), "Unexpected collateral change")
    return project(initial)[2:], [project(row) for row in path]
