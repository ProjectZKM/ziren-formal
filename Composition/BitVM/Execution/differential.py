"""Encode deterministic Lean traces for two local Foundry proxy harnesses."""
import json
from pathlib import Path
import shutil
import subprocess

from Projects.BitVML2Contracts.sources import REPO, ROOT, check

HERE = Path(__file__).resolve().parent


def stake_bytes(step):
    op, sender, amount, *obs = step
    check(op in range(5) and sender in (3, 4, 5) and len(obs) == 6, "Invalid stake input")
    return bytes([op, sender]) + amount.to_bytes(32, "big") + bytes(obs)


def differential(path, row):
    subprocess.run(["lake", "build", "+Composition.BitVM.Execution.Generate"], cwd=REPO, check=True)
    lines = subprocess.check_output(["lean", "--run", "tests/Generate.lean"], cwd=REPO, text=True)
    paths = [json.loads(line) for line in lines.splitlines()]
    gateway, stake = paths[:7], paths[7:]
    check(len(stake) == 166 and all(len(s) == 4 for p in gateway for s in p), "Unexpected trace shape")
    check({s[0] for p in gateway for s in p} == set(range(11)), "Missing Gateway action")
    amounts = {0, 1, 2**256 - 1} | {n + d for n in (20, 40, 60, 100) for d in (-1, 0, 1)}
    grid = {(op, sender, n) for op in range(5) for sender in ([4] if op < 2 else [3, 4, 5])
            for n in amounts}
    check({tuple(p[-1][:3]) for p in stake[1:]} == grid, "Incomplete boundary grid")

    shutil.copyfile(HERE / "Traces.sol", path / "test/Traces.sol")
    shutil.copyfile(ROOT / "Lifecycle.t.sol", path / "test/Lifecycle.t.sol")
    src = ['// SPDX-License-Identifier: MIT', 'pragma solidity ^0.8.28;',
           'import {GatewayTrace, StakeTrace} from "./Traces.sol";',
           'contract GeneratedGateway is GatewayTrace {',
           f'function row() private pure returns (bytes[] memory r) {{ r = new bytes[]({len(row)});']
    src.extend(f'r[{j}] = hex"{bytes.fromhex(call).hex()}";' for j, call in enumerate(row))
    src.append('}')
    for i, trace in enumerate(gateway):
        data = b"".join(bytes(step) for step in trace).hex()
        src.append(f'function test_path_{i}() external {{ deploy(2345, row()); execute(hex"{data}"); }}')
    src.extend(['}', 'contract GeneratedStake is StakeTrace {'])
    for i, trace in enumerate(stake):
        data = b"".join(map(stake_bytes, trace)).hex()
        src.append(f'function test_path_{i}() external {{ this.execute(hex"{data}"); }}')
    (path / "test/Generated.t.sol").write_text("\n".join(src + ['}']))
    result = subprocess.run(["forge", "test", "--offline", "--match-contract", "^Generated(Gateway|Stake)$",
                             "--code-size-limit", "1000000", "--gas-limit", "100000000000", "--json"],
                            cwd=path, text=True, stdout=subprocess.PIPE)
    suites = json.loads(result.stdout)
    for name, traces, flag in [("Gateway", gateway, 1), ("Stake", stake, 3)]:
        tests = suites[f"test/Generated.t.sol:Generated{name}"]["test_results"]
        check(set(tests) == {f"test_path_{i}()" for i in range(len(traces))}, f"Missing {name} traces")
        for i, trace in enumerate(traces):
            test = tests[f"test_path_{i}()"]
            check(test["status"] == "Success", f"{name} path {i} {test['reason']} input {trace}")
        steps = [s for trace in traces for s in trace]
        passed = sum(s[flag] for s in steps)
        check(0 < passed < len(steps), f"Missing {name} success or rollback")
        print(f"Checked {name} differential: {len(traces)} traces, {len(steps)} calls, "
              f"{passed} committed, {len(steps) - passed} reverted")
    result.check_returncode()
