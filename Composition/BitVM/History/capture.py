"""Capture observations directly from the pinned proxies in an isolated Foundry test."""
import json
from pathlib import Path
import shutil
import subprocess

from Projects.BitVML2Contracts.sources import REV, check
from Composition.BitVM.History.replay import NAMES, compare, expected, profile

HERE = Path(__file__).resolve().parent


def words(line, size):
    raw = bytes.fromhex(line.removeprefix("0x"))
    check(len(raw) == size * 32, "Unexpected ABI record size")
    return [int.from_bytes(raw[i:i + 32], "big") for i in range(0, len(raw), 32)]


def capture(path, row):
    shutil.copyfile(HERE / "Capture.sol", path / "test/Capture.sol")
    src = ['// SPDX-License-Identifier: MIT', 'pragma solidity ^0.8.28;',
           'import {Capture} from "./Capture.sol";', 'contract LocalHistory is Capture {',
           'function test_capture() external {', f'bytes[] memory r = new bytes[]({len(row)});']
    src.extend(f'r[{j}] = hex"{bytes.fromhex(call).hex()}";' for j, call in enumerate(row))
    src.append('deploy(2345, r); capture(); } }')
    (path / "test/LocalHistory.t.sol").write_text("\n".join(src))
    output = subprocess.check_output(["forge", "test", "--offline", "--match-contract", "^LocalHistory$",
                                      "--code-size-limit", "1000000", "-vv", "--json"], text=True, cwd=path)
    suite, = json.loads(output).values()
    test, = suite["test_results"].values()
    check(test["status"] == "Success" and len(test["decoded_logs"]) == 14, "Incomplete local history")
    header, *lines = test["decoded_logs"]
    chain, gateway, gw_hash, stake, st_hash, operator, token, tk_hash, *initial = words(header, 15)
    binding = {"profile": "foundry-single-graph-v1", "source": REV, "chain": chain,
               "gateway": f"0x{gateway:040x}", "gatewayCode": f"0x{gw_hash:064x}",
               "stake": f"0x{stake:040x}", "stakeCode": f"0x{st_hash:064x}",
               "token": f"0x{token:040x}", "tokenCode": f"0x{tk_hash:064x}",
               "operator": f"0x{operator:040x}"}
    entries = []
    for index, line in enumerate(lines):
        block, op, amount, sender, to, digest, *observed = words(line, 14)
        entries.append({"index": index, "block": block, "call": NAMES[op], "amount": amount,
                        "sender": f"0x{sender:040x}", "target": f"0x{to:040x}",
                        "calldataHash": f"0x{digest:064x}", "observed": observed})
    return {"binding": binding, "initial": initial, "evidence": {
        "fixture": 0, "headers": "recorded", "committee": "fixture", "registration": "fixture",
        "responseWindow": "elapsed", "token": "exact"}, "calls": entries}


def regression(path, row):
    from copy import deepcopy
    from Projects.BitVML2Contracts.sources import REPO

    trace = capture(path, row)
    artifact = REPO / ".work/bitvm-foundry.json"
    artifact.write_text(json.dumps(trace, indent=2) + "\n")
    plan = profile()
    rows = expected(plan)
    result = compare(trace, plan, rows)
    check(result["result"] == "Match", f"History replay failed {result}")
    changed = deepcopy(trace)
    changed["calls"][7]["observed"][4] += 1
    changed["calls"][8]["observed"][0] = 0
    diff = compare(changed, plan, rows)
    check(diff["result"] == "Mismatch" and diff["index"] == 7 and set(diff["differences"]) == {"lock"},
          f"Incorrect first difference {diff}")
    controls = [
        (0, lambda t: t["binding"].update(profile="production")),
        (0, lambda t: t["binding"].pop("stakeCode")),
        (0, lambda t: t["initial"].__setitem__(3, 0)),
        (0, lambda t: t["evidence"].pop("headers")),
        (1, lambda t: t["calls"].pop(1)),
        (2, lambda t: t["calls"][2].update(call="unmodeled")),
        (4, lambda t: t["calls"][4].update(index=3)),
        (6, lambda t: t["calls"][6].update(amount=101)),
        (7, lambda t: t["calls"][7].pop("calldataHash")),
        (8, lambda t: t["calls"][8]["observed"].__setitem__(0, True)),
        (9, lambda t: t["calls"][9].update(observed=None)),
        (12, lambda t: t["calls"].pop()),
        (13, lambda t: t["calls"].append(t["calls"][0])),
    ]
    for index, edit in controls:
        bad = deepcopy(trace)
        edit(bad)
        verdict = compare(bad, plan, rows)
        check(verdict["result"] == "Unknown" and verdict["index"] == index,
              f"Bad evidence accepted at {index}, got {verdict}")
    print(f"Checked offline history of {len(rows)} proxy calls, first mismatch and {len(controls)} unknowns")
