"""Cross-check the first missing guard outcomes against the pinned Gateway."""
import csv
import json
from pathlib import Path
import shutil
import subprocess

from Projects.BitVML2Contracts.sources import check

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def run_foundry(path, layout, row, expected):
    record, = (t for t in layout["types"].values() if t["label"].endswith(".WithdrawData"))
    txid, = (m for m in record["members"] if m["label"] == "peginTxid")
    check(txid["offset"] == 0 and txid["type"] == "t_bytes32", "Unexpected withdrawal txid layout")
    slot, = (item["slot"] for item in layout["storage"] if item["label"] == "withdrawDataMap")
    calls = [bytes.fromhex(data).hex() for data in row.split()]
    shutil.copyfile(HERE / "Guards.sol", path / "test/Guards.sol")
    code = [
        "// SPDX-License-Identifier: MIT",
        "pragma solidity ^0.8.28;",
        'import {Guards} from "./Guards.sol";',
        "contract GuardCoverage is Guards {",
        "function setUp() public {",
        f"bytes[] memory r = new bytes[]({len(calls)});",
        *(f'r[{i}] = hex"{data}";' for i, data in enumerate(calls)),
        f"withdrawalSlot = {int(slot)};",
        f"txidOffset = {int(txid['slot'])};",
        "deploy(2345, r);",
        "}}",
    ]
    (path / "test/GuardCoverage.t.sol").write_text("\n".join(code))
    result = subprocess.run(["forge", "test", "--offline", "--match-contract", "^GuardCoverage$",
                             "--json", "--code-size-limit", "1000000"],
                            cwd=path, text=True, stdout=subprocess.PIPE)
    suite, = json.loads(result.stdout).values()
    tests = suite["test_results"]
    failed = {name: t["reason"] for name, t in tests.items() if t["status"] != "Success"}
    check(set(tests) == expected and not failed and result.returncode == 0,
          f"Gateway guard replay failed {failed}, mismatched cases {set(tests) ^ expected}")
    print(f"Checked exact Gateway errors and unchanged records and token observations in {len(tests)} cases")


def compare_coverage(path, layout, row, table):
    output = subprocess.check_output(["lean", "--run", ROOT / "tests/GatewayCoverage.lean"],
                                     cwd=ROOT, text=True)
    ordinary, report = output.split("\n", 1)
    check(len(table) == 462 * 6 and ordinary == table[:336 * 6],
          "Traced calls differ from the ordinary entries in GatewayTable.lean")
    check(report == (HERE / "coverage.tsv").read_text(), "Stale Gateway coverage report")
    guards = list(csv.DictReader(report.splitlines(), delimiter="\t"))
    rejected = [g for g in guards if int(g["addedFail"])]
    expected = {f"test_{g['entry']}_{g['op']}()" for g in rejected}
    synthetic = {g["entry"] for g in rejected if g["rejectionSetup"] == "synthetic"}
    check(len(expected) == 8 and synthetic == {"proceedWithdraw"}, "Unexpected rejection inventory")
    initial = sum(int(g["pass"]) > 0 for g in guards) + sum(int(g["fail"]) > 0 for g in guards)
    total = 2 * len(guards)
    final = sum(int(g[field]) + int(g["added" + field.title()]) > 0
                for g in guards for field in ("pass", "fail"))
    check((initial, final, total) == (22, 30, 30), "Unexpected guard coverage")
    print(report, end="")
    print(f"Checked 336 ordinary cells and {len(expected)} first failures, "
          f"{initial}/{total} to {final}/{total} guard outcomes")
    run_foundry(path, layout, row, expected)
