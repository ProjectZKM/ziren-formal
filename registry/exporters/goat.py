"""Describe the ordinary Gateway execution profile and its independent observations."""
from pathlib import Path

from Composition.BitVM.Reports.export import BITVM, REGIONS, collect
from tools.reports.contract import evidence


def arguments(parser):
    for flag in ("scenarios", "diff", "history", "regions"):
        parser.add_argument("--" + flag, type=Path)


def export(revision, args):
    default = BITVM / "Scenarios/report.json"
    result = collect(revision, args.scenarios or (default if default.exists() else None),
                     args.diff, args.history, args.regions or REGIONS)
    for item in result["properties"]:
        item["audit"] = ("tests/Gateway.lean" if item["group"] == "Gateway" else
                         "Projects/BitVML2Contracts/Lifecycle/Audit.lean")
    machine = "Composition/BitVM/"
    links = {
        "program": machine+"Machine/Extraction.lean",
        "proof": machine+"Regions/Proofs.lean",
        "catalog": machine+"Regions/regions.json",
        "traces": "tests/GatewayCoverage.lean",
        "checks": machine+"Coverage/Guards.sol",
        "matrix": machine+"SemanticDiff/Matrix.lean",
        "capture": machine+"History/Capture.sol",
        "runner": "tests/BitVMHistory.lean",
        "comparison": machine+"History/replay.py",
    }
    files = [
        ["Gateway programs", links["program"], "Projection"],
        ["StakeManagement", "Projects/BitVML2Contracts/Lifecycle/Extracted.lean", "Projection"],
        ["Unified transaction model", machine+"Execution/Model.lean", "Semantics"],
        ["Rollback and history", machine+"Execution/Proofs.lean", "Proofs"],
        ["Guard outcomes", machine+"Coverage/coverage.tsv", "Report"],
        ["Targeted rejections", links["checks"], "Foundry"],
        ["Reachability witnesses", links["catalog"], "Report"],
        ["Region certificates", machine+"Regions/check.py", "Audit"],
        ["Revision comparison", machine+"SemanticDiff/check.py", "Tests"],
        ["Replay input profile", machine+"History/inputs.json", "Fixture"],
        ["Claim registry", "STATUS.md", "Audit"],
        ["Source revisions", "sources.json", "Source pins"],
    ]
    rows = {
        "properties": evidence("available", "Claims/Gateway.lean", "Selected statements and audits.",
                               dict(items=result["properties"], files=files, hashes=result["hashes"])),
        "models": evidence("available", links["program"], "Projected entry programs.",
                           dict(items=result["models"])),
        "coverage": evidence("available", machine+"Coverage/coverage.tsv", "Projected guard visits.",
                             dict(rows=result["coverage"])),
        "regions": evidence("available", links["catalog"], "Reachability from sample states.",
                            dict(catalog=result["regions"], topology=result["topology"], links=links,
                                 title="Gateway", arguments="Instance, posted peg-in ID, posted kickoff ID and raw transaction ID.")),
    }
    if result["scenarios"]:
        rows["scenarios"] = evidence("available", "Scenario report", "Finite complement.", result["scenarios"])
    if result["comparison"]:
        diff = result["comparison"]
        diff["command"] = ("lake env python3 Composition/BitVM/SemanticDiff/compare.py "
                           f'{diff["base"]["commit"]} {diff["candidate"]["commit"]}')
        rows["comparison"] = evidence("available", "Semantic comparison",
            "Eight ordinary Gateway entries. Settlement, token balances and external guards are excluded.", diff)
    if result["history"]:
        trace = result["history"]
        state = {"Match": "passed", "Mismatch": "failed", "Unknown": "available"}[trace["result"]]
        trace["title"] = "Single operator · one graph"
        rows["replay"] = evidence(state, "Foundry observation file",
            "Local proxies with a fixture light client. Production history is unknown.", trace)
    return rows
