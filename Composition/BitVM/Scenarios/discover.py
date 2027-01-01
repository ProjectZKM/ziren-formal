"""Find uncovered paths and conflicting expectations in the Gateway scenario suite."""
import argparse
from copy import deepcopy
import subprocess
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from tools.scenarios import analyze, require

CATALOG = HERE.parent / "Regions/regions.json"
SPEC = HERE / "spec.json"
REPORT = HERE / "report.json"

# The public names denote typed Machine.Op values. Test positions follow the
# left-to-right order within one guard. The same constants feed the Lean check.
ENTRIES = ("postPeginRequest", "answerPeginRequest", "postPeginData", "postGraphData",
           "initWithdraw", "committeeCancelWithdraw", "proceedWithdraw", "unlockOperatorStake")
GUARDS = {
    "Op.peginIs (Site.argument) (PeginStatus.none)": ["peginUnused"],
    "Op.peginIs (Site.argument) (PeginStatus.pending)": ["peginPending"],
    "Op.peginIs (Site.argument) (PeginStatus.withdrawable)": ["peginWithdrawable"],
    "Op.instanceParsed": ["instanceMatches"],
    "Op.verified": ["inclusionAccepted"],
    "Op.graphUnposted": ["graphUnposted"],
    "Op.graphOnPegin": ["submittedPeginMatches"],
    "Op.withdrawIn [WithdrawStatus.none, WithdrawStatus.canceled]": [
        "withdrawalUnused", "withdrawalCanceled"],
    "Op.withdrawIn [WithdrawStatus.initialized]": ["withdrawalInitialized"],
    "Op.graphBound (Owner.pegin)": ["postedForPegin", "matchesPegin"],
    "Op.graphBound (Owner.withdrawal)": ["postedForWithdrawal", "matchesWithdrawal"],
    "Op.txidIs (Field.kickoffTxid)": ["kickoffMatches"],
}
WRITES = {
    "request": "Op.setPegin (Site.argument) (PeginStatus.pending)",
    "enable": "Op.setPegin (Site.argument) (PeginStatus.withdrawable)",
    "bindPegin": "Op.setPeginTxid",
    "mint": "Op.mint",
    "publish": "Op.setGraph",
    "setInstance": "Op.setInstance",
    "lock": "Op.setPegin (Site.argument) (PeginStatus.locked)",
    "escrow": "Op.escrow",
    "bindWithdrawal": "Op.setWithdrawTxid",
    "initialize": "Op.setWithdraw (WithdrawStatus.initialized)",
    "cancel": "Op.setWithdraw (WithdrawStatus.canceled)",
    "refund": "Op.refund",
    "unlockStored": "Op.setPegin (Site.stored) (PeginStatus.withdrawable)",
    "process": "Op.setWithdraw (WithdrawStatus.processing)",
    "burn": "Op.burn",
}


def fields(pairs):
    require(len(pairs) == len(dict(pairs)), "Duplicate JSON key")
    return dict(pairs)


def read(path):
    return json.loads(path.read_text(), object_pairs_hook=fields)


def project(data):
    """Translate evaluated tests, preserving skipped comparisons as absent keys."""
    names = {op: key for key, op in WRITES.items()}
    require(len(names) == len(WRITES) and not names.keys() & GUARDS.keys(), "Ambiguous operation")
    regions, available = [], {}
    for p, program in enumerate(data["programs"]):
        entry, ops = program["entry"], program["ops"]
        require(entry in ENTRIES and entry not in available, "Unexpected Gateway entry")
        require(all(op in names or op in GUARDS for op in ops), f"Unknown operation in {entry}")
        keys = [key for op in ops for key in GUARDS.get(op, [])]
        require(len(set(keys)) == len(keys), f"Duplicate test name in {entry}")
        available[entry] = set(keys)
        for index, row in enumerate(program["regions"]):
            facts = {}
            require(len(row["tests"]) <= len(ops), f"Trace too long in {entry}")
            for op, outcomes in zip(ops, row["tests"]):
                tests = GUARDS.get(op, [])
                require(bool(outcomes) == bool(tests) and len(outcomes) <= len(tests)
                        and all(type(x) is bool for x in outcomes), "Invalid guard outcomes")
                facts.update(zip(tests, outcomes))
            path = f"../Regions/regions.json#/programs/{p}/regions/{index}"
            status = row["status"]
            evidence = None
            if status == "witness":
                require(row["sample"]["validated"] is True, "Unvalidated sample")
                evidence = path + "/sample"
            elif status == "infeasible":
                evidence = "Composition.BitVM.Regions.reachable_region"
            observed = {"commit": row["commit"], "writes": [names[x] for x in row["writes"]]}
            regions.append(dict(entry=entry, index=index, reachability=status, facts=facts,
                                observed=observed, evidence=evidence, source=path))
    require(set(available) == set(ENTRIES), "Incomplete Gateway catalog")
    return regions, available


def discover(data, spec):
    rows, guards = project(data)
    return analyze(rows, spec, guards, WRITES)


CONTROLS = ("missing", "overlap", "conflict", "violation", "unknown")


def control(data, spec, name):
    """Synthetic regression cases, always separate from the reviewed inputs."""
    require(name in CONTROLS, f"Invalid control {name}")
    test = deepcopy(spec)
    rules = test["scenarios"]
    target, = [q for q in rules if q["id"] == "proceed-and-burn"]
    if name == "missing":
        rules.remove(target)
    elif name == "violation":
        target["then"]["writes"].remove("burn")
    elif name in {"conflict", "overlap"}:
        rule = deepcopy(target)
        rule["id"] = "control-" + name
        rule["given"] = {"inclusionAccepted": True}
        if name == "conflict":
            rule["then"] = {"commit": False, "writes": []}
        rules.append(rule)
    else:
        path = CATALOG.parent / "Generate.lean"
        data = json.loads(subprocess.check_output(["lean", "-j2", "--run", path, "0"],
                                                  cwd=HERE.parents[2], text=True))
    return data, test


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def review(spec_file, variant=None):
    data, spec = read(CATALOG), read(spec_file)
    if variant:
        data, spec = control(data, spec, variant)
    report = discover(data, spec)
    if variant:
        report["control"] = variant
        report["inputs"] = {"encoding": "canonical-json", "depth": data["depth"],
                            "regions_sha256": sha256(canonical(data)).hexdigest(),
                            "spec_sha256": sha256(canonical(spec)).hexdigest()}
    else:
        report["inputs"] = {"encoding": "file-bytes", "depth": data["depth"],
                            "regions_sha256": sha256(CATALOG.read_bytes()).hexdigest(),
                            "spec_sha256": sha256(spec_file.read_bytes()).hexdigest()}
    return report


def complete(report):
    return (all(r["status"] in {"covered", "infeasible"} for r in report["regions"])
            and all(q["status"] in {"covered", "unreachable"} for q in report["scenarios"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    inputs = parser.add_mutually_exclusive_group()
    inputs.add_argument("--spec", type=Path, default=SPEC)
    inputs.add_argument("--control", choices=CONTROLS, help="generate a labeled test report")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    try:
        report = review(args.spec, args.control)
        text = json.dumps(report, indent=2, sort_keys=True) + "\n"
        if args.output:
            require(args.output.resolve() not in {REPORT.resolve(), SPEC.resolve(), CATALOG.resolve(),
                                                  args.spec.resolve()}, "Use a separate output path")
            args.output.write_text(text)
        else:
            print(text, end="")
        return 0 if complete(report) else 1
    except (ValueError, KeyError, OSError, TypeError) as err:
        parser.error(str(err))


if __name__ == "__main__":
    sys.exit(main())
