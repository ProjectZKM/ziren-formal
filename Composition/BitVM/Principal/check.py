"""Check principal accounting on the pinned BTC fixture and independent Gateway observations."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))

from Composition.BitVM.Principal.observe import NAMES, normalized, require, sat
from Composition.BitVM.Principal.proxy import collect
from Composition.BitVM.Settlement.check import revision
from Projects.BitVML2Contracts.sources import REV
from Projects.BitVMNode.BitvmGc.source import REV as NODE


def audit():
    files = [(path, "Composition.BitVM.Principal") for path in sorted(HERE.glob("*.lean"))]
    files.append((ROOT / "Claims/GoatPrincipal.lean", "Formal"))
    names = []
    for path, namespace in files:
        source = re.sub(r"/-.*?-/|--[^\n]*", "", path.read_text(), flags=re.S)
        require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|opaque)\b", source),
                f"Unexpected proof construct in {path.name}")
        names.extend(namespace + "." + name for name in re.findall(r"^theorem (\w+)", source, re.M))
    require(len(names) == len(set(names)) == 21, "Review principal proof inventory")
    script = "import Claims.GoatPrincipal\n" + "".join(f"#print axioms {n}\n" for n in names)
    report = subprocess.check_output(["lean", "-DwarningAsError=true", "--stdin"], cwd=ROOT,
                                     text=True, input=script)
    rows = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
                      report, re.M)
    require([n for n, _ in rows] == names, "Incomplete principal axiom report")
    audited = {}
    for name, used in rows:
        axioms = {a.strip() for a in used.split(",") if a.strip()}
        require(axioms <= {"propext", "Classical.choice", "Quot.sound"}, f"Unexpected axioms for {name}")
        audited[name] = sorted(axioms)
    print(f"Audited {len(rows)} principal declarations")
    return audited


def cases(obs):
    """Every committed prefix, then one changed fact at a time."""
    for n in range(len(obs["moves"]) + 1):
        case = dict(obs, moves=obs["moves"][:n])
        if not any(m["kind"] == "release" for m in case["moves"]):
            case["output"] = None
        yield f"prefix{n}", "Match", case
    for index, field in [(0, "amount"), (0, "instanceId"), (1, "beneficiary"), (1, "charge"),
                         (2, "graph"), (3, "amount"), (3, "beneficiary"), (4, "attempt"),
                         (5, "amount"), (6, "beneficiary"), (7, "amount"), (7, "beneficiary")]:
        case = deepcopy(obs)
        move = case["moves"][index]
        move[field] += 1
        yield f"{move['kind']}.{field}", "Mismatch", case
    for field in ("txid", "inputTx", "index", "destination", "value", "otherInputs", "miner", "anchor"):
        case = deepcopy(obs)
        case["output"][field] += 1
        yield f"bitcoin.{field}", "Mismatch", case
    case = deepcopy(obs)
    case["moves"][6]["attempt"] = case["moves"][3]["attempt"]
    yield "paymentOnRefundedAttempt", "Mismatch", case
    yield "duplicateReward", "Mismatch", dict(obs, moves=obs["moves"] + [obs["moves"][-1]])
    yield "noOutput", "Unknown", dict(obs, output=None)
    yield "missingEvidence", "Unknown", dict(obs, evidence=False)


def assess(path, header, rows):
    obs, indices = normalized(path, header, rows)
    trials = list(cases(obs))
    binding = dict(path=path, indices=indices, observation=obs)
    bad = deepcopy(binding)
    bad["indices"][6] -= 1
    stream = json.dumps(binding) + "\n" + json.dumps(bad) + "\n"
    stream += "".join(json.dumps(case) + "\n" for _, _, case in trials)
    output = subprocess.check_output(["lean", "-DwarningAsError=true", "--run", "tests/GoatPrincipal.lean"],
                                     input=stream, text=True, cwd=ROOT).splitlines()
    gateway = json.loads(output[path - 1])
    require(gateway == [row[:4] for row in rows], "Executor and Foundry diverged")
    require(output[2:4] == ["Aligned", "Diverged"], "Gateway event log projection mismatch")
    prefixes, controls = [], {}
    for (name, expected, _), line in zip(trials, output[4:], strict=True):
        result, _, payload = line.partition(" ")
        require(result == expected, f"Unexpected Take{path} verdict for {name}: {line}")
        if result == "Match":
            prefixes.append(dict(zip(NAMES, json.loads(payload), strict=True)))
        else:
            controls[name] = result
    require(len(prefixes) == 9 and len(controls) == 24, "Incomplete prefix or control matrix")
    for i, (row, index) in enumerate(zip(rows, indices, strict=True)):
        a = prefixes[index]
        wallet = sat(header[9]) - a["escrowed"] + a["refunded"] + a["rewards"]
        supply = sat(header[10]) + a["outstanding"]
        held = a["locked"] + a["retainedFees"]
        require([a["minted"], held, wallet, supply] == list(map(sat, row[4:8])),
                f"Unreconciled Take{path} balance at call {i}")
    print(f"Take{path} matched {len(gateway)} proxy calls, {len(prefixes)} account prefixes, "
          f"{len(controls)} controls")
    return {"path": f"Take{path}", "prefixes": prefixes, "controls": controls, "calls": gateway,
            "prefixAfterCall": indices, "operatorOutput": obs["output"]["value"],
            "otherInputs": obs["output"]["otherInputs"], "miner": obs["output"]["miner"],
            "anchor": obs["output"]["anchor"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", help="Full verification commit for a source archive")
    commit = revision(parser.parse_args().revision)
    axioms = audit()
    first, second = collect()
    report = {"schema": "goat-principal-v1", "source": REV, "node": NODE,
              "verification_revision": commit, "axioms": axioms,
              "scope": {"operatorReceipt": "fixture", "finality": "assumed", "stake": "separate",
                        "take2ConnectorAmounts": "fixture", "userBitcoinReceipt": "unobserved"},
              "paths": [assess(1, *first), assess(2, *second)]}
    (ROOT / ".work/goat-principal.json").write_text(json.dumps(report, sort_keys=True) + "\n")
    print("PASS GOAT principal accounting in .work/goat-principal.json")


if __name__ == "__main__":
    main()
