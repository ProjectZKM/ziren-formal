"""Change the pinned Gateway source and require the happy-path proof or extraction to fail."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[2]), str(HERE.parent), str(HERE.parents[2] / "Projects/BitVMNode/BitvmGc")]
from Projects.BitVMNode.BitvmGc.negative import COMPONENT, reject
from Projects.BitVMNode.BitvmGc.source import ROOT, WORK
from Projects.BitVML2Contracts.sources import CACHE, SOLC, check, stage
from extract import project, project_happy

GATEWAY = "src/Gateway.sol"
DISPATCH = "graphData.take1Txid, true"
OTHER = "graphData.take2Txid, true"
REMOVED = {
    "transaction match": "        if (takeTxid != expectedTxid) revert TxidMismatch();\n",
    "inclusion proof": "        _verifyMerkleInclusion(takeProof, takeTxid, false);\n",
    "completion": "        withdrawData.status = WithdrawStatus.Complete;\n",
}


def asts(path, out, change=lambda text: text):
    """Parse and resolve the production sources without generating code."""
    gateway = path / GATEWAY
    original = gateway.read_text()
    gateway.write_text(change(original))
    remaps = [line.strip() for line in subprocess.check_output(
        ["forge", "remappings"], cwd=path, text=True).splitlines() if line.strip()]
    request = {"language": "Solidity",
               "sources": {GATEWAY: {"urls": [GATEWAY]}},
               "settings": {"remappings": remaps, "outputSelection": {"*": {"": ["ast"]}}}}
    raw = subprocess.check_output([CACHE / SOLC, "--standard-json", "--base-path", path,
                                   "--allow-paths", path], cwd=path, text=True,
                                  input=json.dumps(request))
    gateway.write_text(original)
    result = json.loads(raw)
    check(not [e for e in result.get("errors", []) if e["severity"] == "error"],
          f"The changed Gateway does not compile {result.get('errors')}")
    for source, contract, file in [("Gateway", "GatewayUpgradeable", GATEWAY),
                                   ("IGateway", "IGateway", "src/interfaces/IGateway.sol"),
                                   ("BitvmTxParser", "BitvmTxParser", "src/libraries/BitvmTxParser.sol")]:
        target = out / f"{source}.sol/{contract}.json"
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(json.dumps({"ast": result["sources"][file]["ast"]}))
    return out


def replace(before, after, function=None):
    def change(text):
        start = text.index(f"function {function}(") if function else 0
        end = text.index("\n    }\n", start) if function else len(text)
        body = text[start:end]
        check(body.count(before) == 1, f"Ambiguous source mutation {before}")
        return text[:start] + body.replace(before, after) + text[end:]
    return change


def rejected(run, reason):
    try:
        run()
    except (ValueError, KeyError) as error:
        print(f"PASS extraction rejects the Gateway without {reason} ({error})")
        return
    raise SystemExit(f"Expected the extraction to reject the Gateway without {reason}")


def main():
    model = (HERE / "Extraction.lean").read_text()
    # The route is shared. Only its bindings of Rust fields come from the probe.
    base = (HERE.parent / "Extraction.lean").read_text()
    bindings = "".join(f"part {k} {v}\n" for k, v in [
        ("version", "versionLE"), ("inputVector", "inputs"), ("outputVector", "outputs"),
        ("locktime", "zeroLock")])
    bindings += "field take2Txid take2_txid\ntxid take2_txid take2\n"
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        path = stage(Path(tmp), full=True)
        out = Path(tmp) / "asts"
        check(project_happy(asts(path, out)) == model, "The unchanged source gives another projection")
        route = project(out, bindings).split("def expected", 1)[1]
        check(route == base.split("def expected", 1)[1], "The unchanged source gives another route")
        wrong = project_happy(asts(path, out, replace(DISPATCH, OTHER)))
        check(wrong == model.replace(".take1Txid", ".take2Txid"), "Extraction ignores the dispatch")
        reject("Happy", "Extraction", ".take1Txid", ".take2Txid", "Proofs", "success_iff",
               (COMPONENT, HERE.parent.relative_to(ROOT)))
        asts(path, out, replace(" onlyCommittee", "", "finishWithdrawHappyPath"))
        rejected(lambda: project_happy(out), "the happy-path committee guard")
        for reason, statement in REMOVED.items():
            asts(path, out, replace(statement, "", "_finalizeWithdraw"))
            rejected(lambda: project(out, bindings), reason)


if __name__ == "__main__":
    main()
