"""Change the pinned Gateway and require the disprove or state machine proofs, or their
extraction, to fail. Every changed source must still compile."""
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[2]), str(HERE.parent), str(HERE.parent / "Happy"),
                str(HERE.parents[2] / "Projects/BitVMNode/BitvmGc")]
from Projects.BitVMNode.BitvmGc.negative import COMPONENT, reject
from Projects.BitVMNode.BitvmGc.source import ROOT, WORK
from Projects.BitVML2Contracts.sources import check, stage
from entries import project_dispute, project_machine
from negative import asts, rejected, replace

DISPROVE = "finishWithdrawDisproved"
GUARDIAN = """_parseQuickChallengeTx(rawChallengeFinishTx);
            if (kickoffTxid != graphData.kickoffTxid) revert TxidMismatch();
            if (kickoffVout != BitvmTxParser."""
# Function, Solidity change, change in the generated Lean, theorem that must fail.
MODEL = [
    ("Disprove", DISPROVE,
     """            if (challengeFinishTxid == graphData.take2Txid) {
                revert TxidMismatch();
            }
""", "", ".txidIsNot (.field .take2Txid),\n      .spends", ".spends", "finish_refers"),
    ("Disprove", DISPROVE, GUARDIAN + "GUARDIAN_CONNECTOR_VOUT", GUARDIAN + "CHALLENGE_CONNECTOR_VOUT",
     ".quickChallenge =>\n    [.input 0 (.field .kickoffTxid) (.const 3)]",
     ".quickChallenge =>\n    [.input 0 (.field .kickoffTxid) (.const 0)]", "finish_refers"),
    ("Disprove", DISPROVE, "graphData.operatorCommitTimeoutTxid", "graphData.take1Txid",
     ".txidIs (.field .operatorCommitTimeoutTxid)", ".txidIs (.field .take1Txid)", "finish_refers"),
    ("Machine", "initWithdraw", "        peginData.status = PeginStatus.Locked;\n", "",
     ".setPegin .argument .locked, .escrow, .setWithdrawTxid,\n      .setWithdraw .initialized, .setInstance",
     ".escrow, .setWithdrawTxid, .setWithdraw .initialized,\n      .setInstance", "entry_inv"),
    ("Machine", "initWithdraw", "graphData.peginTxid != peginData.peginTxid",
     "graphData.peginTxid != withdrawData.peginTxid", ".graphBound .pegin", ".graphBound .withdrawal",
     "entry_inv"),
    ("Machine", "committeeCancelWithdraw", "withdrawData.status != WithdrawStatus.Initialized",
     "withdrawData.status != WithdrawStatus.Processing",
     "[.withdrawIn [.initialized], .setWithdraw .canceled", "[.withdrawIn [.processing], .setWithdraw .canceled",
     "entry_inv"),
]
EXTRACTION = [
    ("Disprove", "the Disproved guard", replace(
        """        if (withdrawData.status == WithdrawStatus.Disproved) {
            revert AlreadyDisproved();
        }
""", "", DISPROVE)),
    ("Disprove", "the finish inclusion proof", replace(
        "        _verifyMerkleInclusion(challengeFinishTxProof, challengeFinishTxid, true);\n", "", DISPROVE)),
    ("Machine", "an accounted refund", replace("withdrawData.lockAmount);", "0);", "committeeCancelWithdraw")),
    ("Machine", "a closed set of entries", replace(
        "    function postPeginRequest(", """    function reopen(bytes16 id) external {
        withdrawDataMap[id].status = WithdrawStatus.None;
    }

    function postPeginRequest(""")),
]


def main():
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        path = stage(Path(tmp), full=True)
        out = Path(tmp) / "asts"
        bindings = "".join(f"array {k} {k}\nrow {k} {v}\n" for k, v in [
            ("verifierAssertTxids", "verifier_asserts"),
            ("operatorChallengeNackTxids", "operator_challenge_nacks")])
        project = {"Disprove": lambda: project_dispute(out, bindings), "Machine": lambda: project_machine(out)}
        model = {name: (HERE.parent / name / "Extraction.lean").read_text() for name in project}
        asts(path, out)
        for name, run in project.items():
            check(run() == model[name], f"The unchanged source gives another {name} projection")
        for name, function, before, after, old, new, theorem in MODEL:
            asts(path, out, replace(before, after, function))
            check(model[name].count(old) == 1 and project[name]() == model[name].replace(old, new),
                  f"Unexpected projection for a change in {function}")
            reject(name, "Extraction", old, new, "Proofs", theorem,
                   (COMPONENT, HERE.parent.relative_to(ROOT)))
        for name, reason, change in EXTRACTION:
            asts(path, out, change)
            rejected(project[name], reason)


if __name__ == "__main__":
    main()
