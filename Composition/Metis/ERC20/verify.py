"""Audit Lean results, compare the Solidity projection and replay Standard ERC20 calls."""
from pathlib import Path
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PROJECT = ROOT / "Projects/Metis/ERC20"
sys.path.insert(0, str(PROJECT))
from stage import check, forge, sources
from extract import body, CASES, compile_ast, nodes, one, render


def audit():
    checks = [("Metis.ERC20", file) for file in (HERE / "Trace.lean", HERE / "Accounting.lean")]
    checks.append(("Formal", ROOT / "Claims/MetisERC20.lean"))
    expected = {f"{ns}.{name}" for ns, file in checks
                for name in re.findall(r"^theorem ([\w.]+)", file.read_text(), re.M)}
    check(len(expected) == 24, "Review the ERC20 theorem manifest")
    cmd = ["lean", "-DwarningAsError=true"]
    subprocess.run([*cmd, HERE / "Examples.lean"], cwd=ROOT, check=True)
    program = "import Claims.MetisERC20\n" + "".join(f"#print axioms {name}\n" for name in sorted(expected))
    result = subprocess.check_output([*cmd, "--stdin"], cwd=ROOT, text=True, input=program)
    reports = re.findall(r"^'([\w.]+)' (?:does not depend on any axioms|"
                         r"depends on axioms: \[([^\]]*)\])$", result, re.M)
    check(len(reports) == len(expected) and {k for k, _ in reports} == expected, "Incomplete ERC20 audit")
    for name, axioms in reports:
        # Lean v4.37.0 defines `WellFounded.fix` with `Classical.choice`, so every statement
        # that mentions the model's `Nat` bit operations reports it.
        unexpected = {a.strip() for a in axioms.split(",") if a.strip()} - {
            "propext", "Quot.sound", "Classical.choice"}
        check(not unexpected, f"Unexpected axioms in {name} {unexpected}")
    print(result, end="")
    print(f"PASS {len(expected)} audited ERC20 declarations and executable examples")


def controls(ast, spec, lean):
    def mutate(node, field, replacement, *, reject=False):
        before = node[field]
        node[field] = replacement
        try:
            changed = render(ast, spec)
        except ValueError:
            if not reject:
                raise
        else:
            check(not reject and changed != lean, "AST change escaped extraction")
        finally:
            node[field] = before

    cancellation = body(ast, "OutboxStorage", "checkCancellation")
    cutoff, = [n for n in nodes(cancellation, "BinaryOperation") if n["operator"] == "<"]
    mutate(cutoff, "operator", "<=")
    shift, = [n for n in nodes(cancellation, "BinaryOperation") if n["operator"] == "<<"]
    mutate(shift["rightExpression"], "value", "9")
    auth = body(ast, "L1BridgeDispatcher", "_authenticate")
    call, = [n for n in nodes(auth, "MemberAccess") if n["memberName"] == "verifyAccepted"]
    mutate(call, "memberName", "verifyApplied")
    nonce = one(body(ast, "BridgeCodec", "messageID"), "encode")[2]
    mutate(nonce, "name", "source", reject=True)
    amount = one(body(ast, "BridgeAssetToken", "mintBridgeAsset"), "_mint")[1]
    mutate(amount, "memberName", "recipient", reject=True)
    print("PASS five AST controls for the cutoff, packing, proof direction, message key and mint amount")


def replay(repo, solc, binary):
    shutil.copyfile(HERE / "Standard.t.sol", repo / "test/Standard.t.sol")
    names = CASES + ["testRecipientRefundAfterBurn"]
    env = {k: v for k, v in os.environ.items() if not k.startswith(("FOUNDRY_", "DAPP_"))}
    env["RAYON_NUM_THREADS"] = "2"
    result = subprocess.run([binary, "test", "--offline", "--use", solc, "--json",
                             "--match-contract", "^(FreshERC20BridgeTest|StandardRefundTest)$",
                             "--match-test", "^(" + "|".join(names) + r")\(\)$"],
                            text=True, cwd=repo, stdout=subprocess.PIPE, env=env)
    tests = {k: t["status"] for suite in json.loads(result.stdout).values()
             for k, t in suite["test_results"].items()}
    check(result.returncode == 0 and tests == {name + "()": "Success" for name in names},
          f"Unexpected ERC20 tests {tests}")
    print("PASS Foundry on Amsterdam", tests)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="only refresh the extracted Lean source")
    parser.add_argument("--lean-only", action="store_true", help="only audit the checked-in Lean projection")
    args = parser.parse_args()
    if not args.write:
        audit()
    if args.lean_only:
        return
    (ROOT / ".work").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".work") as tmp:
        repo, solc = sources(Path(tmp))
        ast = compile_ast(repo, solc)
        spec = json.loads((repo.parent / "spec/protocol/bridge.json").read_text())
        lean = render(ast, spec)
        generated = PROJECT / "Generated.lean"
        if args.write:
            generated.write_text(lean)
            return
        check(generated.read_text() == lean, "Stale Metis ERC20 projection")
        controls(ast, spec, lean)
        replay(repo, solc, forge(Path(tmp)))


if __name__ == "__main__":
    main()
