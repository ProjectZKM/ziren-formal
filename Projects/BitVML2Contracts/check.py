"""Check Lean proofs, source correspondence and the two local EVM harnesses."""
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from controls import mutated, rejected
from extract import contract, extract, one
from lifecycle import extract_lifecycle
from sources import FORGE, REPO, ROOT, WORK, check, stage

CLAIMS = {"lock_result", "unlock_result", "balance_bound", "rollback", "history_bound"}
LIFECYCLE = {
    "initialize_result", "stake_result", "unstake_result", "lockStake_result", "unlockStake_result",
    "slashStake_result", "registerPubkey_result", "unregisterPubkey_result", "lock_agrees",
    "unlock_agrees", "revert_unchanged", "sound_step", "locked_le_total", "isolation",
    "configuration_fixed", "registry_inverse", "accounting_step", "accounting_history", "solvent",
    "stake_covered", "Example.bank_exact", "Example.example_history", "Example.example_final",
    "Example.example_covered"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SUITE = "test/Stake.t.sol:StakeCheck"
LIFECYCLE_SUITE = "test/Lifecycle.t.sol"
RUNS = 256


def execute(cmd, cwd, env, expect_failure=False):
    p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True)
    if (p.returncode != 0) != expect_failure:
        raise SystemExit(f"Unexpected exit {p.returncode} for {cmd}\n{p.stdout}\n{p.stderr}")
    return p.stdout


def compile_module(tmp, name, text=None, expect_failure=False):
    path = tmp / ROOT.relative_to(REPO) / f"{name}.lean"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text if text is not None else (ROOT / f"{name}.lean").read_text())
    return execute(["lean", "-DwarningAsError=true", "-o", path.with_suffix(".olean").relative_to(tmp),
                    path.relative_to(tmp)], tmp, dict(os.environ, LEAN_PATH=str(tmp)), expect_failure)


def audit(log, prefix, claims):
    audited = set()
    for line in log.splitlines():
        found = re.fullmatch(rf"'{re.escape(prefix)}\.([\w.]+)' (?:depends on axioms: \[(.*)\]"
                             r"|does not depend on any axioms)", line)
        check(found is not None and set(filter(None, (found[2] or "").split(", "))) <= ALLOWED, line)
        audited.add(found[1])
    check(audited == claims, f"Unexpected audit results {audited ^ claims}")
    print(f"PASS {prefix} {len(audited)} claims and axiom audit", flush=True)


def proofs(tmp, modified=None):
    version = execute(["lean", "--version"], REPO, dict(os.environ))
    check("version 4.35.0," in version, f"Unexpected compiler {version}")
    for m in ("Semantics", "Extracted", "Proofs", "Audit"):
        fail = modified is not None and m == "Proofs"
        log = compile_module(tmp, m, modified if m == "Extracted" else None, fail)
        if fail:
            check("Proofs.lean:" in log and "error: omega could not prove" in log, log)
            return
    audit(log, "Stake", CLAIMS)
    for m in ("Semantics", "Extracted", "Results", "Invariants", "Accounting", "Example", "Audit"):
        log = compile_module(tmp, f"Lifecycle/{m}")
    audit(log, "Stake.Lifecycle", LIFECYCLE)


def lifecycle_mutations(artifact, tmp):
    """Every changed program must fail inside the exact result of its entry."""
    for m in ("Semantics", "Extracted", "Proofs", "Lifecycle/Semantics"):
        compile_module(tmp, m)
    lines = (ROOT / "Lifecycle/Results.lean").read_text().splitlines()
    count = 0
    for name, text, theorem in mutated(artifact):
        compile_module(tmp, "Lifecycle/Extracted", text)
        log = compile_module(tmp, "Lifecycle/Results", expect_failure=True)
        errors = [int(n) for n in re.findall(r"Results\.lean:(\d+):\d+: error", log)]
        start = next(i for i, s in enumerate(lines, 1) if s.startswith(f"theorem {theorem} "))
        stop = next(i for i, s in enumerate(lines, 1) if i > start and s.startswith(("theorem ", "end ")))
        check(errors and all(start <= n < stop for n in errors),
              f"Expected errors only inside {theorem} for '{name}'\n{log}")
        count += 1
        print(f"PASS mutation rejected by {theorem} ({name})", flush=True)
    print(f"PASS {count} lifecycle mutations, {rejected(artifact)} unsupported inputs rejected", flush=True)


def artifacts(project):
    path = project / "out/StakeManagement.sol/StakeManagement.json"
    artifact = json.loads(path.read_text())
    metadata = artifact["metadata"]
    settings = metadata["settings"]
    check(metadata["compiler"]["version"] == "0.8.28+commit.7893614a" and settings["viaIR"]
          and settings["evmVersion"] == "prague"
          and settings["optimizer"] == {"enabled": True, "runs": 100}, "Unexpected solc metadata")
    for blob, digest in [
        (artifact["irOptimized"].encode(),
         "df7bae5f963d1e5a233ba125446ca2bff9f3c3ce830fc13c594f5343455926b4"),
        (bytes.fromhex(artifact["deployedBytecode"]["object"][2:]),
         "10c282236df7f9776da0f29e892e6127948814c97e63481832716a49ce9bd2b4"),
    ]:
        check(hashlib.sha256(blob).hexdigest() == digest, "Unexpected Yul or runtime bytecode")
    check(extract(artifact) == (ROOT / "Extracted.lean").read_text(), "Stale AST extraction")
    check(extract_lifecycle(artifact) == (ROOT / "Lifecycle/Extracted.lean").read_text(),
          "Stale lifecycle extraction")
    return artifact


def mutations(artifact, tmp):
    def statements(copy):
        fn = one(contract(copy)["nodes"], "FunctionDefinition", "lockStake")
        return fn["body"]["statements"]

    changed = deepcopy(artifact)
    statements(changed)[-2]["expression"]["operator"] = "-="
    caller = deepcopy(artifact)
    guard = statements(caller)[0]["expression"]["arguments"][0]
    guard["rightExpression"] = deepcopy(guard["leftExpression"])
    for name, mutation in [("arithmetic", changed), ("caller", caller)]:
        modified = extract(mutation)
        check(modified != extract(artifact), f"A changed {name} expression disappeared")
        proofs(tmp / name, modified)
    unsupported = deepcopy(artifact)
    statements(unsupported)[1]["expression"]["arguments"][0]["operator"] = ">"
    try:
        extract(unsupported)
    except ValueError as exc:
        check("Unsupported condition" in str(exc), str(exc))
    else:
        raise SystemExit("Unsupported condition accepted")
    print("PASS arithmetic and permission changes fail the proof, unsupported guard rejected", flush=True)


def foundry(project, env):
    def run(pattern):
        return json.loads(execute(["forge", "test", "--json", "--fuzz-runs", str(RUNS), "--fuzz-seed", "1234",
                                   "--match-contract", pattern], project, env))

    result = run("^StakeCheck$")[SUITE]["test_results"]
    check(set(result) == {f"testFuzz_{k}(uint256,uint256,uint256)" for k in ("lock", "unlock")},
          "Unexpected Foundry suite")
    for test in result.values():
        check(test["status"] == "Success" and test["kind"]["Fuzz"]["runs"] == RUNS, test)
    print(f"PASS Foundry {len(result)} properties × {RUNS} cases × 3 caller roles", flush=True)

    suites = run("^(LifecycleCheck|HistoryCheck|BoundaryCheck)$")
    tests = {name: test for suite in suites.values() for name, test in suite["test_results"].items()}
    check(set(tests) == {
        "testFuzz_stake(uint256,uint256,uint256,uint256,uint256)", "testFuzz_unstake(uint256,uint256,uint256)",
        "testFuzz_slash(uint256,uint256,uint256)", "testFuzz_history(uint256[32])", "testFuzz_registry(uint256)",
        "test_initialize_once()", "test_false_token_reverts()", "test_fee_token_breaks_coverage()",
        "test_reentrant_withdrawal()", "test_slash_frees_remainder()"}, f"Unexpected lifecycle suite {set(tests)}")
    for name, test in tests.items():
        fuzz = name.startswith("testFuzz_")
        check(test["status"] == "Success" and (not fuzz or test["kind"]["Fuzz"]["runs"] == RUNS), test)
    print(f"PASS Foundry {len(tests)} lifecycle tests, {RUNS} cases for each fuzz test", flush=True)


def halmos(project, env, suite, name, branching, expected):
    """Require complete exploration with every path terminating normally."""
    execute(["halmos", "--contract", name, "--panic-error-codes", "*",
             "--solver-command", "z3 -smt2", "--solver-threads", "2", "--solver-timeout-branching", branching,
             "--json-output", "result.json"], project, env)
    tests = json.loads((project / "result.json").read_text())["test_results"][suite]
    check({t["name"] for t in tests} == expected, "Unexpected symbolic suite")
    for test in tests:
        paths, successes, blocked = test["num_paths"]
        check(test["exitcode"] == test["num_models"] == test["num_bounded_loops"] == blocked == 0
              and paths == successes > 0, test)
        print(f"PASS Halmos {test['name']} ({paths} paths, {successes} successful)", flush=True)


def evm(tmp):
    project = stage(tmp)
    for name in ("Stake.t.sol", "Lifecycle.t.sol"):
        shutil.copyfile(ROOT / name, project / "test" / name)
    env = {"PATH": os.environ["PATH"], "HOME": str(tmp), "RAYON_NUM_THREADS": "2"}
    check(FORGE in execute(["forge", "--version"], project, env), "Expected Forge 1.5.0")
    check(execute(["halmos", "--version"], project, env).strip() == "halmos 0.3.3",
          "Expected Halmos 0.3.3")
    check("4.12.6 " in execute(["z3", "--version"], project, env), "Expected Z3 4.12.6")
    settings = json.loads(execute(["forge", "config", "--json"], project, env))
    check(settings["offline"] and not settings["ffi"], "Expected offline build with FFI disabled")
    foundry(project, env)
    artifact = artifacts(project)
    print("PASS solc AST, optimized Yul and runtime bytecode reproduced", flush=True)
    mutations(artifact, tmp)
    lifecycle_mutations(artifact, tmp / "lifecycle")
    halmos(project, env, SUITE, "StakeCheck", "5s",
           {f"check_{k}(uint256,uint256,uint256,uint256)" for k in ("lock", "unlock")})
    # The longer branching timeout prunes an infeasible path through three balances.
    halmos(project, env, f"{LIFECYCLE_SUITE}:LifecycleCheck", "LifecycleCheck", "60s",
           {"check_stake(uint256,uint256,uint256,uint256,uint256,uint256)",
            "check_unstake(uint256,uint256,uint256,uint256)", "check_slash(uint256,uint256,uint256,uint256)"})
    artifacts(project)


if __name__ == "__main__":
    check(sys.argv[1:] in ([], ["--proof"]), "usage: check.py [--proof]")
    WORK.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        proofs(Path(tmp))
    if not sys.argv[1:]:
        with TemporaryDirectory(dir=WORK) as tmp:
            evm(Path(tmp))
