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

from extract import contract, extract, one
from sources import FORGE, REPO, ROOT, WORK, check, stage

CLAIMS = {"lock_result", "unlock_result", "balance_bound", "rollback", "history_bound"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SUITE = "test/Stake.t.sol:StakeCheck"
RUNS = 256


def execute(cmd, cwd, env, expect_failure=False):
    p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True)
    if (p.returncode != 0) != expect_failure:
        raise SystemExit(f"Unexpected exit {p.returncode} for {cmd}\n{p.stdout}\n{p.stderr}")
    return p.stdout


def proofs(tmp, modified=None):
    src = tmp / ROOT.relative_to(REPO)
    src.mkdir(parents=True)
    env = dict(os.environ, LEAN_PATH=str(tmp))
    version = execute(["lean", "--version"], REPO, env)
    check("version 4.35.0," in version, f"Unexpected compiler {version}")
    for m in ("Semantics", "Extracted", "Proofs", "Audit"):
        path = src / f"{m}.lean"
        if m == "Extracted" and modified:
            path.write_text(modified)
        else:
            shutil.copyfile(ROOT / path.name, path)
        fail = modified is not None and m == "Proofs"
        log = execute(["lean", "-DwarningAsError=true", "-o", path.with_suffix(".olean").relative_to(tmp),
                       path.relative_to(tmp)], tmp, env, fail)
        if fail:
            check("Proofs.lean:" in log and "error: omega could not prove" in log, log)
            return
    audited = set()
    for line in log.splitlines():
        found = re.fullmatch(r"'Stake\.(\w+)' depends on axioms: \[(.*)\]", line)
        check(found is not None and set(found[2].split(", ")) <= ALLOWED, line)
        audited.add(found[1])
    check(audited == CLAIMS, f"Unexpected audit results {audited}")
    print(f"PASS Lean {len(audited)} claims and axiom audit", flush=True)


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


def evm(tmp):
    project = stage(tmp)
    shutil.copyfile(ROOT / "Stake.t.sol", project / "test/Stake.t.sol")
    env = {"PATH": os.environ["PATH"], "HOME": str(tmp), "RAYON_NUM_THREADS": "2"}
    check(FORGE in execute(["forge", "--version"], project, env), "Expected Forge 1.5.0")
    check(execute(["halmos", "--version"], project, env).strip() == "halmos 0.3.3",
          "Expected Halmos 0.3.3")
    check("4.12.6 " in execute(["z3", "--version"], project, env), "Expected Z3 4.12.6")
    settings = json.loads(execute(["forge", "config", "--json"], project, env))
    check(settings["offline"] and not settings["ffi"], "Expected offline build with FFI disabled")
    result = json.loads(execute(["forge", "test", "--json", "--fuzz-runs", str(RUNS),
                                 "--fuzz-seed", "1234", "--match-contract", "^StakeCheck$"],
                                project, env))[SUITE]["test_results"]
    check(set(result) == {f"testFuzz_{k}(uint256,uint256,uint256)" for k in ("lock", "unlock")},
          "Unexpected Foundry suite")
    for test in result.values():
        check(test["status"] == "Success" and test["kind"]["Fuzz"]["runs"] == RUNS, test)
    print(f"PASS Foundry {len(result)} properties × {RUNS} cases × 3 caller roles", flush=True)
    artifact = artifacts(project)
    print("PASS solc AST, optimized Yul and runtime bytecode reproduced", flush=True)
    mutations(artifact, tmp)
    execute(["halmos", "--contract", "StakeCheck", "--panic-error-codes", "*",
             "--solver-command", "z3 -smt2", "--solver-threads", "2", "--solver-timeout-branching", "5s",
             "--json-output", "result.json"], project, env)
    tests = json.loads((project / "result.json").read_text())["test_results"][SUITE]
    check({t["name"] for t in tests} == {f"check_{k}(uint256,uint256,uint256,uint256)"
                                        for k in ("lock", "unlock")}, "Unexpected symbolic suite")
    for test in tests:
        paths, successes, blocked = test["num_paths"]
        check(test["exitcode"] == test["num_models"] == test["num_bounded_loops"] == blocked == 0
              and paths == successes > 0, test)
        print(f"PASS Halmos {test['name']} ({paths} paths, {successes} successful)", flush=True)
    artifacts(project)


if __name__ == "__main__":
    check(sys.argv[1:] in ([], ["--proof"]), "usage: check.py [--proof]")
    WORK.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        proofs(Path(tmp))
    if not sys.argv[1:]:
        with TemporaryDirectory(dir=WORK) as tmp:
            evm(Path(tmp))
