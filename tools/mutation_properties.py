"""Compare full and incremental registered checks on pinned, disposable Lean mutants."""
import argparse
from dataclasses import asdict, dataclass
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools.reports import contract as c, impact, plan

BASE = "60e8d5eeed3d33d53ece5ee0de664ea5b461a454"
GOAT = "Composition/BitVM/Machine/Domain.lean"
BUILD_ERROR = "error: Composition/BitVM/Machine/Proofs.lean:152:25: `grind` failed"
MARGIN_ERROR = "Margin at (0, 0, 0): expected [0, 40, 0, 1], got [0, 41, 0, 1]"


@dataclass(frozen=True)
class Case:
    family: str
    path: str
    before: str
    after: str
    task: str = ""


CASES = {
    "goat-harmful": Case("harmful", "Composition/BitVM/Transitions/Run.lean",
                         "101000000 - burnt", "101000000", "goat-settlement"),
    "metis-harmful": Case("harmful", "Composition/Metis/Transitions/Emit.lean",
                          "toJson t.refunded", "toJson t.delivered", "metis-settlement"),
    "btc-harmful": Case("harmful", "Projects/Hyperliquid/Margin/Probe.lean",
                        "Int.ofNat (maxLeverage n)", "Int.ofNat (maxLeverage n + 1)", "hyperliquid-margin"),
    "goat-positive": Case("equivalent", GOAT, "flatMap r.part", "flatMap (fun field => r.part field)"),
    "metis-edit": Case("equivalent", "Projects/Metis/ERC20/Model.lean", "o.verified &&", "id o.verified &&"),
    "proof-edit": Case("equivalent", "Projects/Hyperliquid/Margin/Model.lean",
                       "sizeE5 * markE6", "id (sizeE5 * markE6)"),
    "goat-edit": Case("build-control", GOAT, "log := e :: s.log", "log := id (e :: s.log)"),
}
ERRORS = (OSError, ValueError, KeyError, TypeError, AttributeError, subprocess.SubprocessError)


def clean(tree):
    c.require(impact._git(tree, "rev-parse", "--show-toplevel").decode().strip() == str(tree.resolve()),
              f"Expected a worktree at {tree}")
    c.require(not impact._git(tree, "status", "--porcelain"), f"Dirty worktree: {tree}")
    return impact._resolve(tree, impact._git(tree, "rev-parse", "HEAD").decode().strip())


def edited(tree, case):
    body = impact._git(tree, "show", BASE+":"+case.path)
    c.require(body.count(case.before.encode()) == 1, "Expected exactly one mutation site")
    return body.replace(case.before.encode(), case.after.encode())


def target(tree, case):
    commit = clean(tree)
    parents = impact._git(tree, "rev-list", "--parents", "-n", "1", commit).decode().split()
    c.require(parents == [commit, BASE], "Target must be one commit above the BTC baseline")
    diff = impact._changes(tree, BASE, commit)
    c.require(diff == [dict(status="M", path=case.path, old_path=None)], "Unexpected changed files")
    path = tree/case.path
    c.require(not path.is_symlink() and path.read_bytes() == edited(tree, case)
              == impact._git(tree, "show", commit+":"+case.path), "Unexpected mutation")
    return commit


def prepare(work, names):
    # No checkout, reset, cleanup or commit in an existing directory.
    base = work/"btc"
    c.require(clean(base) == BASE, "Wrong BTC baseline")
    for name in names:
        tree, case = work/name, CASES[name]
        if not tree.exists() and not tree.is_symlink():
            body = edited(base, case)
            impact._git(base, "-c", "core.hooksPath="+os.devnull,
                        "worktree", "add", "--detach", str(tree), BASE)
            (tree/case.path).write_bytes(body)
            impact._git(tree, "add", "--", case.path)
            impact._git(tree, "-c", "core.hooksPath="+os.devnull, "-c", "commit.gpgsign=false",
                        "commit", "-m", "Local verification control "+name)
        print(name, target(tree, case), flush=True)


def save(path, data):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, indent=2, sort_keys=True)+"\n")
    tmp.replace(path)


def table_path(tree, task):
    return tree/".work"/("transition-"+task.split("-")[0])/"rules.json"


def stamp(path):
    if not path.is_file():
        return None
    st = path.stat()
    return st.st_ino, st.st_mtime_ns, st.st_ctime_ns


def check_table(tree, case, output, previous, log):
    generated = table_path(tree, case.task)
    c.require(not generated.is_symlink() and stamp(generated) not in (None, previous),
              "Missing or stale transition export")
    original = str(Path(case.path).parent/"rules.json")
    diff = original+" "+str(generated.relative_to(tree))+" differ: byte "
    c.require(diff in log, "Expected cmp to report this exact pair of transition tables")
    expected = json.loads(impact._git(tree, "show", BASE+":"+original))
    # Compare the complete exported table to the predicted defect, including unchanged cells.
    for state in expected["states"]:
        values = state["values"]
        if case.task == "goat-settlement":
            values["supplySats"] = 101000000
        else:
            values["refunded"] = values["delivered"]
    raw = generated.read_bytes()
    (output/"mutated-rules.json").write_bytes(raw)
    c.require(raw == (json.dumps(expected, indent=2)+"\n").encode(), "Unexpected transition difference")
    return diff+log.split(diff, 1)[1].splitlines()[0]


def failure(tree, case, output, previous, driver):
    """A failed process alone establishes neither a build rejection nor a kill."""
    if case.family == "build-control":
        log = (output/"build.log").read_text()
        c.require(BUILD_ERROR in log and "lake" in driver, "Expected Lean proof failure absent")
        return "build_rejected", BUILD_ERROR
    c.require(case.family == "harmful", "Unexpected failure on an equivalent control")
    command = plan.COMMANDS[case.task]
    log = (output/(case.task+".log")).read_text()
    c.require(f"['make', '{command}']" in driver and
              re.search(r"\[Makefile:\d+: "+re.escape(command)+r"\] Error 1\b", log),
              "Expected the named Make recipe to fail")
    if case.task == "hyperliquid-margin":
        c.require(MARGIN_ERROR in log.splitlines(), "Unexpected BTC differential result")
        return "detected", MARGIN_ERROR
    return "detected", check_table(tree, case, output, previous, log)


def run_mode(tree, case, commit, mode, out, receipt, digest, prior):
    folder = out/mode
    folder.mkdir()
    argv = [str(ROOT/"zf"), "--root", str(tree), "verify", "--base", BASE, "--commit", commit,
            "--output", str(folder), "--json"]
    if mode == "full":
        argv.append("--full")
    else:
        argv.extend(["--receipt", str(receipt), "--receipt-sha256", digest])
    result = dict(argv=argv, outcome="inconclusive")
    try:
        c.require(target(tree, case) == commit, "Commit drift before verification")
        plan.read_receipt(receipt, BASE, digest)
        previous = stamp(table_path(tree, case.task))
        log = folder/"driver.log"
        start = monotonic()
        with log.open("wb") as stream:
            code = subprocess.run(argv, stdout=stream, stderr=subprocess.STDOUT,
                                  env=dict(os.environ, LC_ALL="C.UTF-8")).returncode
        result.update(exit=code, seconds=round(monotonic()-start, 3))
        c.require(target(tree, case) == commit, "Commit drift after verification")
        path = folder/"receipt.json"
        if code:
            failed = c.read(path)
            c.require(code == 2 and failed.get("status") == "failed" and failed.get("commit") == commit,
                      "Unconfirmed failure")
            result["outcome"], result["diagnostic"] = failure(tree, case, folder, previous, log.read_text())
        else:
            record = plan.read_receipt(path, commit)
            c.require(record["base"] == BASE and record["environment"] == prior["environment"]
                      and not record["plan"]["provisional"], "Incompatible target verification")
            checks = record["checks"]
            for key, row in checks.items():
                if row["action"] == "run":
                    c.require(row["origin"] == commit, "Wrong execution origin")
                else:
                    c.require(mode == "incremental" and row["action"] == "reuse" and
                              all(row[f] == prior["checks"][key][f] for f in ("origin", "log", "inputs", "proofs")),
                              "Wrong reuse origin")
            result.update(outcome="passed", ran=sorted(k for k,v in checks.items() if v["action"] == "run"),
                          reused=sorted(k for k,v in checks.items() if v["action"] == "reuse"),
                          checks_sha256=plan.digest({k:[v["inputs"], v["proofs"]] for k,v in checks.items()}))
    except ERRORS as ex:
        result["reason"] = str(ex)
    save(folder/"outcome.json", result)
    return result


def classify(row):
    modes = row["modes"]
    if not modes:
        return "unavailable"
    if set(modes) != {"full", "incremental"}:
        return "inconclusive"
    full, incremental = (modes[key] for key in ("full", "incremental"))
    pair = full["outcome"], incremental["outcome"]
    if "inconclusive" in pair:
        return "inconclusive"
    if pair == ("passed", "passed") and full["checks_sha256"] != incremental["checks_sha256"]:
        return "evidence_mismatch"
    if row["family"] == "equivalent":
        return "equivalent_pass" if pair == ("passed", "passed") else "unexpected"
    if row["family"] == "build-control":
        return "build_rejected" if pair == ("build_rejected", "build_rejected") else "unexpected"
    return {("detected", "detected"): "both_detected",
            ("detected", "passed"): "full_only_detected",
            ("passed", "detected"): "incremental_only_detected",
            ("passed", "passed"): "both_survived"}.get(pair, "unexpected")


def summarize(rows):
    groups = {}
    for name, row in rows.items():
        groups.setdefault(classify(row), []).append(name)
    counts = {k: len(groups.get(k, [])) for k in
              ("both_detected", "full_only_detected", "incremental_only_detected", "both_survived")}
    n = sum(counts.values())
    detections = {mode:counts["both_detected"]+counts[mode+"_only_detected"]
                  for mode in ("full", "incremental")}
    return dict(groups=groups, harmful=sum(r["family"] == "harmful" for r in rows.values()),
                denominator=n, detected=detections,
                rates={mode:k/n if n else None for mode,k in detections.items()},
                ok=bool(rows) and set(groups) <= {"both_detected", "equivalent_pass", "build_rejected"})


def suite(work, output, names, receipt, digest):
    c.require(clean(work/"btc") == BASE, "Wrong BTC baseline")
    prior = plan.read_receipt(receipt, BASE, digest)
    c.require(all(r["action"] == "run" and r["origin"] == BASE for r in prior["checks"].values()),
              "Require a full BTC baseline")
    c.require(not any(output.is_relative_to((work/n).resolve()) for n in ("btc", *CASES)),
              "Choose output outside worktrees")
    output.mkdir(parents=True, exist_ok=False)
    rows = {}
    for name in names:
        case, tree, out = CASES[name], work/name, output/name
        out.mkdir()
        row = rows[name] = dict(**asdict(case), modes={})
        try:
            commit = row["commit"] = target(tree, case)
            info = impact.analyze(tree, commit, base=BASE)
            row.update(impact=info["status"], unknown=info["unknown"],
                       affected=[p["id"] for p in info["properties"]])
            (out/"edit.patch").write_bytes(impact._git(tree, "diff", "--no-ext-diff", "--no-textconv",
                                                        BASE, commit, "--", case.path))
            for mode in ("full", "incremental"):
                print(name, mode, commit, flush=True)
                row["modes"][mode] = run_mode(tree, case, commit, mode, out, receipt, digest, prior)
        except ERRORS as ex:
            row["reason"] = str(ex)
        row["classification"] = classify(row)
        print(name, row["classification"], row.get("reason", ""), flush=True)
        summary = summarize(rows)
        summary["complete"] = len(rows) == len(names)
        summary["ok"] &= summary["complete"]
        save(output/"summary.json", dict(base=BASE, scope=plan.SCOPE, controller=plan.controller(),
                                         requested=names, receipt_sha256=digest, cases=rows, summary=summary))
    print(json.dumps(summary, sort_keys=True))
    return summary["ok"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("output", type=Path, nargs="?")
    parser.add_argument("--prepare-only", action="store_true")
    parser.add_argument("--case", action="append", choices=CASES)
    parser.add_argument("--receipt", type=Path)
    parser.add_argument("--receipt-sha256")
    args = parser.parse_args()
    work = args.work.resolve()
    names = args.case or list(CASES)
    if len(names) != len(set(names)):
        parser.error("Specify each case once")
    if args.prepare_only:
        if args.output or args.receipt or args.receipt_sha256:
            parser.error("Preparation takes only WORK and optional --case values")
        prepare(work, names)
        return 0
    if not (args.output and args.receipt and args.receipt_sha256):
        parser.error("Provide new OUTPUT, --receipt and --receipt-sha256")
    return 0 if suite(work, args.output.resolve(), names, args.receipt.resolve(), args.receipt_sha256) else 1


if __name__ == "__main__":
    raise SystemExit(main())
