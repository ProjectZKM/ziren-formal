"""Compare the generated ordinary Gateway programs of two local git commits."""
import argparse
from collections import defaultdict
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MODEL = "Composition/BitVM/Machine/Extraction.lean"
MATRIX = HERE / "Matrix.lean"
# Pin the evaluator, state, raw transaction, graph data and packing definitions.
CONTEXT = ["lean-toolchain", *("Composition/BitVM/" + path + ".lean" for path in (
    "Domain", "Extraction", "Ledger", "Disprove/Domain", "Machine/Domain", "Machine/Proofs"))]
ENTRIES = ("postPeginRequest", "answerPeginRequest", "postPeginData", "postGraphData",
           "initWithdraw", "committeeCancelWithdraw", "proceedWithdraw", "unlockOperatorStake")
PEGINS = ("none", "pending", "withdrawable", "processing", "locked", "claimed", "discarded")
WITHDRAWALS = ("none", "processing", "initialized", "canceled", "complete", "disproved")
FIXTURES = ("matching", "unverified", "unknownOwner", "otherOwner", "otherKickoff",
            "otherInstance", "unposted", "unpostedOtherInstance", "unpostedWrongData",
            "otherGraphPeg", "otherWithdrawalPeg", "otherGraphAndWithdrawalPeg")
CASES = set(product(ENTRIES, FIXTURES, PEGINS, WITHDRAWALS))


def git(repo, *args):
    return subprocess.check_output(["git", *args], cwd=repo)


def model(repo, ref):
    commit = git(repo, "rev-parse", "--verify", "--end-of-options", ref + "^{commit}").decode().strip()
    for path in CONTEXT:
        if git(repo, "show", f"{commit}:{path}") != (ROOT / path).read_bytes():
            raise ValueError(f"{commit} has a different evaluator context at {path}")
    blob = git(repo, "show", f"{commit}:{MODEL}")
    return {"commit": commit, "program_sha256": sha256(blob).hexdigest()}, blob.decode()


def declaration(source, label):
    """Copy only the generated list equations unchanged into a distinct namespace."""
    match = re.fullmatch(
        r"(?:-- [^\n]*\n)?import Composition\.BitVM\.Machine\.Domain\s+"
        r"namespace Composition\.BitVM\.Machine\s+(?:/-- [^\n]* -/\s+)?"
        r"(def program : Entry → List Op"
        r"(?:\s*\| \.[A-Za-z]+ =>\s*\[(?:\.[A-Za-z0-9]+|[\s,\[\]])*\])+)"
        r"\s+end Composition\.BitVM\.Machine\s*", source)
    if not match or sorted(re.findall(r"\| \.(\w+) =>", match[1])) != sorted(ENTRIES):
        raise ValueError(f"{label} does not match the eight generated Gateway equations")
    namespace = "Composition.BitVM.Machine." + label
    return f"\nnamespace {namespace}\n{match[1]}\nend {namespace}\n"


def evaluate(left, right, case=None):
    expected = CASES if case is None else {tuple(case.split("/"))}
    if not expected <= CASES:
        raise ValueError("Expected entry/fixture/pegin/withdrawal from the Gateway matrix")
    # Both definitions are arguments to one invocation of the same Lean evaluator.
    code = MATRIX.read_text() + declaration(left, "Baseline") + declaration(right, "Candidate")
    code += ("\n#eval Composition.BitVM.SemanticDiff.comparePrograms "
             "Composition.BitVM.Machine.Baseline.program Composition.BitVM.Machine.Candidate.program "
             f'{json.dumps(case or "")}\n')
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Compare.lean"
        path.write_text(code)
        run = subprocess.run(["lean", "-j1", path], cwd=ROOT, capture_output=True, text=True)
        if run.returncode:
            raise ValueError("Lean comparison failed\n" + (run.stderr + run.stdout)[:2000])
    rows = {}
    for line in run.stdout.splitlines():
        row = json.loads(line)
        key = tuple(row[k] for k in ("entry", "fixture", "pegin", "withdrawal"))
        if key not in expected or key in rows:
            raise ValueError(f"Unexpected or duplicate comparison {key}")
        rows[key] = row
    if rows.keys() != expected:
        raise ValueError("Incomplete Gateway case matrix")
    return rows


def changes(a, b, path=""):
    if isinstance(a, dict) and isinstance(b, dict):
        if a.keys() != b.keys():
            raise ValueError("Different observation schemas")
        for key in sorted(a):
            yield from changes(a[key], b[key], f"{path}.{key}" if path else key)
    elif a != b:
        yield path


def summarize(diffs):
    """Combine rectangles only when every case in the product has the same effect."""
    by_pegin = defaultdict(list)
    for row in diffs:
        a, b = row["before"]["success"], row["after"]["success"]
        effect = "now accepted" if not a and b else "now rejected" if a and not b else "writes changed"
        key = (row["entry"], effect, tuple(row["changed"]))
        by_pegin[key, row["fixture"], row["pegin"]].append(row["withdrawal"])
    by_fixture = defaultdict(list)
    for (key, fixture, pegin), withdrawals in by_pegin.items():
        by_fixture[key, fixture, tuple(withdrawals)].append(pegin)
    groups = defaultdict(list)
    for (key, fixture, withdrawals), pegins in by_fixture.items():
        groups[key, tuple(pegins), withdrawals].append(fixture)
    for ((entry, effect, fields), pegins, withdrawals), fixtures in groups.items():
        yield dict(entry=entry, effect=effect, changed=list(fields), fixtures=fixtures,
                   pegins=list(pegins), withdrawals=list(withdrawals),
                   example="/".join([entry, fixtures[0], pegins[0], withdrawals[0]]))


def compare(repo, before, after, case=None):
    base, left = model(repo, before)
    candidate, right = model(repo, after)
    rows = evaluate(left, right, case)
    selected = []
    for row in rows.values():
        row["changed"] = list(changes(row["before"], row["after"]))
        if row["changed"] or case:
            selected.append(row)
    diffs = [row for row in selected if row["changed"]]
    return dict(base=base, candidate=candidate, matrix_sha256=sha256(MATRIX.read_bytes()).hexdigest(),
                compared=len(rows), differences=len(diffs), conditions=list(summarize(diffs)),
                cases=selected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base")
    parser.add_argument("candidate")
    parser.add_argument("--case", help="entry/fixture/pegin/withdrawal")
    parser.add_argument("--json", type=Path, help="write all changed cases and both observations")
    args = parser.parse_args()
    try:
        result = compare(ROOT, args.base, args.candidate, args.case)
        if args.json:
            args.json.write_text(json.dumps(result, indent=2) + "\n")
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        parser.error(str(error))
    print(f"Compared {result['compared']} calls, {result['differences']} changed")
    if args.case:
        print(json.dumps(result, indent=2))
    else:
        for group in result["conditions"]:
            print(f"{group['entry']} {group['effect']}  {', '.join(group['changed'])}")
            for k, values in [("fixtures", FIXTURES), ("pegins", PEGINS), ("withdrawals", WITHDRAWALS)]:
                print(" ", k, "all" if set(group[k]) == set(values) else ", ".join(group[k]))
            print(f"  lake env python3 {Path(__file__).resolve().relative_to(ROOT)} "
                  f"{result['base']['commit']} {result['candidate']['commit']} --case {group['example']}")
    return int(bool(result["differences"]))


if __name__ == "__main__":
    sys.exit(main())
