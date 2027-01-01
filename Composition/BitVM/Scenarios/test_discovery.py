"""The control specifications are synthetic. The reviewed suite stays unchanged."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from discover import CATALOG, HERE, SPEC, canonical, complete, discover, read, review


def proceed(report):
    return next(r for r in report["regions"] if r["entry"] == "proceedWithdraw" and r["index"] == 4)


class Scenarios(unittest.TestCase):
    def test_unreachable_and_mixed(self):
        rows = {q["id"]: q for q in review(SPEC)["scenarios"]}
        self.assertEqual(rows["reject-unposted-withdrawal"]["status"], "unreachable")
        self.assertEqual(rows["reject-mismatched-withdrawal"]["status"], "unreachable")
        self.assertEqual(rows["require-graph-before-lock"]["indices"], [1, 5])
        self.assertEqual(rows["require-graph-before-lock"]["status"], "covered")

    def test_empty_suite_exposes_the_reachable_complement(self):
        report = discover(read(CATALOG), {"schema_version": 1, "scenarios": []})
        self.assertEqual(report["summary"]["missing"], 26)
        self.assertEqual(report["summary"]["infeasible"], 3)
        self.assertTrue(all(r["evidence"].endswith("/sample")
                            for r in report["regions"] if r["status"] == "missing"))

    def test_commit_matters_even_without_visible_writes(self):
        spec = read(SPEC)
        unlock = next(q for q in spec["scenarios"] if q["when"] == "unlockOperatorStake")
        unlock["then"]["commit"] = False
        report = discover(read(CATALOG), spec)
        self.assertEqual(report["summary"]["violation"], 1)
        self.assertEqual(report["summary"]["missing"], 0)

    def test_gap_has_reproducer(self):
        report = review(SPEC, "missing")
        self.assertFalse(complete(report))
        row = proceed(report)
        self.assertEqual((row["status"], row["matches"]), ("missing", []))
        self.assertEqual(report["summary"]["missing"], 1)
        self.assertEqual(report["summary"]["infeasible"], 3)
        sample = read(CATALOG)["programs"][6]["regions"][4]["sample"]
        self.assertTrue(row["evidence"].endswith("#/programs/6/regions/4/sample"))
        self.assertTrue(sample["validated"] and sample["history"])

    def test_overlap_and_conflict(self):
        report = review(SPEC, "overlap")
        self.assertTrue(complete(report))
        self.assertEqual(proceed(report)["matches"], ["proceed-and-burn", "control-overlap"])
        bad = proceed(review(SPEC, "conflict"))
        self.assertEqual(bad["status"], "conflict")
        self.assertEqual(bad["conflicts"], [["proceed-and-burn", "control-conflict"]])
        self.assertEqual(bad["violations"], ["control-conflict"])

    def test_postcondition_is_independent_of_matches(self):
        row = proceed(review(SPEC, "violation"))
        self.assertEqual(row["status"], "violation")
        self.assertEqual(row["observed"]["writes"], ["process", "burn"])
        self.assertEqual(row["violations"], ["proceed-and-burn"])
        for writes in [["mint", "mint", "enable", "bindPegin"], ["enable", "bindPegin", "mint"]]:
            spec = read(SPEC)
            mint = next(q for q in spec["scenarios"] if q["id"] == "mint-deposit-and-fee")
            mint["then"]["writes"] = writes
            self.assertEqual(discover(read(CATALOG), spec)["summary"]["violation"], 1)

    def test_skipped_comparison_is_not_false(self):
        spec = read(SPEC)
        reinit = next(q for q in spec["scenarios"] if q["id"] == "reopen-canceled-withdrawal")
        reinit["given"] = {"withdrawalUnused": True, "withdrawalCanceled": False}
        report = discover(read(CATALOG), spec)
        rule = next(q for q in report["scenarios"] if q["id"] == reinit["id"])
        self.assertEqual((rule["status"], rule["indices"]), ("unknown", []))
        self.assertEqual(report["summary"]["missing"], 1)

    def test_bounded_miss(self):
        report = review(SPEC, "unknown")
        self.assertEqual(report["summary"]["unknown"], 18)
        self.assertEqual(report["summary"]["infeasible"], 3)
        self.assertEqual(report["summary"]["missing"], 0)
        self.assertIsNone(proceed(report)["evidence"])
        self.assertFalse(complete(report))

    def test_fail_closed(self):
        for mutation in [dict(given={"peginUnsued": True}), dict(given={"peginUnused": 1}),
                         dict(when="other"), dict(then={"commit": True, "writes": ["missing"]}),
                         dict(then={"commit": False, "writes": ["burn"]}), dict(id="open-request")]:
            spec = read(SPEC)
            spec["scenarios"][0].update(mutation)
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                discover(read(CATALOG), spec)

    def test_control_identity_and_cli(self):
        before = SPEC.read_bytes()
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "report.json"
            cli = [sys.executable, HERE / "discover.py", "--control", "missing", "--output"]
            self.assertEqual(subprocess.run([*cli, path]).returncode, 1)
            report = read(path)
            self.assertEqual(report["control"], "missing")
            spec = read(SPEC)
            spec["scenarios"] = [q for q in spec["scenarios"] if q["id"] != "proceed-and-burn"]
            self.assertEqual(report["inputs"]["spec_sha256"], sha256(canonical(spec)).hexdigest())
            self.assertNotEqual(report["inputs"]["spec_sha256"], sha256(before).hexdigest())
            example = Path(tmp) / "spec.json"
            example.write_bytes(before)
            cmd = [sys.executable, HERE / "discover.py", "--spec", example, "--output", example]
            self.assertEqual(subprocess.run(cmd, capture_output=True).returncode, 2)
            self.assertEqual(example.read_bytes(), before)
        self.assertEqual(SPEC.read_bytes(), before)


if __name__ == "__main__":
    unittest.main()
