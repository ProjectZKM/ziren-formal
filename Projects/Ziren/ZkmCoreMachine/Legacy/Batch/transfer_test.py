"""Negative controls for selector transfer. No generated proof is replaced by a fixture."""
from copy import deepcopy
from pathlib import Path
import json
import unittest

import transfer


class TransferTests(unittest.TestCase):
    def setUp(self):
        self.name = "ZirenDet.Chips.AddSub.top.postconditions"
        self.valid = f"'{self.name}' depends on axioms: [propext, Quot.sound]"

    def status(self, text, code=0, matches=True):
        return transfer.assess(text, code, self.name, matches)["status"]

    def test_audit(self):
        self.assertEqual(self.status(self.valid), "accepted")
        self.assertEqual(self.status(self.valid, matches=False), "statement_changed")
        self.assertEqual(self.status(self.valid, 1), "lean_error")
        self.assertEqual(self.status(self.valid, None), "timeout")
        self.assertEqual(self.status(""), "audit_missing")
        self.assertEqual(self.status(self.valid + "\n" + self.valid), "audit_missing")
        self.assertEqual(self.status(self.valid.replace("propext", "sorryAx")), "sorryAx")
        self.assertEqual(self.status(self.valid.replace("propext", "custom")), "unexpected_axiom")
        self.assertEqual(self.status(self.valid.replace("AddSub", "DivRem")), "audit_missing")
        self.assertEqual(self.status("W.mk has too many fields\n" + self.valid, 1), "compiler_limit")

    def test_nested_projection(self):
        # A leaf moved within a conjunction. Do not edit unrelated occurrences of hw.
        old = "def constraints_0 (w : W) : Prop :=\n  A ∧\n  B ∧\n  C\n\n"
        new = old.replace("  A ∧\n", "")
        root = "def constraints (w : W) : Prop :=\n  constraints_0 w\n"
        proof = "have p := (And.left (And.right (hw)))\nclear hw"
        changed, paths = transfer.relocate(old + root, new + root, proof)
        self.assertEqual(changed, "have p := (And.left (hw))\nclear hw")
        self.assertEqual(paths, {"RL": "L"})

    def test_column_permutation(self):
        old = "  /-- `x_1` -/\n  v1 : F\n  /-- `y_2` -/\n  v2 : F\n"
        new = old.replace("x_1", "y_1").replace("y_2", "x_2")
        text, mapping = transfer.map_columns(old, new, "w.v1 + w.v2")
        self.assertEqual((text, mapping), ("w.v2 + w.v1", {"1": "2", "2": "1"}))
        with self.assertRaises(SystemExit):
            transfer.map_columns(old, new.replace("y_1", "x_1"), "w.v1")

    def test_wrong_statement_never_runs(self):
        # An unmatched statement must not reach Lean, even with a valid proof.
        probe = transfer.attempt(None, {}, "direct", self.name, "", False, 1)
        self.assertEqual(probe["status"], "statement_changed")

    def test_manifest(self):
        report = json.loads((Path(__file__).parent / "transfer.json").read_text())
        rows = report["selectors"]
        self.assertEqual(len(rows), 23)
        self.assertEqual(sum("remapped" in row for row in rows.values()), 8)
        self.assertEqual({c for c, row in rows.items() if "regenerated" in row}, transfer.REPROVE)
        self.assertEqual(report["totals"],
                         {"direct": 10, "remapped": 4, "relocated": 1, "regenerated": 8})
        for chip, row in rows.items():
            transfer.validate_row(chip, row, False)
            self.assertEqual(row["direct"]["statement_matches"], "remapped" not in row)
            for key in ("archived_source", "current_source"):
                source = row[key]
                self.assertRegex(source["file_sha256"], "^[0-9a-f]{64}$")
                self.assertLess(source["top_line"], source["theorem_line"])
        self.assertEqual(transfer.summarize(rows), report)

    def test_retry(self):
        report = json.loads((Path(__file__).parent / "transfer.json").read_text())
        retries = json.loads((Path(__file__).parent / "retry.json").read_text())
        self.assertEqual(set(retries), transfer.SLOW)
        for chip, retry in retries.items():
            row = report["selectors"][chip]
            method, attempt = retry["method"], retry["audit"]
            self.assertEqual(row["name"], retry["name"])
            self.assertEqual(row[method]["status"], "deferred")
            self.assertEqual(row[method]["source_sha256"], attempt["source_sha256"])
            row[method] = attempt
            if attempt["status"] == "accepted":
                row["accepted"] = method
            transfer.validate_row(chip, row, True)

    def test_tainted_evidence(self):
        rows = json.loads((Path(__file__).parent / "transfer.json").read_text())["selectors"]
        for chip, key in (("AddSub", "direct"), ("Branch", "regenerated"),
                          ("BitwiseImm", "regenerated"), ("MiscInstrs", "remapped")):
            for field, value in (("exit_code", 1), ("statement_matches", False),
                                 ("axioms", ["sorryAx"]), ("status", "timeout")):
                row = deepcopy(rows[chip])
                row[key][field] = value
                with self.assertRaises(SystemExit):
                    transfer.validate_row(chip, row, False)
        row = deepcopy(rows["MiscInstrs"])
        row["remapped"]["reimport"]["status"] = "lean_error"
        with self.assertRaises(SystemExit):
            transfer.validate_row("MiscInstrs", row, False)


if __name__ == "__main__":
    unittest.main()
