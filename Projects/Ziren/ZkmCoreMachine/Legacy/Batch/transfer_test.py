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
        negative = self.valid.replace("propext", "sorryAx")
        self.assertEqual(self.status(negative, matches=False), "statement_changed")
        self.assertEqual(self.status(negative, code=None), "timeout")
        self.assertEqual(self.status(negative, code=1), "lean_error")
        self.assertEqual(self.status(negative + "\n" + self.valid), "audit_missing")
        self.assertEqual(self.status(negative.replace("Quot.sound", "other")), "unexpected_axiom")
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
                         {"direct": 10, "remapped": 6, "relocated": 1, "regenerated": 6})
        for chip, row in rows.items():
            transfer.validate_row(chip, row)
            self.assertEqual(row["direct"]["statement_matches"], "remapped" not in row)
            for key in ("archived_source", "current_source"):
                source = row[key]
                self.assertRegex(source["file_sha256"], "^[0-9a-f]{64}$")
                self.assertLess(source["top_line"], source["theorem_line"])
        self.assertEqual(transfer.summarize(rows), report)

    def test_required_archived_rejections(self):
        rows = json.loads((Path(__file__).parent / "transfer.json").read_text())["selectors"]
        expected = {"Bitwise", "BitwiseImm", "ShiftRight", "ShiftRightImm", "StoreNarrow", "StoreWord"}
        self.assertEqual({chip for chip, row in rows.items() if not row["accepted"]}, expected)
        for chip in sorted(expected):
            method = "remapped" if "remapped" in rows[chip] else "direct"
            for field, value in (("exit_code", 1), ("exit_code", None), ("statement_matches", False),
                                 ("axioms", []), ("axioms", ["other"]), ("axioms", ["sorryAx", "other"]),
                                 ("status", "timeout"), ("status", "compiler_limit"),
                                 ("status", "audit_missing"), ("status", "accepted")):
                row = deepcopy(rows[chip])
                row[method][field] = value
                with self.subTest(chip=chip, field=field, value=value), self.assertRaises(SystemExit):
                    transfer.validate_row(chip, row)

    def test_tainted_evidence(self):
        rows = json.loads((Path(__file__).parent / "transfer.json").read_text())["selectors"]
        for chip, key in (("AddSub", "direct"), ("Branch", "remapped"),
                          ("BitwiseImm", "regenerated"), ("MiscInstrs", "remapped")):
            for field, value in (("exit_code", 1), ("statement_matches", False),
                                 ("axioms", ["sorryAx"]), ("status", "timeout")):
                row = deepcopy(rows[chip])
                row[key][field] = value
                with self.assertRaises(SystemExit):
                    transfer.validate_row(chip, row)
        # Lean v4.37.0 compiles every selector directly, so the retry evidence is synthetic here.
        row = deepcopy(rows["MiscInstrs"])
        entry = row["remapped"]
        entry["compiler"] = dict(deepcopy(entry), status="compiler_limit", exit_code=1)
        entry["reimport"] = deepcopy(entry["compiler"]) | {"status": "accepted", "exit_code": 0}
        transfer.validate_row("MiscInstrs", row)
        entry["reimport"]["status"] = "lean_error"
        with self.assertRaises(SystemExit):
            transfer.validate_row("MiscInstrs", row)


if __name__ == "__main__":
    unittest.main()
