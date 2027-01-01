"""Fast controls for the second batch. No Lean process is started."""
import copy
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import current
import second
import shift
import tables


class SecondBatchTests(unittest.TestCase):
    def test_batches_partition_the_machine(self):
        """The two receipts and the selector audit cover 131 and 29 distinct statements."""
        first = json.loads((second.HERE / "current.json").read_text())["results"]
        rest = json.loads(second.RECEIPT.read_text())["results"]
        selectors = json.loads((second.HERE / "transfer.json").read_text())["selectors"]
        names = [*first, *rest, *(row["name"] for row in selectors.values())]
        self.assertEqual(len(names), len(set(names)))
        for theorem, count in zip(second.THEOREMS, (131, 29)):
            self.assertEqual(sum(n.endswith("." + theorem) for n in names), count)

    def test_receipt_rejects_open_claims(self):
        document = json.loads(second.RECEIPT.read_text())
        second.validate(document)
        name = "ZirenDet.Chips.U256Bitwise.U256Bitwise_is_and.deterministic"
        for path, value in [((name, "status"), "timeout"), ((name, "axioms"), ["sorryAx"]),
                            ((name, "table", "status"), "error"), ((name, "table", "axioms"), ["extra"]),
                            ((name, "premises"), [])]:
            changed = copy.deepcopy(document)
            row = changed["results"]
            for key in path[:-1]:
                row = row[key]
            row[path[-1]] = value
            with self.subTest(path=path), self.assertRaises(ValueError):
                second.validate(changed)
        for edit in (lambda r: r.pop(name), lambda r: r.update(extra=r[name]), lambda r: r[name].pop("table")):
            changed = copy.deepcopy(document)
            edit(changed["results"])
            with self.assertRaises(ValueError):
                second.validate(changed)

    def test_table_receipt_is_bound_to_the_first_batch(self):
        expected = tables.claims()
        document = json.loads(tables.RECEIPT.read_text())
        tables.validate(document, expected)
        name = next(iter(expected))
        for key, value in [("status", "timeout"), ("axioms", ["sorryAx"]), ("air", ""), ("ports", ""),
                           ("helpers", [])]:
            changed = copy.deepcopy(document)
            changed["results"][name][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                tables.validate(changed, expected)
        del document["results"][name]
        with self.assertRaises(ValueError):
            tables.validate(document, expected)

    def test_report_counts_each_claim_once(self):
        expected = {"A": dict(premises=["h_byte_and"]), "B": dict(premises=[])}
        row = lambda name: dict(name=name, source_sha256="x", status="pass", axioms=[])
        rows = [row("A"), row("A_table"), row("B")]
        self.assertEqual(second.report(rows, expected, {})["results"].keys(), {"A", "B"})
        for invalid in (rows[:1] + rows[2:], rows[1:], rows + rows[:1], rows + [row("B_table")]):
            with self.assertRaises(ValueError):
                second.report(invalid, expected, {})

    def test_failed_tactics_stay_failed(self):
        head = "theorem deterministic\n    (p : Prop) : p := by\n"
        line = "  first\n  | picus_cases [constraints_0]\n  | picus_safe (picus_det [constraints_0])\n"
        self.assertEqual(second.strict(head + line, "deterministic"),
                         head + line.replace("picus_safe (picus_det [constraints_0])", "picus_det [constraints_0]"))
        for body in (head + "  sorry\n", head + "  exact a -- admit\n", head + line + line, line,
                     head + "  | picus_safe (exact x)\n", head + line + "axiom bad : False\n"):
            with self.subTest(body=body), self.assertRaises(ValueError):
                second.strict(body, "deterministic")

    def test_helpers_become_tables(self):
        helper = ("namespace byte_{0}\n\n/-- Abstract helper: 2 input(s), 1 output(s).  Its relation is left "
                  "opaque; every\ncaller takes its determinism as a hypothesis. -/\n" + second.OPAQUE + "\nend byte_{0}\n")
        text = "import ZirenDet.Basic\n" + helper.format("and")
        staged = second.tabulate(text, ["byte_and"])
        self.assertIn("def rel : List F → List F → Prop := ZirenDet.ByteTable.bitwise .is_and\n", staged)
        self.assertNotIn("opaque", staged)
        for program, used in ((text, ["byte_or"]), (text + helper.format("or"), ["byte_and"]), (text[5:], ["byte_and"])):
            with self.assertRaises(ValueError):
                second.tabulate(program, used)
        self.assertIn("deterministic (ZirenDet.ByteTable.bitwise_unique .is_xor) (ZirenDet.ByteTable.shrCarry_unique) w",
                      second.corollary(["byte_xor", "byte_shr_carry"]))

    def test_shift_proof_needs_the_expected_module(self):
        with self.assertRaises(ValueError):
            shift.prove("theorem deterministic\n")
        self.assertEqual(shift.conjuncts("def constraints_0 (w : W) : Prop :=\n  a = 0 ∧\n  b = 0\n"),
                         [["a = 0", "b = 0"]])

    def test_objects_follow_their_source(self):
        """A resumed run keeps an object only while its input is unchanged."""
        with TemporaryDirectory() as tmp:
            folder = Path(tmp) / "X"
            make = lambda text: second.job(folder, "C", "M", "deterministic", text, "", 5)
            _, row, _ = make("a")
            self.assertEqual(row["name"], "ZirenDet.Chips.C.M.deterministic")
            (folder / "Current.olean").write_bytes(b"object")
            make("a")
            self.assertTrue((folder / "Current.olean").is_file())
            make("b")
            self.assertFalse((folder / "Current.olean").exists())

    def test_late_audit_is_checked_in_full(self):
        name = "ZirenDet.Chips.C.M.deterministic"
        good = f"'{name}' depends on axioms: [propext]\n"
        with TemporaryDirectory() as tmp, patch.dict(os.environ, LEAN_PATH=""):
            folder = Path(tmp)
            (folder / "Current.olean").write_bytes(b"object")
            for build, log, code in [("", good, 0), ("PICUS_OPEN", good, 0), ("", "", 0), ("", good, 1),
                                     ("", good.replace("propext", "sorryAx"), 0)]:
                (folder / "build.log").write_text(build)
                result = subprocess.CompletedProcess([], code, stdout=log)
                job = folder, dict(name=name, status="timeout", reason="audit exceeded 120 seconds"), 5
                with self.subTest(build=build, log=log, code=code), \
                        patch.object(subprocess, "run", return_value=result):
                    if (build, code) == ("", 0) and log == good:
                        self.assertEqual(second.reaudit(job)["status"], "pass")
                    else:
                        with self.assertRaises(ValueError):
                            second.reaudit(job)
                        self.assertEqual(job[1]["status"], "timeout")

    def test_allowed_axioms(self):
        self.assertEqual(second.ALLOWED, current.ALLOWED)
        self.assertEqual(second.ALLOWED, {"propext", "Classical.choice", "Quot.sound"})


if __name__ == "__main__":
    unittest.main()
