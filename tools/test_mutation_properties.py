"""Offline controls for the mutation driver. No Lake, Make recipes or solver runs."""
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import mutation_properties as m


def pair(a, b, family="harmful"):
    return dict(family=family, modes=dict(full=dict(outcome=a, checks_sha256="same"),
                                        incremental=dict(outcome=b, checks_sha256="same")))


class Mutations(unittest.TestCase):
    def setUp(self):
        self.work = Path(self.enterContext(TemporaryDirectory()))
        self.btc = self.work/"btc"
        self.btc.mkdir()
        m.impact._git(self.btc, "init", "--object-format=sha1")
        for key, value in (("user.name", "fixture"), ("user.email", "fixture@example.invalid")):
            m.impact._git(self.btc, "config", key, value)
        for case in m.CASES.values():
            path = self.btc/case.path
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes((ROOT/case.path).read_bytes())
        for name in ("BitVM", "Metis"):
            path = self.btc/"Composition"/name/"Transitions/rules.json"
            path.write_bytes((ROOT/path.relative_to(self.btc)).read_bytes())
        m.impact._git(self.btc, "add", "-A")
        m.impact._git(self.btc, "commit", "-qm", "fixture")
        self.enterContext(patch.object(m, "BASE", m.clean(self.btc)))

    def test_idempotent_worktrees_and_edit_guard(self):
        with redirect_stdout(StringIO()):
            m.prepare(self.work, m.CASES)
            expected = {name:m.clean(self.work/name) for name in m.CASES}
            m.prepare(self.work, m.CASES)
            self.assertEqual(expected, {name:m.clean(self.work/name) for name in m.CASES})
            tree = self.work/"goat-positive"
            path = tree/m.GOAT
            path.write_text("unexpected edits")
            with self.assertRaises(ValueError):
                m.prepare(self.work, ["goat-positive"])
            self.assertEqual(path.read_text(), "unexpected edits")
        self.assertEqual(m.clean(self.btc), m.BASE)

    def test_table_mismatch_requires_predicted_values_and_fresh_export(self):
        for name in ("goat-harmful", "metis-harmful"):
            case = m.CASES[name]
            source = Path(case.path).parent/"rules.json"
            table = json.loads((self.btc/source).read_bytes())
            dest = m.table_path(self.btc, case.task)
            dest.parent.mkdir(parents=True)
            log = f"{source} {dest.relative_to(self.btc)} differ: byte 123, line 12"
            dest.write_text(json.dumps(table, indent=2)+"\n")
            with self.assertRaises(ValueError):
                m.check_table(self.btc, case, self.work, None, log)
            if name == "goat-harmful":
                table["states"][3]["values"]["supplySats"] = 101000000
            else:
                table["states"][1]["values"]["refunded"] = 30
                table["states"][3]["values"]["refunded"] = 0
            dest.write_text(json.dumps(table, indent=2)+"\n")
            self.assertEqual(m.check_table(self.btc, case, self.work, None, log), log)
            with self.assertRaises(ValueError):
                m.check_table(self.btc, case, self.work, m.stamp(dest), log)

    def test_exact_target_and_failure_receipt(self):
        name = "btc-harmful"
        with redirect_stdout(StringIO()):
            m.prepare(self.work, [name])
        tree = self.work/name
        sha = m.clean(tree)
        case = m.CASES[name]
        def fake(argv, *, stdout, **kwargs):
            out = Path(argv[argv.index("--output")+1])
            if mode == "full":
                self.assertIn("--full", argv)
                self.assertNotIn("--receipt", argv)
            else:
                self.assertEqual(argv[argv.index("--receipt-sha256")+1], "pin")
            self.assertEqual(argv[argv.index("--commit")+1], sha)
            m.save(out/"receipt.json", dict(status="failed", commit=revision))
            stdout.write(b"Command '['make', 'check-hyperliquid-margin']' returned non-zero exit status 2.")
            (out/(case.task+".log")).write_text(text+"\nmake: *** [Makefile:648: check-hyperliquid-margin] Error 1\n")
            return SimpleNamespace(returncode=2)

        with patch.object(m, "subprocess", SimpleNamespace(run=fake, STDOUT=subprocess.STDOUT)), \
             patch.object(m.plan, "read_receipt", return_value={}):
            for i, (text, revision, expected) in enumerate([
                (m.MARGIN_ERROR, sha, "detected"), ("out of memory", sha, "inconclusive"),
                (m.MARGIN_ERROR, m.BASE, "inconclusive")]):
                (self.work/str(i)).mkdir()
                for mode in ("full", "incremental"):
                    result = m.run_mode(tree, case, sha, mode, self.work/str(i), Path("prior"), "pin", {})
                    self.assertEqual(result["outcome"], expected)

    def test_compiler_and_unrelated_failures(self):
        case = m.CASES["goat-edit"]
        log = self.work/"build.log"
        log.write_text("error: missing imports")
        with self.assertRaises(ValueError):
            m.failure(self.btc, case, self.work, None, "lake")
        log.write_text(m.BUILD_ERROR)
        self.assertEqual(m.failure(self.btc, case, self.work, None, "lake")[0], "build_rejected")

    def test_denominators_and_asymmetric_failures(self):
        rows = dict(a=pair("detected","detected"), b=pair("detected","passed"),
                    c=pair("passed","passed"), d=pair("passed","passed","equivalent"),
                    e=pair("build_rejected","build_rejected","build-control"),
                    f=pair("detected","inconclusive"), g=dict(family="harmful", modes={}))
        result = m.summarize(rows)
        self.assertEqual((result["harmful"], result["denominator"]), (5, 3))
        self.assertEqual(result["detected"], dict(full=2, incremental=1))
        self.assertEqual(result["groups"]["full_only_detected"], ["b"])
        self.assertFalse(result["ok"])
        self.assertTrue(m.summarize({k:rows[k] for k in "ade"})["ok"])
        self.assertIsNone(m.summarize({"d":rows["d"]})["rates"]["full"])
        rows["d"]["modes"]["full"]["checks_sha256"] = "changed"
        self.assertEqual(m.classify(rows["d"]), "evidence_mismatch")


if __name__ == "__main__":
    unittest.main()
