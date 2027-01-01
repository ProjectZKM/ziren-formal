"""Regression controls for the two dynamic disagreement queries."""
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from subprocess import CalledProcessError
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from verify import INPUTS, QUERIES, decode, verify


class QueryBinding(unittest.TestCase):
    def test_both_disagreements(self):
        for name in QUERIES:
            with self.subTest(name=name):
                raw = (INPUTS / name / "equivalence/query.smt2").read_bytes()
                prop = decode(name, raw)
                self.assertIn("((¬ (q_initialFrame ↔ q_opening)) ∨ (¬ (q_transition ↔ q_expected))) →", prop)

    def test_changed_input(self):
        for name in QUERIES:
            raw = (INPUTS / name / "equivalence/query.smt2").read_bytes()
            for before, after in [(b"(xor initialFrame opening)", b"(xor opening opening)"),
                                  (b"(= postOk 1)", b"(= postOk 0)"),
                                  (b"(= preTick postTick)", b"(= preTick 0)")]:
                with self.subTest(name=name, field=before):
                    changed = raw.replace(before, after, 1)
                    self.assertNotEqual(raw, changed)
                    with self.assertRaisesRegex(ValueError, "query bytes changed"):
                        decode(name, changed)

    def test_wrong_outcomes_break_both_proofs(self):
        # Exercise the theorem bodies even if changed bytes were newly approved.
        # The test uses private copies of the queries and the digest inventory.
        with TemporaryDirectory() as tmp, patch.dict(QUERIES):
            for name, (arity, _) in QUERIES.items():
                relative = Path(name) / "equivalence/query.smt2"
                raw = (INPUTS / relative).read_bytes()
                changed = raw.replace(b"(= postOk 1)", b"(= postOk 0)", 1)
                self.assertNotEqual(raw, changed)
                dest = Path(tmp) / relative
                dest.parent.mkdir(parents=True)
                dest.write_bytes(changed)
                QUERIES[name] = (arity, sha256(changed).hexdigest())
            log = StringIO()
            with redirect_stdout(log), self.assertRaises(CalledProcessError) as failure:
                verify(Path(tmp))
            self.assertEqual(failure.exception.cmd[-1], "Proofs.lean")
            self.assertEqual(log.getvalue().count("error: unsolved goals"), 2)


if __name__ == "__main__":
    unittest.main()
