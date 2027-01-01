import sys
import unittest
from tempfile import TemporaryDirectory
from pathlib import Path
from runner import timed, linear


class Results(unittest.TestCase):
    def test_status(self):
        for text, want in [('print(42/0)', 'error'), ('print("unknown")', 'error'),
                           ('import time\ntime.sleep(1)', 'timeout'),
                           ("""print('{"status":"unknown"}')""", 'unknown')]:
            self.assertEqual(timed([sys.executable, "-c", text], "", 0.25)["status"], want)

    def test_invalid_budget(self):
        with self.assertRaises(ValueError):
            linear({}, None, Path("."), timeout=0)

    def test_false_witness(self):
        case = dict(id="invalid", variables=["n"], expected="sat",
                    body="(set-logic QF_LIA)\n(declare-const n Int)\n(assert (= n 1))\n")
        with TemporaryDirectory() as tmp:
            results = linear(case, lambda task, witness: witness["n"] == 0, Path(tmp))
        self.assertEqual([(r["status"], r["ok"]) for r in results], [("sat", False)]*2)
        self.assertEqual(len({r["input_sha256"] for r in results}), 1)


if __name__ == "__main__":
    unittest.main()
