"""Regression controls on a freshly exported model report."""
from copy import deepcopy
import json
import unittest

if __package__:
    from . import verify
else:
    import verify


class Settlement(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads((verify.ROOT / ".work/metis-settlement.json").read_text())

    def test_complete_orders(self):
        rows = self.data["traces"]
        with self.assertRaisesRegex(ValueError, "Missing or repeated"):
            verify.validate(rows[1:] + [rows[1]], self.data["amount"])

    def test_opening(self):
        rows = deepcopy(self.data["traces"])
        first = next(row for row in rows if row["actions"][0] == "refund")
        first["frames"][0]["refund_verified"] = True
        with self.assertRaisesRegex(ValueError, "Wrong opening"):
            verify.validate(rows, self.data["amount"])

    def test_retry(self):
        rows = deepcopy(self.data["traces"])
        pending = next(row for row in rows if row["frames"][-1]["outstanding"])
        self.assertEqual([r["ok"] for r in pending["retries"]], [True, False])
        pending["retries"][1]["ok"] = True
        with self.assertRaisesRegex(ValueError, "Unexpected successful skip"):
            verify.validate(rows, self.data["amount"])

    def test_readings(self):
        row = deepcopy(self.data["traces"][0])
        ref = row["expected"]
        observed = [ref["send"]] + ref["frames"] + ref["retries"]
        verify.compare(row, observed, self.data["amount"])
        # Deliberately change the cached prediction too. Comparison must derive
        # its expectations afresh from the projected principal effects.
        for key in verify.FIELDS:
            observed[3][key] += 1
            with self.assertRaisesRegex(ValueError, "step 3"):
                verify.compare(row, observed, self.data["amount"])
            observed[3][key] -= 1
        with self.assertRaises(ValueError):
            verify.compare(row, observed[:-1], self.data["amount"])

    def test_model_scope(self):
        self.assertTrue(all("native" not in r for r in self.data["traces"]))
        for name in ("balances", "contracts"):
            self.assertEqual(self.data["evidence"][name]["status"], "unverified")


if __name__ == "__main__":
    unittest.main()
