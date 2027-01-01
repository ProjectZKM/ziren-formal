"""Offline controls for the pinned history sample. No RPC or Foundry process."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import review
from build import runtime


class History(unittest.TestCase):
    def setUp(self):
        self.data = review.pinned(review.HERE / "snapshot.json", review.PIN)

    def test_separate_outcomes(self):
        report = review.review(self.data)
        self.assertEqual(report["bitvm"]["deployment"], "Unknown")
        self.assertEqual(report["bitvm"]["principal"], "Unknown")
        self.assertEqual(report["native_5030"], dict(
            status="Matched", gross_sats=52000, delivered_sats=51643, miner_sats=305,
            treasury_sats=52, gas_wei=17055098302))

    def reject(self, field, value, reason):
        fixture = deepcopy(self.data)
        cursor = fixture
        for key in field[:-1]:
            cursor = cursor[key]
        cursor[field[-1]] = value
        with self.subTest(field=field), self.assertRaisesRegex(ValueError, reason):
            review.review(fixture)

    def test_scope(self):
        self.reject(["chain"], 31337, "scope")
        self.reject(["end"], 18022497, "scope")
        self.reject(["block"], "0x00", "scope")
        self.reject(["templates"], "0"*64, "inputs")
        self.reject(["events", "topics"], self.data["events"]["topics"][1:], "topic coverage")
        self.reject(["events", "logs"], None, "incomplete event result")
        self.reject(["events", "logs"], self.data["controls"], "changed")
        self.reject(["controls"], [], "missing control")

    def test_runtime(self):
        self.reject(["native_runtime", "address"], "0x" + "11"*20, "native runtime")
        for slot in ("beacon", "implementation"):
            self.reject(["native_runtime", "slots", slot], "0x" + "00"*31 + "01", "proxy slot")
        self.reject(["native_runtime", "sha256"], "0"*64, "native runtime")
        self.reject(["native_runtime", "size"], 903, "native runtime")

    def test_receipts(self):
        self.reject(["native", "withdraw", "price"], "0x0", "gas")
        self.reject(["native", "paid", "transaction", "input"], "0x", "transaction")
        self.reject(["native", "paid", "logs", 0, "data"], "0x", "foundation credit")
        self.reject(["native", "paid", "logs", 0, "removed"], True, "log identity")
        self.reject(["native", "paid", "transactions"], [], "status")
        self.reject(["native", "paid", "status"], "0x0", "status")
        self.reject(["controls", 1, "transactionHash"], "0x00", "query and receipt")

    def test_bitcoin(self):
        self.reject(["bitcoin", "prev", 2], 27046953, "prevout")
        self.reject(["bitcoin", "input", 1], 0, "prevout")
        self.reject(["bitcoin", "outputs", 0, "value"], 51644, "outputs")
        self.reject(["bitcoin", "outputs", 0, "scriptpubkey"], "", "outputs")
        self.reject(["bitcoin", "fee"], 306, "fee")
        self.reject(["bitcoin", "txid"], "00"*32, "txid")
        self.reject(["bitcoin", "status", "confirmed"], False, "status")

    def test_template_substitutions_are_local(self):
        record = dict(object="0x12345678", linkReferences={"a": {"b": [{"start": 1, "length": 1}]}},
                      immutableReferences={"42": [{"start": 2, "length": 1}]})
        original = runtime(record)
        self.assertEqual(runtime(dict(record, object="0x12abcd78")), original)
        self.assertNotEqual(runtime(dict(record, object="0x12abcd79")), original)
        with self.assertRaisesRegex(ValueError, "out-of-bounds"):
            runtime(dict(record, object="0x12"))


if __name__ == "__main__":
    unittest.main()
