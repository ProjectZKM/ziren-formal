"""Offline regressions for the pinned native bridge observations."""
from copy import deepcopy
import json
import unittest

from reconcile import HERE, reconcile

SAMPLE = json.loads((HERE / "batch.json").read_text())


class Accounting(unittest.TestCase):
    def setUp(self):
        self.data = deepcopy(SAMPLE)
        self.request, self.payment = self.data["events"][:2]

    def reject(self, reason):
        with self.assertRaisesRegex(ValueError, reason):
            reconcile(self.data)

    def test_observed(self):
        rows, amounts = reconcile(self.data)
        self.assertEqual(len(rows), 120)
        self.assertEqual(amounts, dict(grossWei=7491242867617162318,
                         receivedSats=748343985, minerSats=31137, taxWei=7491647617162318,
                         gasWei=7821764139938, unpairedWei=1540000000000000,
                         matched=120, batches=113))

    def test_duplicate(self):
        self.data["events"].append(self.request)
        self.reject("duplicate")

    def test_missing(self):
        self.data["events"].pop()
        self.reject("coverage")

    def test_cross_link(self):
        self.payment["call"] = self.data["events"][3]["call"]
        self.reject("settlement event")

    def test_recipient(self):
        for b in self.data["bitcoin"]:
            for output in b["outputs"]:
                output[1] = "different"
        self.reject("BTC delivery")

    def test_unmatched_bitcoin(self):
        self.data["bitcoin"].pop()
        self.reject("outpoint")

    def test_fee_once_per_batch(self):
        # Keep the input/output equation balanced while changing the fee.
        b = self.data["bitcoin"][0]
        b["fee"] += 1
        b["inputs"][0] += 1
        self.reject("batch miner fee")

    def test_vin(self):
        self.data["bitcoin"][0]["inputs"][0] += 1
        self.reject("Bitcoin accounting")

    def test_debit(self):
        self.request["debit"][1] += 1
        self.reject("payer debit")

    def test_rate(self):
        self.request["params"][1] += 1
        self.reject("tax and rounding")

    def test_release(self):
        self.payment["release"][1] += 1
        self.reject("custody release")

    def test_block(self):
        self.payment["bridge"][1] += 1
        self.reject("custody per block")

    def test_treasury(self):
        self.payment["treasury"][1] -= 1
        self.reject("treasury credit")

    def test_noncanonical_binding(self):
        w = next(r for r in self.data["events"] if r["id"] == 4932 and not r["paid"])
        w["call"] = w["call"][:-1] + "0"
        self.reject("4932 layout")


if __name__ == "__main__":
    unittest.main()
