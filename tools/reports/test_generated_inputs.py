"""Offline controls for producer edges, command consumers and receipt invalidation."""
import copy
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tools.reports import generated_inputs as gen, units


class Dependencies(unittest.TestCase):
    def test_transitive(self):
        doc = dict(files=[dict(path="a",inputs=["x","b"]),dict(path="b",inputs=["a"])])
        self.assertEqual(gen.edges(doc)["x"], {"a","b"})

    def test_inventory_boundary(self):
        data = dict(unknown=[])
        self.assertEqual(gen.classify(data, None, ({}, {}, {})), {})
        self.assertTrue(data["unknown"])

    def test_shared_inputs(self):
        def side(rev):
            row = dict(path="out", inputs={"shared": rev})
            return dict(files=[row]), {"out":{"one", "two"}}, {"shared":{"out"}}
        data = dict(changes=[dict(path="shared", old_path=None)], unknown=[])
        labels = gen.classify(data, side("A"), side("B"))
        self.assertEqual(labels, {"shared": {"one","two"}})
        self.assertEqual(data["unknown"], [])
        self.assertEqual(data["generated"][0]["properties"], ["one","two"])

    def test_shared_metadata(self):
        a, b = (({"files":[], "toolchain":v}, {}, {}) for v in ("old", "new"))
        data = dict(changes=[], unknown=[])
        gen.classify(data, a, b)
        self.assertEqual(data["unknown"], ["shared generated metadata changed"])

    def test_checked_projection(self):
        doc = gen.current(ROOT)
        owners = {row["path"]:set() for row in doc["files"]}
        target = "Projects/Metis/ERC20/Generated.lean"
        owners[target].add("metis")
        original = copy.deepcopy(doc)
        row = next(row for row in doc["files"] if row["path"] == target)
        row["inputs"][row["generator"]] = "changed"
        self.assertEqual(gen.fingerprint(original, owners, "other"), gen.fingerprint(doc, owners, "other"))
        self.assertNotEqual(gen.fingerprint(original, owners, "metis"), gen.fingerprint(doc, owners, "metis"))
        doc["toolchain"]["lean"] = "changed"
        self.assertNotEqual(gen.fingerprint(original, owners, "other"), gen.fingerprint(doc, owners, "other"))

    def test_selected_evidence(self):
        _, rows = units.dependencies(ROOT, units.inventory(ROOT))
        goat = "Projects/BitVMNode/BitvmGc/Timelocks/src/main.rs"
        metis = "Projects/Metis/ERC20/extract.py"
        self.assertIn(goat, rows["Formal.gateway_paid_once"]["files"])
        self.assertIn(goat, rows["Goat/equivalence"]["files"])
        self.assertIn(metis, rows["Metis/equivalence"]["files"])
        for name in ("Margin/samples", "Formal.hyperliquid_margin_opening"):
            self.assertFalse({goat,metis}.intersection(rows[name]["files"]))

    def test_unknown_recipe(self):
        # No driver or model approval in an unrelated checkout.
        doc = {"files":[{"path":"Example.lean","inputs":{"example.rs":"x"}}]}
        keys = {"p":{"model":[],"hashes":{}, "profile":None, "declaration":"NotRegistered.lean",
                     "project":"test"}}
        owners, _ = gen.ownership(doc, keys, {}, b"")
        self.assertEqual(owners["example.rs"], {"p"})


if __name__ == "__main__":
    unittest.main()
