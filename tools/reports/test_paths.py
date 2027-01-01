"""Reverse dependency queries on the checked-in project catalog."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tools.reports import paths, properties


class PathTrace(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.catalog = properties.load(ROOT)

    def test_shared_gateway_source(self):
        rows = paths.trace(self.catalog, "source", "GOATNetwork/bitvm-L2-contracts:src/Gateway.sol#L358")
        self.assertEqual([r["property"] for r in rows], ["goat-principal", "goat-settlement"])
        for row in rows:
            self.assertEqual(row["revision"], "3fff0bc2aa2bf791a91fca0a3c4f0a695eee0a24")
            self.assertEqual(row["repository"], "GOATNetwork/bitvm-L2-contracts")
            self.assertEqual(row["file"], "src/Gateway.sol")
            self.assertIn("File-wide", row["reason"])
            self.assertNotIn("status", row)

    def test_inclusive_lines(self):
        name = "crates/goat/src/transactions/take1.rs"
        for suffix in ["", "#L85", "#L106", "#L1-L85", "#L88-L89", "#L106-L120"]:
            with self.subTest(suffix=suffix):
                hit, = paths.trace(self.catalog, "source", name + suffix)
                self.assertEqual(hit["property"], "goat-principal")
                self.assertEqual(hit["path"], name + "#L85-L106")
        for suffix in ["#L84", "#L107", "#L107-L110", "#L1-L14"]:
            self.assertEqual(paths.trace(self.catalog, "source", name + suffix), [])

    def test_many_to_many_and_version(self):
        name = "spec/protocol/bridge.json"
        rows = paths.trace(self.catalog, "source", name)
        self.assertEqual({(r["property"], r["repository"]) for r in rows},
                         {(p, repo) for p in ("metis-principal", "metis-settlement")
                          for repo in ("metisl2/metis", "felicityin/metis")})
        self.assertEqual(len(rows), 4)
        rev = self.catalog["metis-principal"]["sources"]["metisl2/metis"]
        hits = paths.trace(self.catalog, "source", f"metisl2/metis@{rev}:{name}")
        self.assertEqual(len(hits), 2)
        self.assertTrue(all(r["revision"] == rev for r in hits))
        self.assertFalse(paths.trace(self.catalog, "source", f"felicityin/metis@{rev}:{name}"))
        self.assertFalse(paths.trace(self.catalog, "source", "metisl2/metis:bridge.json"))

    def test_model_identity(self):
        name = "Projects/Hyperliquid/Rules/Model.lean"
        rows = paths.trace(self.catalog, "model", "./" + name + "#L10")
        self.assertEqual({r["property"] for r in rows}, {"hyperliquid-margin", "hyperliquid-liquidation"})
        for row in rows:
            self.assertEqual(row["repository"], "ProjectZKM/ziren-formal")
            self.assertIsNone(row["revision"])
            self.assertEqual(row["sha256"], self.catalog[row["property"]]["hashes"][name])
        self.assertFalse(paths.trace(self.catalog, "source", name))
        self.assertFalse(paths.trace(self.catalog, "model", "src/Gateway.sol"))
        source = paths.trace(self.catalog, "source", "hyperliquid/info.py")
        self.assertEqual({r["property"] for r in source},
                         {"hyperliquid-funding", "hyperliquid-margin", "hyperliquid-liquidation"})

    def test_separate_ranges_in_one_file(self):
        c = deepcopy(self.catalog)
        repo = "GOATNetwork/bitvm-node"
        name = "crates/goat/src/transactions/take1.rs"
        c["goat-principal"]["locations"][repo].append(name + "#L200")
        self.assertEqual(len(paths.trace(c, "source", name)), 2)
        row, = paths.trace(c, "source", name + "#L199-L201")
        self.assertEqual(row["path"], name + "#L200")

    def test_reject_invalid_selectors(self):
        for value in ("", "/src", "../src", "src/./file", "a//b", "x#L0", "x#L1-L0",
                      "x#L3-L2", "x#L1x", "https://host/p", "owner:p", "r/p@bad:x",
                      "r/p:../x", "r/p:", "r/p::x", "src\\file"):
            with self.subTest(value=value), self.assertRaises(ValueError):
                paths.trace(self.catalog, "source", value)
        with self.assertRaises(ValueError):
            paths.trace(self.catalog, "model", "metisl2/metis:spec/protocol/bridge.json")
        with self.assertRaises(ValueError):
            paths.trace(self.catalog, "theorem", "x")


if __name__ == "__main__":
    unittest.main()
