"""Exercise the property catalog against real declarations and isolated changes."""
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tools.reports import properties


def stage(root: Path):
    """Copy only the catalog's tracked files and project manifests."""
    files = {p for prop in properties.load(ROOT).values() for p in prop["hashes"]}
    files.update(str(p.relative_to(ROOT)) for p in (ROOT / "registry").glob("*.json"))
    for name in files:
        dest = root / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / name, dest)


class Properties(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        stage(self.root)
        self.goat = self.root / "registry/properties/goat.json"

    def test_inventory(self):
        rows = properties.load(self.root)
        expected = {
            "goat-settlement": "Goat", "goat-principal": None,
            "metis-settlement": "Metis", "metis-principal": None,
            "hyperliquid-funding": "Funding", "hyperliquid-margin": "Margin",
            "hyperliquid-liquidation": "Liquidation",
        }
        self.assertEqual({key: rows[key]["profile"] for key in expected}, expected)
        for key in expected:
            self.assertEqual(len(rows[key]["fingerprint"]), 64)
            self.assertTrue(all(d["line"] > 0 for d in rows[key]["claim_details"]))
            self.assertNotIn("status", rows[key])
        self.assertTrue(rows["goat-settlement"]["claim_details"][0]["registered"])
        self.assertIn("GOATNetwork/bitvm-node", rows["goat-principal"]["sources"])

    def test_principal_aliases(self):
        catalog = properties.load(self.root)
        for project in ("goat", "metis"):
            prop = properties.resolve(catalog, project+".principal_conservation")
            self.assertEqual(prop["id"], project+"-principal")
            self.assertTrue(prop["sources"] and prop["claim_details"])
        with self.assertRaises(ValueError):
            properties.resolve(catalog, "hyperliquid.principal_conservation")

    def test_fingerprints(self):
        def digest():
            return properties.load(self.root)["goat-settlement"]["fingerprint"]
        prior = digest()
        for name in ("Composition/BitVM/Transitions/rules.json", "Claims/Gateway.lean"):
            with (self.root / name).open("a") as stream:
                stream.write("\n")
            current = digest()
            self.assertNotEqual(prior, current)
            prior = current
        source = self.root / "sources.json"
        pins = json.loads(source.read_text())
        pins["GOATNetwork/bitvm-L2-contracts"]["rev"] = "f" * 40
        source.write_text(json.dumps(pins))
        self.assertNotEqual(prior, digest())

    def test_missing_or_changed_claim(self):
        for name in ("claims.toml", "tests/Audit.lean", "Claims/Gateway.lean"):
            path = self.root/name
            original = path.read_text()
            path.write_text(original.replace("gateway_paid_once", "renamed"))
            with self.subTest(name=name), self.assertRaises(ValueError):
                properties.load(self.root)
            path.write_text(original)

    def test_invalid_declarations(self):
        original = self.goat.read_text()
        for changes in [{"aliases": ["metis.principal_conservation"]}, {"aliases": ["goat.principal_conservation"]},
                        {"id": "goat-principal"}, {"profile": "Funding"}, {"component": "metis-erc20"},
                        {"model": ["../claims.toml"]}, {"model": ["missing.lean"]},
                        {"claims": ["Formal.metis_principal_prefix"]}, {"locations": {}},
                        {"audit": "Composition/Metis/Principal/check.py"}]:
            doc = json.loads(original)
            doc["properties"][0].update(changes)
            self.goat.write_text(json.dumps(doc))
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                properties.load(self.root)


if __name__ == "__main__":
    unittest.main()
