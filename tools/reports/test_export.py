"""End-to-end discovery, data ownership and byte-independent report reassembly."""
import argparse
from copy import deepcopy
from pathlib import Path
import re
from tempfile import TemporaryDirectory
import tomllib
import unittest
from unittest.mock import patch

import export as e
from tools.reports import contract as c

REV = "a"*40


def registered(key):
    """The claims of claims.toml that the selected files of a project declare."""
    claims = tomllib.loads((e.ROOT/"claims.toml").read_text())["claims"]
    names = set()
    for group in c.read(e.REGISTRY/f"exporters/{key}.json"):
        names |= set(re.findall(r"\b(?:theorem|alias) (\w+)", (e.ROOT/f"Claims/{group}.lean").read_text()))
    return sum(f"Formal.{name}" in claims for name in names)


class Export(unittest.TestCase):
    def setUp(self):
        self.temp = TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.registry = Path(self.temp.name)/"registry"
        self.registry.mkdir()
        self.pins = c.read(e.ROOT/"sources.json")
        for key in ("fleet", "metis", "ziren", "goat"):
            path = e.REGISTRY/f"{key}.json"
            (self.registry/path.name).write_bytes(path.read_bytes())

    def test_fifth_project(self):
        old = e.assemble(self.registry, self.pins, REV, {})
        for key, p in old["projects"].items():
            self.assertTrue(all(item["status"] == "unverified" for item in p["evidence"].values()))
        fifth = dict(schema_version=1, id="lab", label="Test laboratory", scope="Smoke tests.",
                     command="make test", limits="Synthetic.", uses=[], capabilities=["unit-tests"],
                     components=[dict(id="lab-engine", label="Engine", path="example",
                                      sources={"owner/source": "b"*40})])
        e.write(self.registry/"lab.json", fifth)
        report = dict(schema_version=1, project="lab", revision=REV,
                      sources={"lab-engine": {"owner/source": "b"*40}},
                      evidence={"unit-tests": c.evidence("passed", "runner", "Run 1.", {"cases": 13})})
        folder = self.registry/"reports"
        e.write(folder/"custom.json", report)
        bundle = e.assemble(self.registry, self.pins, REV, e.load_reports(folder))
        self.assertEqual(len(bundle["projects"]), 5)
        self.assertEqual(bundle["projects"]["lab"]["evidence"], report["evidence"])
        for key, p in old["projects"].items():
            self.assertEqual(bundle["projects"][key], p)
        e.write(folder/"dup.json", report)
        with self.assertRaisesRegex(ValueError, "Duplicate report"):
            e.load_reports(folder)

    def test_real_reports(self):
        parser = argparse.ArgumentParser()
        plugins = dict(e.adapters(parser))
        reports = e.generate(REV, plugins, parser.parse_args([]))
        bundle = e.assemble(e.REGISTRY, self.pins, REV, reports)
        for key, size in (("goat", 12), ("metis", 2), ("ziren", registered("ziren")), ("fleet", 7),
                          ("bitcoin-stark", 32), ("plonky3", 1)):
            project = bundle["projects"][key]
            items = project["evidence"]["properties"]["data"]["items"]
            self.assertEqual(len(items), size)
            for row in items:
                source = (e.ROOT/row["path"]).read_text().splitlines()
                self.assertIn(row["name"], source[row["line"] - 1])
                self.assertNotIn("sorryAx", row.get("axioms", ""))
            if key != "goat":
                self.assertEqual(set(project["evidence"]), {"properties"})
        folder = self.registry/"reports"
        for key, report in reports.items():
            e.write(folder/f"{key}.json", report)
        self.assertEqual(bundle, e.assemble(e.REGISTRY, self.pins, REV, e.load_reports(folder)))

    def test_duplicate_assignment(self):
        from tools.reports import inventory
        fixture = inventory.collect({"Encoding": []})
        with patch.object(inventory, "collect", return_value=deepcopy(fixture)):
            with self.assertRaisesRegex(ValueError, "Duplicate assignment"):
                e.generate(REV, {}, argparse.Namespace())

    def test_unknown_project(self):
        with self.assertRaisesRegex(ValueError, "Unknown projects"):
            e.assemble(self.registry, self.pins, REV, {"extra": {}})


if __name__ == "__main__":
    unittest.main()
