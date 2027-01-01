from copy import deepcopy
from pathlib import Path
import tempfile
import unittest

import contract as c

ROOT = Path(__file__).resolve().parents[2]
REV = "1"*40


class Contract(unittest.TestCase):
    def setUp(self):
        self.projects, self.components = c.discover(ROOT/"registry", c.read(ROOT/"sources.json"))
        self.project = self.projects["metis"]
        self.report = dict(schema_version=1, project="metis", revision=REV,
                           sources=c.pins(self.project, self.components),
                           evidence=dict(properties=c.evidence("available", "registry", "Claims.", {"count": 2})))

    def resolve(self, report):
        return c.resolve(self.project, self.components, REV, report)["evidence"]["properties"]

    def test_inventory(self):
        self.assertTrue({"goat", "metis", "ziren", "fleet", "bitcoin-stark", "plonky3", "hyperliquid"} <= self.projects.keys())
        paths = {Path(item["path"]) for item in self.components.values()}
        for path in paths:
            self.assertTrue((ROOT/path).is_dir(), path)
        roots = {d.relative_to(ROOT) for d in (ROOT/"Projects").iterdir() if d.is_dir() and d.name[0].isupper()}
        self.assertEqual({Path(*path.parts[:2]) for path in paths if path.parts[0] == "Projects"}, roots)
        required = {k for k,v in c.read(ROOT/"sources.json").items() if "rev" in v}
        self.assertLessEqual(required, {repo for item in self.components.values() for repo in item["sources"]})

    def test_shared_components_and_revisions(self):
        sources = self.report["sources"]
        self.assertNotEqual(sources["metis-checkpoint"]["ProjectZKM/Ziren"],
                            sources["ziren-zkm-prover"]["ProjectZKM/Ziren"])
        self.assertEqual(self.resolve(self.report)["data"], {"count": 2})

    def test_invalid_manifest(self):
        for changes in (dict(uses=["missing"]), dict(uses=["metis-layout"]), dict(schema_version=True),
                        dict(capabilities=["properties"]*2), dict(id="x/y")):
            with self.assertRaises(ValueError):
                c.index([dict(self.project, **changes)])
        for projects in ([self.project]*2, [self.project, dict(self.project, id="copy")]):
            with self.assertRaisesRegex(ValueError, "Duplicate"):
                c.index(projects)

    def test_invalid_report(self):
        for changes in (dict(project="fleet"), dict(unknown=True), dict(schema_version=2), dict(revision="main"),
                        dict(evidence={"extra": self.report["evidence"]["properties"]})):
            with self.assertRaises(ValueError):
                self.resolve(dict(self.report, **changes))
        for status, data in (("new", {}), ("passed", None), ("failed", {}), ("unverified", {"count": 1})):
            with self.assertRaises(ValueError):
                self.resolve(dict(self.report, evidence={"properties": c.evidence(status, "test", "Bad.", data)}))

    def test_stale_identity(self):
        for field in ("revision", "sources"):
            old = deepcopy(self.report)
            if field == "sources":
                old["sources"]["metis-checkpoint"]["ProjectZKM/Ziren"] = "2"*40
            else:
                old["revision"] = "3"*40
            result = self.resolve(old)
            self.assertEqual(result["status"], "stale")
            self.assertIsNone(result["data"])

    def test_no_report_and_distinct_states(self):
        self.assertEqual(self.resolve(None)["status"], "unverified")
        for status in c.STATES:
            data = {"case": 1} if status in {"available", "passed", "failed"} else None
            report = dict(self.report, evidence=dict(properties=c.evidence(status, "test", "Sample.", data)))
            self.assertEqual(self.resolve(report)["status"], status)

    def test_duplicate_json_key(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/"report.json"
            path.write_text('{"id":"a","id":"b"}')
            with self.assertRaisesRegex(ValueError, "Duplicate JSON"):
                c.read(path)


if __name__ == "__main__":
    unittest.main()
