"""Offline consistency tests. These never require a live node or mutate a report."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import build


class Dashboard(unittest.TestCase):
    def setUp(self):
        self.regions = build.replay.load(build.REGIONS)

    def test_inventory(self):
        data = build.snapshot("1" * 40)["projects"]["goat"]
        self.assertEqual(len(list(build.sections(data["regions"]))), 29)
        self.assertEqual(len(data["properties"]), 12)
        self.assertEqual(len(data["models"]), 3)
        self.assertIsNone(data["scenarios"])
        self.assertIsNone(data["comparison"])
        self.assertIsNone(data["history"])
        for row in data["properties"]:
            line = (build.ROOT / row["path"]).read_text().splitlines()[row["line"] - 1]
            self.assertTrue(line.startswith("theorem " + row["name"] + " "))

    def test_project_isolation(self):
        projects = build.snapshot("a"*40)["projects"]
        self.assertEqual(list(projects), ["goat", "metis", "ziren", "fleet"])
        for key, size in (("metis", 2), ("ziren", 98), ("fleet", 7)):
            report = projects[key]
            self.assertIsNone(report["runs"])
            self.assertFalse(set(report) & {"regions", "coverage", "history", "scenarios", "comparison"})
            self.assertEqual(len(report["properties"]), size)
            self.assertNotIn("Composition/BitVM", json.dumps(report))
            for row in report["properties"]:
                source = (build.ROOT / row["path"]).read_text().splitlines()
                self.assertIn(row["name"], source[row["line"] - 1])
                self.assertNotIn("sorryAx", row["axioms"])

    def test_duplicate_assignment(self):
        with patch.dict(build.PORTFOLIO, {"extra": build.PORTFOLIO["fleet"]}):
            with self.assertRaisesRegex(ValueError, "Duplicate assignment"):
                build.snapshot("b"*40)

    def test_guard_inventory(self):
        rows = build.coverage(self.regions)
        self.assertEqual(sum(r[k] > 0 for k in ("pass", "fail") for r in rows), 22)
        self.assertEqual(sum(r[k] + r["added" + k.title()] > 0
                             for k in ("pass", "fail") for r in rows), 30)
        self.assertEqual(sum(r["rejectionSetup"] == "synthetic" for r in rows), 1)
        with TemporaryDirectory() as tmp:
            file = Path(tmp) / "bad.tsv"
            text = build.COVERAGE.read_text()
            for broken in (text.replace("verified", "unrecognized", 1), text.rsplit("\n", 2)[0]):
                file.write_text(broken)
                with self.assertRaises(ValueError):
                    build.coverage(self.regions, file)

    def test_unverified_sample(self):
        self.regions["programs"][0]["regions"][0]["sample"]["validated"] = False
        with self.assertRaisesRegex(ValueError, "Unvalidated"):
            list(build.sections(self.regions))

    def test_scenario_complement(self):
        # A minimal empty specification leaves every reachable path uncovered.
        report = dict(schema_version=1, inputs=dict(encoding="file-bytes", depth=self.regions["depth"],
                      regions_sha256=build.digest(build.REGIONS)), scenarios=[], regions=[],
                      summary=dict.fromkeys(build.STATUS, 0))
        for (entry, index), row in build.sections(self.regions):
            status = "missing" if row["status"] == "witness" else row["status"]
            report["regions"].append(dict(entry=entry, index=index, reachability=row["status"],
                                     observed=dict(commit=row["commit"]), status=status,
                                     matches=[], conflicts=[], violations=[]))
            report["summary"][status] += 1
        self.assertEqual(build.scenario_rows(report, self.regions)["summary"]["missing"], 26)
        report["regions"][0]["status"] = "covered"
        with self.assertRaisesRegex(ValueError, "complement"):
            build.scenario_rows(report, self.regions)
        report["inputs"]["regions_sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "different catalog"):
            build.scenario_rows(report, self.regions)

    def test_diff(self):
        identity = dict(commit="a"*40, program_sha256="1"*64)
        row = dict(entry="initWithdraw", fixture="matching", pegin="none", withdrawal="none",
                   before={"success": False}, after={"success": True}, changed=["success"])
        sample = dict(base=identity, candidate={**identity, "commit": "b"*40}, compared=len(build.compare.CASES),
                      matrix_sha256=build.digest(build.compare.MATRIX), differences=1, cases=[row],
                      conditions=list(build.compare.summarize([row])))
        self.assertEqual(build.differences(sample)["conditions"][0]["effect"], "now accepted")
        for key, value in (("compared", 1), ("conditions", []), ("differences", 0)):
            with self.assertRaises(ValueError):
                build.differences({**sample, key: value})

    def test_replay_stops_and_preserves_integer_precision(self):
        trace = build.replay.profile()
        rows = [[1, 0, 0, 10**18 + 1, 0, 0, 0, 0] for _ in trace["calls"]]
        for observed, call in zip(rows, trace["calls"]):
            call["observed"] = observed.copy()
        with patch.object(build.replay, "expected", return_value=rows):
            trace["calls"][2]["observed"][3] += 1
            result = build.history(trace)
            self.assertEqual(result["result"], "Mismatch")
            self.assertEqual(len(result["calls"]), 3)
            self.assertEqual(result["calls"][-1]["expected"][3], "1000000000000000001")
            trace["binding"]["profile"] = "another deployment"
            result = build.history(trace)
            self.assertEqual(result["result"], "Unknown")
            self.assertFalse(result["calls"])

    def test_html_embedding(self):
        text = "</script><script>window.untrusted=true</script>"
        html = build.render({"example": text})
        self.assertNotIn(text, html)
        payload = html.split('id="report">')[1].split("</script>")[0]
        self.assertEqual(json.loads(payload)["example"], text)
        self.assertNotIn("/* DATA */", html)


if __name__ == "__main__":
    unittest.main()
