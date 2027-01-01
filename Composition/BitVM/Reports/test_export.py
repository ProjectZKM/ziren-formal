"""Offline consistency tests. These never require a live node or mutate a report."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

if __package__:
    from . import export
else:
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
    from Composition.BitVM.Reports import export


class GoatReport(unittest.TestCase):
    def setUp(self):
        self.regions = export.replay.load(export.REGIONS)

    def test_inventory(self):
        data = export.collect("1" * 40)
        self.assertEqual(len(list(export.sections(data["regions"]))), 29)
        self.assertEqual(len(data["properties"]), 12)
        self.assertEqual(len(data["models"]), 3)
        self.assertIsNone(data["scenarios"])
        self.assertIsNone(data["comparison"])
        self.assertIsNone(data["history"])
        for row in data["properties"]:
            line = (export.ROOT / row["path"]).read_text().splitlines()[row["line"] - 1]
            self.assertTrue(line.startswith("theorem " + row["name"] + " "))

    def test_guard_inventory(self):
        rows = export.coverage(self.regions)
        self.assertEqual(sum(r[k] > 0 for k in ("pass", "fail") for r in rows), 22)
        self.assertEqual(sum(r[k] + r["added" + k.title()] > 0
                             for k in ("pass", "fail") for r in rows), 30)
        self.assertEqual(sum(r["rejectionSetup"] == "synthetic" for r in rows), 1)
        with TemporaryDirectory() as tmp:
            file = Path(tmp) / "bad.tsv"
            text = export.COVERAGE.read_text()
            for broken in (text.replace("verified", "unrecognized", 1), text.rsplit("\n", 2)[0]):
                file.write_text(broken)
                with self.assertRaises(ValueError):
                    export.coverage(self.regions, file)

    def test_unverified_sample(self):
        self.regions["programs"][0]["regions"][0]["sample"]["validated"] = False
        with self.assertRaisesRegex(ValueError, "Unvalidated"):
            list(export.sections(self.regions))

    def test_scenario_complement(self):
        # A minimal empty specification leaves every reachable path uncovered.
        report = dict(schema_version=1, inputs=dict(encoding="file-bytes", depth=self.regions["depth"],
                      regions_sha256=export.digest(export.REGIONS)), scenarios=[], regions=[],
                      summary=dict.fromkeys(export.STATUS, 0))
        for (entry, index), row in export.sections(self.regions):
            status = "missing" if row["status"] == "witness" else row["status"]
            report["regions"].append(dict(entry=entry, index=index, reachability=row["status"],
                                     observed=dict(commit=row["commit"]), status=status,
                                     matches=[], conflicts=[], violations=[]))
            report["summary"][status] += 1
        self.assertEqual(export.scenario_rows(report, self.regions)["summary"]["missing"], 26)
        report["regions"][0]["status"] = "covered"
        with self.assertRaisesRegex(ValueError, "complement"):
            export.scenario_rows(report, self.regions)
        report["inputs"]["regions_sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "different catalog"):
            export.scenario_rows(report, self.regions)

    def test_diff(self):
        identity = dict(commit="a"*40, program_sha256="1"*64)
        row = dict(entry="initWithdraw", fixture="matching", pegin="none", withdrawal="none",
                   before={"success": False}, after={"success": True}, changed=["success"])
        sample = dict(base=identity, candidate={**identity, "commit": "b"*40}, compared=len(export.compare.CASES),
                      matrix_sha256=export.digest(export.compare.MATRIX), differences=1, cases=[row],
                      conditions=list(export.compare.summarize([row])))
        self.assertEqual(export.differences(sample)["conditions"][0]["effect"], "now accepted")
        for key, value in (("compared", 1), ("conditions", []), ("differences", 0)):
            with self.assertRaises(ValueError):
                export.differences({**sample, key: value})

    def test_replay_stops_and_preserves_integer_precision(self):
        trace = export.replay.profile()
        rows = [[1, 0, 0, 10**18 + 1, 0, 0, 0, 0] for _ in trace["calls"]]
        for observed, call in zip(rows, trace["calls"]):
            call["observed"] = observed.copy()
        with patch.object(export.replay, "expected", return_value=rows):
            trace["calls"][2]["observed"][3] += 1
            result = export.history(trace)
            self.assertEqual(result["result"], "Mismatch")
            self.assertEqual(len(result["calls"]), 3)
            self.assertEqual(result["calls"][-1]["expected"][3], "1000000000000000001")
            trace["binding"]["profile"] = "another deployment"
            result = export.history(trace)
            self.assertEqual(result["result"], "Unknown")
            self.assertFalse(result["calls"])

    def test_project_evidence_and_hashes(self):
        source = export.BITVM / "Scenarios/report.json"
        data = export.collect("c" * 40, scenarios=source)
        self.assertNotIn("label", data)
        self.assertNotIn("revision", data)
        self.assertEqual(data["scenarios"], export.replay.load(source))
        self.assertEqual(data["hashes"], {
            "coverage": export.digest(export.COVERAGE),
            "regions": export.digest(export.REGIONS),
            "claims": export.digest(export.ROOT / "STATUS.md"),
            "scenarios": export.digest(source),
        })
        self.assertEqual(json.loads(json.dumps(data, allow_nan=False)), data)
        with self.assertRaisesRegex(ValueError, "revision"):
            export.collect("unbound")

    def test_transition_witnesses(self):
        graph = export.collect("9" * 40)["topology"]
        self.assertEqual(graph["selected"], 4)
        self.assertEqual([n["name"] for n in graph["nodes"]],
                         ["Initial", "Pending", "Withdrawable", "Graph posted",
                          "Initialized", "Canceled", "Processing"])
        self.assertEqual([(e["a"], e["b"], e["label"]) for e in graph["edges"]], [
            (0, 1, "Request"), (1, 1, "Answer"), (1, 2, "Post data"), (2, 3, "Post graph"),
            (3, 4, "Initialize"), (5, 4, "Retry"), (4, 5, "Cancel"), (4, 6, "Proceed"), (0, 0, "Unlock"),
        ])
        rows = list(export.sections(self.regions))
        witnessed = [i for i, (_, r) in enumerate(rows) if r["commit"] and "sample" in r]
        self.assertEqual([e["i"] for e in graph["edges"]], witnessed)
        for edge in graph["edges"]:
            (entry, _), _ = rows[edge["i"]]
            self.assertEqual(edge["name"], entry)

    def test_layouts_are_data(self):
        graph = export.topology(export.sections(self.regions))
        self.assertNotIn("<", json.dumps(graph))
        for layout in ("wide", "compact"):
            _, _, width, height = map(int, graph["viewBox"][layout].split())
            for node in graph["nodes"]:
                x, y = node[layout]
                self.assertTrue(node["width"] / 2 <= x <= width - node["width"] / 2)
                self.assertTrue(19 <= y <= height - 19)
            for e in graph["edges"]:
                line = e[layout]
                self.assertRegex(line["d"], r"^M[0-9. cQHV-]+$")
                self.assertTrue(0 <= line["x"] <= width)
                self.assertTrue(0 <= line["y"] <= height)
        self.assertEqual(graph["edges"][0]["wide"]["d"], "M100 78 H137.5")
        self.assertEqual(graph["edges"][0]["compact"]["d"], "M126 66 H205")

    def test_partial_search(self):
        # Preserve the flat region index even when earlier witnesses are unavailable.
        rows = list(export.sections(self.regions))
        for _, row in rows[:-1]:
            if row["status"] == "witness":
                row["status"] = "unknown"
                del row["sample"]
        fewer = export.topology(export.sections(self.regions))
        self.assertEqual(fewer["selected"], 0)
        self.assertEqual([e["i"] for e in fewer["edges"]], [len(rows) - 1])
        rows[-1][1]["status"] = "unknown"
        del rows[-1][1]["sample"]
        empty = export.topology(export.sections(self.regions))
        self.assertIsNone(empty["selected"])
        self.assertFalse(empty["edges"])

    def test_non_boolean_commit(self):
        self.regions["programs"][0]["regions"][1]["commit"] = "false"
        with self.assertRaisesRegex(ValueError, "commit indicator"):
            export.topology(export.sections(self.regions))

    def test_unmapped_snapshot(self):
        sample = self.regions["programs"][0]["regions"][1]["sample"]
        sample["after"]["withdraw"][0] = "WithdrawStatus.other"
        with self.assertRaisesRegex(ValueError, "Unmapped withdrawal"):
            export.topology(export.sections(self.regions))
        del sample["after"]["withdraw"]
        with self.assertRaisesRegex(ValueError, "Invalid Gateway snapshot"):
            export.topology(export.sections(self.regions))


if __name__ == "__main__":
    unittest.main()
