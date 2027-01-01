"""Run the project CLI as a user would against a temporary, offline evidence archive."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tools.reports.test_evidence import REV, fixture, write


class ProjectCLI(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.report = fixture(self.root)
        self.path = self.root/".work/verification/report.json"
        self.entries = {entry["id"]: entry for entry in self.report["entries"]}
        write(self.path, self.report)

    def call(self, *args, code=0, as_json=True):
        argv = [ROOT/"zf", "--root", self.root, *args]
        if as_json:
            argv.append("--json")
        result = subprocess.run(argv, cwd=self.root, text=True, capture_output=True,
                                env={"PATH": str(Path(sys.executable).parent), "SHA": REV})
        self.assertEqual(result.returncode, code, f"{args} {result.stderr} {result.stdout[:300]}")
        return json.loads(result.stdout) if as_json and code == 0 else result.stdout

    def test_projects_and_selection(self):
        projects = {item["id"] for item in self.call("projects")["projects"]}
        self.assertLessEqual({"goat", "metis", "hyperliquid"}, projects)
        for project, expected in [("goat", 2), ("metis", 2), ("hyperliquid", 3)]:
            rows = self.call("properties", "--project", project)["properties"]
            self.assertEqual(len(rows), expected)
            self.assertTrue(all(p["project"] == project for p in rows))

    def test_project_aliases_do_not_promote_claims(self):
        del self.report["claims"]
        write(self.path, self.report)
        for project in ["goat", "metis"]:
            alias = project+".principal_conservation"
            row, = self.call("property", alias)["properties"]
            self.assertEqual(row["id"], project+"-principal")
            self.assertEqual(row["status"], "unverified")
        names = {p["id"] for p in self.call("properties", "--status", "unverified")["properties"]}
        self.assertEqual(names, set(self.report["properties"]))

    def test_certificate_and_input_trace(self):
        certs = self.call("evidence", "--type", "certificate")["evidence"]
        want = {r["certificate"]["proof_sha256"] for r in self.report["entries"] if r["kind"] == "normal"}
        self.assertEqual(len(certs), 8)
        self.assertEqual({e["id"] for e in certs}, want)
        for key, pid in [("Goat/equivalence", "goat-settlement"),
                         ("Metis/equivalence", "metis-settlement"),
                         ("Liquidation/samples", "hyperliquid-liquidation")]:
            row = self.entries[key]
            for selector, value in [("--certificate", row["certificate"]["proof_sha256"]),
                                    ("--query", row["input_sha256"]), ("--query", key)]:
                trace = self.call("trace", selector, value)
                self.assertEqual([prop["id"] for prop in trace["properties"]], [pid])

    def test_many_to_many_claims(self):
        reg = self.root/"registry/properties/goat.json"
        goat = json.loads(reg.read_bytes())
        principal = next(p for p in goat["properties"] if p["id"] == "goat-principal")
        goat["properties"].append(dict(principal, id="goat-additional", aliases=[]))
        write(reg, goat)
        self.path.unlink()
        trace = self.call("trace", "--theorem", principal["claims"][0])
        self.assertEqual({p["id"] for p in trace["properties"]}, {"goat-principal", "goat-additional"})
        self.assertTrue(all(p["status"] == "unverified" for p in trace["properties"]))

    def test_kernel_and_control_trace(self):
        for option, name, pid in [("--theorem", "Meaning.Margin.unsat", "hyperliquid-margin"),
                                  ("--counterexample", "Goat/Ok", "goat-settlement"),
                                  ("--evidence", "Metis/equivalence", "metis-settlement")]:
            trace = self.call("trace", option, name)
            self.assertEqual([p["id"] for p in trace["properties"]], [pid])
        examples = self.call("evidence", "--type", "counterexample")["evidence"]
        self.assertEqual(len(examples), 17)
        self.assertTrue(all(e["classification"] == "injected" for e in examples))

    def test_stale_and_absent_report(self):
        self.report["revision"] = "d"*40
        write(self.path, self.report)
        stale = self.call("evidence", "--status", "stale")["evidence"]
        self.assertTrue(stale)
        self.assertTrue(all(e["status"] == "stale" for e in stale))
        self.path.unlink()
        rows = self.call("properties")["properties"]
        self.assertTrue(rows)
        self.assertTrue(all(p["status"] != "passed" for p in rows))

    def test_global_options_after_command(self):
        result = subprocess.run([ROOT/"zf", "--json", "properties", "--project", "goat",
                                 "--root", self.root], text=True, capture_output=True,
                                env={"PATH": str(Path(sys.executable).parent), "SHA": REV})
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["revision"], REV)

    def test_invalid_lookup(self):
        self.call("property", "goat.not_registered", code=2)
        self.call("trace", "--certificate", "c"*64, code=2)
        self.call("trace", "--query", "Margin/symbolic", "--counterexample", "Goat/Ok", code=2)


if __name__ == "__main__":
    unittest.main()
