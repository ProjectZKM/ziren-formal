"""Run the project CLI as a user would against a temporary, offline evidence archive."""
import json
from pathlib import Path
import shutil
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

    def test_pending_to_complete(self):
        # Run the actual producer in a disposable tree with old CPC files present.
        solvers = self.root/"tools/solvers"
        shutil.copytree(ROOT/"tools/solvers", solvers, ignore=shutil.ignore_patterns("__pycache__"))
        producer = solvers/"kernel/generated.py"
        subprocess.run([sys.executable, producer, "--start"], cwd=self.root, check=True)
        self.assertEqual(json.loads(self.path.read_text()), {"status": "pending"})
        text = self.call("properties", as_json=False)
        self.assertNotIn("schema_version", text)
        self.assertNotIn("failed", text)
        self.assertIn("goat-principal pending", text)
        for name in ("properties", "evidence"):
            result = self.call(name, "--status", "pending")
            self.assertEqual(result["report_status"], "pending")
            self.assertIsNone(result["revision"])
            self.assertTrue(result[name])
            self.assertTrue(all(row["status"] == "pending" for row in result[name]))
            if name == "properties":
                self.assertEqual(len(result[name]), 7)
            else:
                for row in result[name]:
                    self.assertFalse({"input_sha256", "proof_sha256", "witnesses", "version"} & row.keys())
            for state in ("failed", "stale", "unverified", "passed"):
                self.assertEqual(self.call(name, "--status", state)[name], [])
        proof = self.entries["Goat/equivalence"]["certificate"]["proof_sha256"]
        self.call("trace", "--certificate", proof, code=2)
        gate = subprocess.run([sys.executable, ROOT/"tools/reports/evidence.py", "--root", self.root,
                               "--property", "goat-settlement", "--json"], text=True, capture_output=True)
        self.assertEqual(gate.returncode, 1)
        self.assertEqual(json.loads(gate.stdout)["status"], "pending")
        write(self.path, self.report)
        self.assertEqual(len(self.call("properties", "--status", "passed")["properties"]), 7)
        self.assertEqual(self.call("evidence", "--status", "pending")["evidence"], [])
        trace = self.call("trace", "--certificate", proof)
        self.assertEqual(trace["report_status"], "passed")
        self.assertEqual(trace["revision"], REV)

    def test_failed_stage_replaces_pending(self):
        shutil.copytree(ROOT/"tools/solvers", self.root/"tools/solvers",
                        ignore=shutil.ignore_patterns("__pycache__"))
        shutil.copyfile(ROOT/"Makefile", self.root/"Makefile")
        proc = subprocess.run(["make", "check-generated-evidence", "MAKE=false"], cwd=self.root,
                              capture_output=True)
        self.assertNotEqual(proc.returncode, 0)
        self.assertEqual(json.loads(self.path.read_text()), {"status": "failed"})
        self.assertEqual(len(self.call("properties", "--status", "failed")["properties"]), 7)
        self.assertFalse(self.call("evidence", "--status", "pending")["evidence"])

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

    def test_source_and_model_traces(self):
        cases = [
            ("source", "GOATNetwork/bitvm-node:crates/goat/src/transactions/take1.rs#L85",
             {"goat-principal"}, 1),
            ("source", "spec/protocol/bridge.json", {"metis-principal", "metis-settlement"}, 4),
            ("model", "Projects/Hyperliquid/Rules/Model.lean",
             {"hyperliquid-margin", "hyperliquid-liquidation"}, 2),
        ]
        for kind, target, ids, count in cases:
            data = self.call("trace", "--"+kind, target)
            self.assertEqual(len(data["matches"]), count)
            self.assertEqual({p["id"] for p in data["properties"]}, ids)
            self.assertTrue(data["evidence"])
            self.assertTrue(all(set(e["properties"]) <= ids for e in data["evidence"]))
            self.assertTrue(all(e["status"] == "passed" for e in data["evidence"]))
            self.assertIn("->", self.call("trace", "--"+kind, target, as_json=False))
        self.call("trace", "--model", "src/Gateway.sol", code=2)
        self.call("trace", "--source", "Unknown/owner:src/Gateway.sol", code=2)
        self.path.unlink()
        data = self.call("trace", "--source", "src/Gateway.sol")
        self.assertEqual(len(data["properties"]), 2)
        self.assertTrue(all(p["status"] == "unverified" for p in data["properties"]))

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

    def test_status_overview_and_assumptions(self):
        data = self.call("status")
        rows = {p["id"]: p for p in data["projects"]}
        self.assertEqual(set(rows), {p["id"] for p in self.call("projects")["projects"]})
        self.assertEqual(rows["goat"]["passed"], 2)
        self.assertEqual(rows["fleet"]["status"], "unregistered")
        self.assertIsNone(rows["fleet"]["outstanding"])
        selected = self.call("status", "goat", "--assumptions")["projects"][0]
        self.assertTrue(all(p["assumptions"] for p in selected["properties"]))
        self.assertFalse(self.call("status", "goat", "--pending")["projects"])
        self.call("status", "no-such-project", code=2)

    def test_status_does_not_inherit_pass(self):
        for marker in ("pending", "failed", "stale", "unverified"):
            write(self.path, {"status": marker})
            p = self.call("status", "metis", "--pending")["projects"][0]
            self.assertEqual((p["status"], p["passed"], p["outstanding"]), (marker, 0, 2))
            self.assertTrue(all("axioms" not in item for item in p["properties"]))
        self.path.unlink()
        p = self.call("status", "hyperliquid")["projects"][0]
        self.assertEqual(p["passed"], 0)
        self.assertIn(p["status"], ("unverified", "missing"))

    def test_watch_reads_again_without_writing(self):
        from contextlib import redirect_stdout
        from io import StringIO
        from types import SimpleNamespace
        from unittest.mock import patch
        from tools.reports import zf, status
        args = SimpleNamespace(root=self.root, project="goat", pending=False,
                               assumptions=True, watch=True, json=True)
        stream = StringIO()
        def update(_):
            if json.loads(self.path.read_text()).get("status") == "pending":
                raise KeyboardInterrupt
            write(self.path, {"status": "pending"})
        with patch.dict("os.environ", SHA=REV), patch.object(status.time, "sleep", side_effect=update), redirect_stdout(stream):
            self.assertEqual(status.watch(args, zf.inventory), 130)
        states = [json.loads(line)["projects"][0]["status"] for line in stream.getvalue().splitlines()]
        self.assertEqual(states, ["passed", "pending"])
        self.assertEqual(json.loads(self.path.read_text()), {"status": "pending"})

    def test_invalid_lookup(self):
        self.call("property", "goat.not_registered", code=2)
        self.call("trace", "--certificate", "c"*64, code=2)
        self.call("trace", "--query", "Margin/symbolic", "--counterexample", "Goat/Ok", code=2)


class RunStatus(unittest.TestCase):
    def setUp(self):
        from tools.reports import runs
        self.runs = runs
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.cfg = self.root/"runs.json"
        self.task = dict(id="attempt", project=None, start="2026-01-01T00:00:00Z",
                         revision=REV, command="make proof")
        self.config = dict(schema_version=1, directory=str(self.root), tasks=[self.task])
        self.put("start", self.task["start"] + "\n" + REV + "\nCPU 6\nmake proof\n")
        self.put("log", "'Formal.example' depends on axioms: [propext]\n")

    def put(self, ext, text, name="attempt"):
        (self.root/f"{name}.{ext}").write_text(text)

    def finish(self, rc=0):
        self.put("rc", str(rc))
        self.put("time", f"Exit status: {rc}\n")
        self.put("end", "2026-01-01T00:00:12Z\n")

    def read(self):
        write(self.cfg, self.config)
        return self.runs.read(self.runs.load(self.cfg, {}), None)[0]

    def test_plan_counts_only_finished_steps(self):
        from hashlib import sha256
        self.put("plan", "one\ntwo\nthree\n")
        self.task["plan_sha256"] = sha256(b"one\ntwo\nthree\n").hexdigest()
        self.put("log", "one\ntwo\n")
        run = self.read()
        self.assertEqual((run["completed"], run["stage"], run["status"]), (1, "two", "unfinished"))
        self.finish()
        self.assertEqual(self.read()["status"], "unknown")
        self.put("log", "one\ntwo\nthree\n")
        self.assertEqual(self.read()["completed"], 3)
        self.finish(2)
        self.assertEqual(self.read()["completed"], 2)
        self.assertEqual(self.read()["status"], "failed")
        self.put("plan", "changed")
        self.assertEqual(self.read()["status"], "stale")

    def test_stop_mismatch_missing_and_disconnect(self):
        from unittest.mock import patch
        self.assertEqual(self.read()["completed"], 0)
        self.finish()
        self.assertEqual(self.read()["elapsed_seconds"], 12)
        self.put("intentional-stop", f"Stopped\n2026-01-01T00:00:10Z\n{self.task['start']}\n{REV}\n")
        self.assertEqual(self.read()["status"], "interrupted")
        for key, value in (("revision", "b"*40), ("command", "make check-all"),
                           ("start", "2026-01-01T00:00:01Z")):
            with self.subTest(key=key), patch.dict(self.task, {key: value}):
                self.assertEqual(self.read()["status"], "stale")
        with patch.object(self.runs, "remote", side_effect=OSError("offline")):
            self.assertEqual(self.runs.read(self.config, "some-host")[0]["status"], "stale")
        (self.root/"attempt.start").unlink()
        self.assertEqual(self.read()["status"], "missing")
        self.task["id"] = "../unrelated"
        with self.assertRaises(ValueError):
            self.read()

    def test_receipts_require_current_revision_and_allowed_axioms(self):
        from unittest.mock import patch
        def status():
            write(self.cfg, self.config)
            prop = dict(scope="conditional", command="make proof", claims=["Formal.example"],
                        project="ziren")
            group = dict(property=prop, status="unverified")
            with patch.object(self.runs.subprocess, "check_output", side_effect=["", REV]):
                self.runs.attach(ROOT, self.cfg, None, None, {"properties": [group]})
            return group["status"]
        self.finish()
        self.assertEqual(status(), "passed")
        with patch.dict(self.task, revision="c"*40):
            self.assertEqual(status(), "stale")
        self.put("log", "'Formal.example' depends on axioms: [sorryAx]\n")
        self.assertEqual(status(), "unverified")
        self.put("log", "'Formal.example' depends on axioms: [propext]\n")
        self.config["tasks"].append(dict(self.task, id="again", start="2026-01-01T00:00:15Z"))
        self.assertEqual(status(), "unverified")
        self.put("start", "2026-01-01T00:00:15Z\n" + REV + "\nCPU 6\nmake proof\n", "again")
        self.put("log", "started", "again")
        self.assertEqual(status(), "pending")

    def test_no_silent_network(self):
        from unittest.mock import patch
        with patch.object(self.runs.subprocess, "run", side_effect=AssertionError):
            self.read()
            with self.assertRaises(ValueError):
                self.runs.read(self.config, "-other")


if __name__ == "__main__":
    unittest.main()
