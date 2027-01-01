"""Regression controls are synthetic. No network, compiler, or upstream fixture required."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

import settlement as cli

REV = "a"*40
SRC = {"bitvm-l2": {"GOATNetwork/bitvm-L2-contracts":"b"*40}}


def example():
    project = dict(schema_version=1, id="goat", label="Synthetic project", scope="Fixture.",
                   limits="Synthetic.", command="make test", components=[
                       dict(id="bitvm-l2", path="example", label="Test", sources=SRC["bitvm-l2"])],
                   uses=[], capabilities=["settlement"])
    frame = dict(action="send", expected={"amount": 12}, observed={"amount": 12})
    data = dict(summary={"schedules": 1}, opening=["send"], history=[], controls={}, recovery={},
                scope="Synthetic", ledger={}, axioms={}, observed=True, command="make test",
                schedules=[dict(frames=[frame], retries=[deepcopy(frame)])])
    row = dict(project=project, sources=SRC, revision=REV, reported_revision=REV, reported_sources=SRC,
               evidence={"settlement":cli.c.evidence("passed", "fixture", "Synthetic.", data)})
    return cli.c.bundle(dict(schema_version=1, projects={"goat":row}, components={"bitvm-l2":project["components"][0]},
                            revision=REV, repository="owner/formal"))


class Settlement(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name)/"report.json"
        self.bundle = example()
        self.row = self.bundle["projects"]["goat"]
        self.data = self.row["evidence"]["settlement"]["data"]

    def run_cli(self, *flags, status=0):
        self.path.write_text(json.dumps(self.bundle))
        result = subprocess.run([sys.executable, cli.__file__, "--report", self.path, "--json", *flags],
                                text=True, capture_output=True, env={"PATH": ""})
        self.assertEqual(result.returncode, status, result.stderr)
        return json.loads(result.stdout)["goat"]

    def test_offline_and_recovery_difference(self):
        self.assertIn("timeline", self.run_cli("--schedule", "0"))
        frames = self.data["schedules"][0]
        frames["retries"][0]["observed"]["amount"] += 1
        result = self.run_cli(status=1)
        self.assertEqual(result["first_difference"], dict(schedule=0, step=1, action="send", field="amount",
                                                        expected=12, observed=13))
        frames["frames"][0]["observed"]["amount"] = True
        self.assertEqual(self.run_cli(status=1)["first_difference"]["step"], 0)

    def test_controls_excluded_from_observations(self):
        self.data["controls"] = {"deliberate": {"result": "Mismatch", "index": 6}}
        result = self.run_cli("--controls", "--proofs")
        self.assertEqual(result["status"], "passed")
        self.assertIn("axioms", result)
        self.assertIsNone(result["first_difference"])

    def test_status_without_data(self):
        for state in ("stale", "unverified", "not_applicable"):
            self.row["evidence"]["settlement"] = cli.c.evidence(state, "fixture", "No observations.")
            result = self.run_cli(status=0 if state == "not_applicable" else 2)
            self.assertEqual(result["status"], state)
            self.assertNotIn("summary", result)

    def test_binding_checks_before_payload(self):
        self.row["project"]["capabilities"].clear()
        self.row["evidence"].clear()
        for version, source, state in [(REV, "c"*40, "stale"), ("unknown", "b"*40, "unverified"),
                                       ("d"*40, "b"*40, "stale")]:
            raw = self.path.parent/"sample.json"
            raw.write_text(json.dumps(dict(verification_revision=version, source=source)))
            result = self.run_cli("--attach", f"goat={raw}", status=2)
            self.assertEqual(result["status"], state)

    def test_incomplete_input(self):
        self.data["schedules"][0]["frames"][0]["observed"] = None
        with self.assertRaisesRegex(ValueError, "Missing external"):
            cli.select(self.row)
        with self.assertRaisesRegex(ValueError, "Duplicate settlement"):
            cli.attach(self.bundle, "goat", self.path)


if __name__ == "__main__":
    unittest.main()
