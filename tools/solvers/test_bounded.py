"""No solver installation is needed for these generator and decoder checks."""
from copy import deepcopy
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from tools.solvers import bounded

RULES = {"id": "Example", "initial": 0,
         "states": [{"name": "Ready", "values": {}}, {"name": "Held", "values": {}}],
         "actions": [{"name": "Start", "args": {}}, {"name": "End", "args": {}}],
         "rows": [[0, 0, True, 1], [0, 1, False, 0], [1, 0, False, 1], [1, 1, True, 0]],
         "mutate": [1, 1]}
STATES = [{"source": 0, "action": 2, "state": 0, "tick": 0, "ok": True},
          {"source": 0, "action": 0, "state": 1, "tick": 1, "ok": True},
          {"source": 1, "action": 1, "state": 0, "tick": 2, "ok": False}]
TLC = {"counterexample": {"state": list(enumerate(STATES, 1))}}
ITF = {"#meta": {"format": "ITF"}, "vars": list(STATES[0]),
       "states": [{"#meta": {"index": i}, "ok": row["ok"],
                   **{k: {"#bigint": str(v)} for k, v in row.items() if k != "ok"}}
                  for i, row in enumerate(STATES)]}


class BoundedTests(unittest.TestCase):
    def test_same_relation(self):
        base = bounded.specification(RULES, 3, False)
        mutated = bounded.specification(RULES, 3, True)
        self.assertEqual(base.replace("IF FALSE", "IF TRUE"), mutated)
        self.assertIn(r"IF tick < 3 THEN Attempt(0) \/ Attempt(1) ELSE UNCHANGED vars", base)
        self.assertIn("tick' = tick + 1", base)
        with self.assertRaises(ValueError):
            bounded.specification(dict(RULES, rows=RULES["rows"][1:]), 3, False)
        with self.assertRaises(ValueError):
            bounded.specification(RULES, True, False)

    def test_same_trace(self):
        tlc = bounded.convert(RULES, 3, True, "tlc", TLC)
        apalache = bounded.convert(RULES, 3, True, "apalache", ITF)
        self.assertEqual(tlc, apalache)
        self.assertEqual(tlc["steps"], [{"from": 0, "action": 0, "ok": True, "to": 1},
                                        {"from": 1, "action": 1, "ok": False, "to": 0}])

    def test_invalid_traces(self):
        for depth, mutation in [(1, True), (3, False)]:
            with self.assertRaises(ValueError):
                bounded.convert(RULES, depth, mutation, "tlc", TLC)
        for key, value in [("source", 0), ("action", True), ("ok", True), ("tick", 3), ("state", 1)]:
            broken = deepcopy(TLC)
            broken["counterexample"]["state"][2][1][key] = value
            with self.assertRaises(ValueError):
                bounded.convert(RULES, 3, True, "tlc", broken)
        broken = deepcopy(ITF)
        broken["states"][1]["tick"] = {"#bigint": "1.0"}
        with self.assertRaises(ValueError):
            bounded.convert(RULES, 3, True, "apalache", broken)

    def test_incomplete_runs(self):
        self.assertEqual(bounded.classify("tlc", None, "", 3), "timeout")
        self.assertEqual(bounded.classify("tlc", 0, "", 3), "unknown")
        self.assertEqual(bounded.classify("apalache", 1, "The outcome is: Unknown", 3), "unknown")
        self.assertEqual(bounded.classify("apalache", 12, "parser failed", 3), "error")
        log = "The outcome is: NoError\nChecker reports no error up to computation length 1"
        self.assertEqual(bounded.classify("apalache", 0, log, 3), "unknown")
        self.assertEqual(bounded.classify("apalache", 0, log, 1), "bounded-safe")

    def test_tool_failure_isolated(self):
        with TemporaryDirectory() as tmp, patch.object(bounded, "command", return_value=[tmp + "/absent"]):
            folder = Path(tmp)
            first, second = bounded.compare(RULES, 1, False, folder, 2)
            self.assertEqual(first["input_sha256"], second["input_sha256"])
            self.assertNotEqual(first["artifacts"], second["artifacts"])
            for result in (first, second):
                self.assertEqual(result["status"], "error")
                self.assertIsNone(result["first_difference"])
                saved = folder / result["artifacts"] / "result.json"
                self.assertEqual(json.loads(saved.read_bytes()), result)

    def test_launch_timeout(self):
        with TemporaryDirectory() as tmp:
            code = bounded.launch([sys.executable, "-c", "import time; time.sleep(3)"], Path(tmp), 0.05)
            self.assertIsNone(code)


if __name__ == "__main__":
    unittest.main()
