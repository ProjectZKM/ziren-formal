"""Regression controls for the archived proof gate. Run under lake env."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import adapt
import replay

EXAMPLE = """import Lean
set_option maxRecDepth 10000
namespace ZirenDet.Chips.Example
open ZirenDet
namespace UnitCase
abbrev W := Nat
abbrev F := Nat
def assumed (_w : W) : List F := []
theorem deterministic
    (x : Nat) : x = x := by
    rfl

end UnitCase
theorem UnitCase.mirror (x : Nat) : x = x := UnitCase.deterministic x
theorem UnitCase.aliasChain (x : Nat) : x = x := UnitCase.mirror x
theorem UnitCase.independent (x : Nat) : x = x := rfl
end ZirenDet.Chips.Example
"""
HISTORY = adapt.module(EXAMPLE, "UnitCase").replace("    rfl", "  picus_safe (\n    rfl\n  )")
NAME = "ZirenDet.Chips.Example.UnitCase.archived"


class ReplayTest(unittest.TestCase):
    def test_reject_admissions(self):
        _, tactic = adapt.theorem(HISTORY.replace("rfl", "first | rfl | sorry"), archived=True)
        self.assertEqual(tactic, "    first | rfl | fail")
        for unsafe in ["admit", "native_decide", "exact sorryAx _ false"]:
            with self.assertRaises(ValueError):
                adapt.theorem(HISTORY.replace("rfl", unsafe), archived=True)

    def test_coverage(self):
        claims = json.loads((replay.HERE / "replay.json").read_text())["claims"]
        self.assertEqual(replay.coverage(claims)["direct"], 6)
        selected = next(entry for entry in claims.values() if entry["mode"] == "direct")
        for replacement in ("current", "adapted"):
            selected["mode"] = replacement
            with self.assertRaisesRegex(ValueError, "Changed historical proof coverage"):
                replay.coverage(claims)

    def test_no_fallback(self):
        with self.assertRaisesRegex(ValueError, "Changed deterministic header"):
            replay.source("Example", "UnitCase", HISTORY, EXAMPLE.replace("x = x", "x = 0"), "direct")
        with patch.object(adapt, "relink", return_value=None):
            with self.assertRaisesRegex(ValueError, "Cannot map"):
                replay.source("Example", "UnitCase", HISTORY, EXAMPLE, "adapted")

    def test_audit(self):
        closed = "CLOSED_INDEPENDENTLY\n"
        valid = f"'{NAME}' depends on axioms: [propext]\n"
        self.assertEqual(replay.audit(0, closed + valid, NAME), ["propext"])
        for code, log in [(1, closed + valid), (0, valid), (0, closed * 2 + valid),
                          (0, closed + valid * 2), (0, closed + valid.replace("propext", "sorryAx"))]:
            with self.assertRaises(ValueError):
                replay.audit(code, log, NAME)

    def test_stale_object(self):
        with tempfile.TemporaryDirectory() as root:
            folder = Path(root)
            obj = folder / "Current.olean"
            obj.write_bytes(b"original")
            row = dict(source="test", axioms=[])
            job = dict(status="pass", name=NAME.replace("archived", "deterministic"),
                       source_sha256="test", axioms=[])
            result = folder / "result.json"
            result.write_text(json.dumps(job))
            with self.assertRaises(ValueError):
                replay.context(folder, row, "Example.UnitCase")
            job["object_sha256"] = sha256(obj.read_bytes()).hexdigest()
            result.write_text(json.dumps(job))
            self.assertEqual(replay.context(folder, row, "Example.UnitCase"), folder)
            obj.write_bytes(b"changed")
            with self.assertRaises(ValueError):
                replay.context(folder, row, "Example.UnitCase")

    def test_independence(self):
        with tempfile.TemporaryDirectory() as root:
            env = dict(os.environ, LEAN_PATH=root + os.pathsep + os.getenv("LEAN_PATH", ""))
            (Path(root) / "Current.lean").write_text(EXAMPLE)
            subprocess.run(["lean", "-j1", "-o", "Current.olean", "Current.lean"],
                           cwd=root, check=True, env=env)
            for tactic in ["rfl", "exact independent x", "exact deterministic x",
                           "exact mirror x", "exact aliasChain x"]:
                program = replay.source("Example", "UnitCase", HISTORY.replace("rfl", tactic),
                                        EXAMPLE, "direct")
                (Path(root) / "Replay.lean").write_text(program)
                result = subprocess.run(["lean", "-j1", "Replay.lean"], cwd=root, env=env,
                                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
                if tactic in ["rfl", "exact independent x"]:
                    self.assertEqual(result.returncode, 0, result.stdout)
                    self.assertEqual(replay.audit(0, result.stdout, NAME), [])
                else:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn("circular replay", result.stdout)


if __name__ == "__main__":
    unittest.main()
