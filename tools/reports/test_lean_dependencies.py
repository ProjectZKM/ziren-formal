"""Exercise the Lean reader against real compiled modules and the public catalog."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tools.reports import lean_dependencies as deps


class Dependencies(unittest.TestCase):
    def test_claim_inventory(self):
        claims = deps.claims(ROOT)
        self.assertEqual(len(claims), 16)
        self.assertEqual(len(set(claims.values())), 7)
        for name in ("Formal.gateway_paid_once", "Formal.metis_principal_prefix",
                     "Formal.hyperliquid_funding_direction"):
            self.assertIn(name, claims)

    def compile(self, source, code):
        path = self.root / source
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(code)
        subprocess.run(["lean", "-o", str(path.with_suffix(".olean")), str(path)],
                       cwd=self.root, check=True, timeout=60)

    def snapshot(self, helper="base", amount=1, unused=9):
        self.compile("Sample/Rules.lean", f"""
namespace Sample
def {helper} : Nat := {amount}
opaque oracle : Nat := {helper}
def current : Nat := oracle
def unused : Nat := {unused}
theorem via : current = current := rfl
end Sample
""")
        self.compile("Public.lean", """
import Sample.Rules
theorem result : Sample.current = Sample.current := Sample.via
theorem independent : True := True.intro
""")
        return deps.extract(self.root, {"Sample.current": "Sample/Rules.lean"},
                            targets={"result": "Public", "independent": "Public"})

    def test_transitive(self):
        with tempfile.TemporaryDirectory() as directory, patch.dict(os.environ, {"LEAN_PATH": directory}):
            self.root = Path(directory)
            before = self.snapshot()
            symbols = before["symbols"]
            self.assertEqual(symbols["result"]["kind"], "theorem")
            self.assertIn("Sample.current", symbols["result"]["typeUses"])
            self.assertIn("Sample.via", symbols["result"]["bodyUses"])
            self.assertEqual(symbols["Sample.oracle"]["kind"], "opaque")
            self.assertTrue(symbols["Nat"]["external"])
            self.assertEqual(symbols["Sample.base"]["file"], "Sample/Rules.lean")
            self.assertIn("Sample.base", before["targets"]["result"]["symbols"])
            self.assertNotIn("Sample.unused", symbols)
            self.assertEqual(before, self.snapshot(unused=42))

            changed = deps.compare(before, self.snapshot(amount=2))
            self.assertEqual(changed["modified"], ["Sample.base"])
            self.assertEqual(changed["affected"], ["Sample.current", "result"])

            renamed = deps.compare(before, self.snapshot(helper="replacement"))
            self.assertEqual(renamed["added"], ["Sample.replacement"])
            self.assertEqual(renamed["removed"], ["Sample.base"])
            self.assertIn("Sample.oracle", renamed["modified"])
            self.assertEqual(renamed["affected"], ["Sample.current", "result"])
            with self.assertRaisesRegex(ValueError, "missing declaration"):
                deps.extract(self.root, targets={"Sample.base": "Sample.Rules"})
            with self.assertRaisesRegex(ValueError, "does not belong"):
                deps.extract(self.root, targets={"Sample.current": "Public"})

    def test_invalid_imports(self):
        for name, module in [("x", "Claims/../Gateway.lean"), ("x\n#eval 1", "Claims.Gateway")]:
            with self.assertRaises(ValueError):
                deps.extract(ROOT, targets={name: module})


if __name__ == "__main__":
    unittest.main()
