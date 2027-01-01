"""Offline syntax diagnostics on real proof templates and isolated edit histories."""
from copy import deepcopy
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tools.reports import impact, local_symbols
from tools.reports.test_impact import FORMAL, commit, init
from tools.reports.test_properties import stage


class Syntax(unittest.TestCase):
    def setUp(self):
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull, GIT_ALLOW_PROTOCOL="")
        self.enterContext(patch.dict(os.environ, env, clear=True))
        self.root = Path(self.enterContext(TemporaryDirectory()))/"checkout"
        init(self.root, FORMAL)
        stage(self.root)
        commit(self.root)

    def write(self, name, text):
        path = self.root/name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        return path

    def compare(self):
        result = impact.analyze(self.root, commit(self.root))
        original = deepcopy(result)
        self.detail = local_symbols.enrich(self.root, result)
        self.assertEqual(self.detail["mode"], "syntax")
        self.assertIn("Syntax only", self.detail["fallback"][0])
        self.assertEqual(result, original)
        json.dumps(self.detail, allow_nan=False)
        self.symbols = {row["name"]: row for row in self.detail["symbols"]}
        return {p["id"] for p in result["properties"]}

    def test_shared_helpers_in_generated_proof(self):
        name = "tools/transitions/kernel/Meaning.lean.in"
        path = self.write(name, (ROOT/name).read_text())
        checks = self.compare()
        both = ["goat-settlement", "metis-settlement"]
        self.assertEqual(self.detail["candidate_properties"], both)
        self.assertIn("hyperliquid-funding", checks)
        self.assertEqual(self.symbols["Meaning.Goat.safe"]["properties"], ["goat-settlement"])
        self.assertEqual(self.symbols["Meaning.Metis.safe"]["properties"], ["metis-settlement"])
        path.write_text(path.read_text().replace("cases x <;> cases y", "cases y <;> cases x", 1))
        self.assertEqual(self.compare(), checks)
        self.assertEqual(list(self.symbols), ["Meaning.xor_prop"])
        shared = self.symbols["Meaning.xor_prop"]
        self.assertEqual(shared["properties"], both)
        self.assertEqual(shared["callers"], ["Meaning.Goat.safe", "Meaning.Metis.safe"])

    def test_open_namespace_in_samples(self):
        folder = Path("Projects/Hyperliquid/Rules")
        for name in ("Meaning.lean", "Liquidation.lean.in", "LiquidationSamples.lean.in",
                     "Margin.lean.in", "MarginSamples.lean.in"):
            self.write(folder/name, (ROOT/folder/name).read_text())
        self.compare()
        prefix = "Hyperliquid.Rules.Meaning."
        self.assertEqual(self.symbols[prefix+"agrees"]["properties"],
                         ["hyperliquid-liquidation", "hyperliquid-margin"])
        for helper, profile in [("tierModel", "Margin"), ("actionModel", "Liquidation")]:
            row = self.symbols[prefix+helper]
            self.assertEqual(row["properties"], ["hyperliquid-"+profile.lower()])
            self.assertIn("Meaning."+profile+"Samples.business", row["callers"])

    def test_imported_callers_and_non_code(self):
        lib = self.write("Lib/Origin.lean", "namespace Demo\ndef origin := 1\ndef unrelated := 2\nend Demo\n")
        self.write("Lib/Middle.lean", """import Lib.Origin
namespace Demo
/- nested /- def bogus := unrelated -/ -/
def middle := origin -- unrelated
end Demo
""")
        self.write("Claims/GoatPrincipal.lean", """import Lib.Middle
namespace Formal
theorem goat_principal_balances : Demo.middle = Demo.middle := rfl
theorem goat_principal_attempt : "Demo.unrelated" = "Demo.unrelated" := rfl
theorem goat_principal_output : True := trivial
theorem goat_principal_authorized : True := trivial
end Formal
""")
        commit(self.root)
        lib.write_text(lib.read_text().replace("1", "3").replace("2", "5"))
        self.compare()
        self.assertEqual(self.symbols["Demo.origin"]["properties"], ["goat-principal"])
        self.assertEqual(self.symbols["Demo.origin"]["callers"], ["Demo.middle"])
        self.assertFalse(self.symbols["Demo.unrelated"]["properties"])

    def test_renamed_moved_and_removed(self):
        path = self.write("Lib/Old.lean", 'def initial := "a"\ndef removed := 1\n')
        commit(self.root)
        path.write_text('def finalName := "a"\n')
        self.compare()
        self.assertEqual(self.symbols["finalName"]["old_name"], "initial")
        self.assertEqual(self.symbols["finalName"]["change"], "renamed")
        self.assertEqual(self.symbols["removed"]["change"], "deleted")
        path.rename(self.root/"Lib/New.lean")
        self.compare()
        self.assertEqual(self.symbols["finalName"]["change"], "moved")
        self.assertEqual(self.symbols["finalName"]["old_path"], "Lib/Old.lean")
        (self.root/"Lib/New.lean").unlink()
        self.compare()
        self.assertEqual(self.symbols["finalName"]["change"], "deleted")

    def test_import_only_and_parse_failure(self):
        path = self.root/"Claims/GoatPrincipal.lean"
        path.write_text("/-\nimport Fake\n-/\nimport Lib.Simulation\n"+path.read_text())
        self.assertIn("goat-principal", self.compare())
        self.assertEqual(self.detail["imports"][0]["added"], ["Lib.Simulation"])
        self.assertFalse(self.symbols)
        path.write_text(path.read_text()+"\n/- incomplete")
        self.assertIn("goat-principal", self.compare())
        self.assertIn("incomplete", self.detail["fallback"][-1])


if __name__ == "__main__":
    unittest.main()
