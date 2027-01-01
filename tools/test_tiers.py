"""Exercise planning and command failures without starting a proof build."""
import os
import subprocess
import unittest
from unittest.mock import patch
import tiers

C = "Claims/Example.lean"
MODEL = "Projects/Hyperliquid/Model.lean"
TRACE = tiers.VM + "Trace/native.py"


def delta(*files):
    return dict(base="a"*40, commit="b"*40, properties=[], unknown=[],
                changes=[dict(path=n, old_path=None, status="M") for n in files])


class Selection(unittest.TestCase):
    def plan(self, diff, *graphs):
        return tiers.select(diff, tiers.ownership(), {"Formal.example": C}, graphs or [{C: {MODEL}}])

    def test_directions(self):
        self.assertEqual(self.plan(delta(MODEL))["claims"], ["Formal.example"])
        self.assertEqual(self.plan(delta(C))["projects"], ["hyperliquid"])
        self.assertEqual(self.plan(delta("README.md"))["projects"], [])

    def test_removed_edge(self):
        d = delta("Projects/ZkmFleet/GPU/Limit.lean")
        d["changes"][0].update(status="R", old_path=MODEL)
        p = self.plan(d, {C: {MODEL}}, {C: set()})
        self.assertEqual(p["projects"], ["fleet", "hyperliquid"])
        self.assertEqual(p["claims"], ["Formal.example"])

    def test_registry_consumers(self):
        item = "Projects/Ziren/ZkmProver/Example.lean"
        self.assertEqual(self.plan(delta(item), {C: {item}})["projects"], ["metis", "ziren"])

    def test_unknown_history_and_shared_inputs(self):
        for path in ("Lib/Trace.lean", "Makefile", "other.txt", "sources.json"):
            self.assertEqual(self.plan(delta(path))["targets"], ["check-all"])
        d = delta()
        d["unknown"].append("Missing Git object")
        self.assertTrue(self.plan(d)["fallback"])

    def test_vm_component_extends_property_scope(self):
        d = delta(TRACE)
        d["unknown"].append("Unmapped local file: "+TRACE)
        doc = self.plan(d)
        self.assertEqual(doc["projects"], ["ziren"])
        self.assertIn("check-vm-rows", doc["targets"])
        self.assertFalse(doc["fallback"])

    def test_selected_targets_exercise_changed_inputs(self):
        # A valid project ID alone does not ensure the changed job runs.
        for base, entry, scripts in [
            ("Composition/GOATNative/Mainnet/Batch/", "batch.json",
             ["reconcile.py", "test_batch.py"]),
            (tiers.VM+"Trace/", "native.py",
             ["native.py", "test_proof_workers.py", "test_overlap.py"]),
        ]:
            with self.subTest(base=base):
                doc = self.plan(delta(base+entry))
                self.assertFalse(doc["fallback"])
                self.assertTrue(doc["targets"])
                out = subprocess.check_output(["make", "-nB", *doc["targets"]],
                                              cwd=tiers.ROOT, text=True,
                                              env=tiers.verify._make_env(""))
                for script in scripts:
                    self.assertEqual(out.count(base+script), 1)

    def test_property_only_audit(self):
        names = tiers.declarations()
        for prop in tiers.properties.load(tiers.ROOT).values():
            for n in prop["claims"]:
                self.assertEqual(names[n], prop["declaration"])

    def test_namespaces_in_one_module(self):
        from pathlib import Path
        from tempfile import TemporaryDirectory
        with TemporaryDirectory() as tmp, patch.object(tiers, "ROOT", Path(tmp)), \
                patch.object(tiers.properties, "load", return_value={}):
            (tiers.ROOT/"Claims").mkdir()
            (tiers.ROOT/"tests").mkdir()
            (tiers.ROOT/"Claims/One.lean").write_text(
                "namespace A\ntheorem ok : True := trivial\nend A\n"
                "namespace B\ntheorem ok : True := trivial\nend B\n")
            (tiers.ROOT/"claims.toml").write_text(
                'allowed_axioms = []\n[claims]\n"A.ok" = "a"\n"B.ok" = "b"\n')
            (tiers.ROOT/"tests/Audit.lean").write_text(
                "import Claims\n#print axioms A.ok\n#print axioms B.ok\n")
            self.assertEqual(tiers.declarations(), {"A.ok": "Claims/One.lean",
                                                    "B.ok": "Claims/One.lean"})

    def test_malformed_audit_fails(self):
        for text in ["", "'Formal.example' depends on axioms: [sorryAx]\n"]:
            with patch.object(subprocess, "run"), patch.object(subprocess, "check_output", return_value=text):
                with self.assertRaises(ValueError):
                    tiers.run(self.plan(delta(C)))

    def test_no_ignored_failure(self):
        with patch.dict(os.environ, {"MAKEFLAGS": "-in"}), patch.object(
                subprocess, "run", side_effect=subprocess.CalledProcessError(1, "make")) as runner:
            with self.assertRaises(subprocess.CalledProcessError):
                tiers.run(self.plan(delta(TRACE)))
            self.assertNotIn("MAKEFLAGS", runner.call_args.kwargs["env"])


if __name__ == "__main__":
    unittest.main()
