"""Fast negative controls for selected receipts. Fixture bytes are not proof evidence."""
from copy import deepcopy
import json
import os
from pathlib import Path
import shutil
import subprocess
from types import SimpleNamespace
from unittest.mock import patch
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tools.reports import test_properties, units as u


class Units(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name).resolve()
        self.key = "Funding/symbolic"
        d = self.base/self.key
        d.mkdir(parents=True)
        (d/"query.smt2").write_text("(assert false)\n")
        (d/"proof.cpc").write_text("fixture")
        sha = u.evidence.digest(d/"query.smt2")
        context = {"cvc5":"1.3.2", "z3":"4.15.4.0"}
        for backend, version in context.items():
            u.verify.write(d/(backend+".json"), dict(backend=backend, version=version, status="unsat",
                      input_sha256=sha, replayed=None, witness=None, ok=True, elapsed_ms=0,
                      id="symbolic", expected="unsat"))
        names = {"Meaning.Funding."+n: [] for n in u.evidence.THEOREMS.split()}
        (d/"kernel.log").write_text("".join(f"'{n}' does not depend on any axioms\n" for n in names))
        u.verify.write(d/"result.json", dict(id=self.key, input_sha256=sha,
            certificate=dict(query_sha256=sha, proof_sha256=u.evidence.digest(d/"proof.cpc"),
                             conclusion="false", verdict="correct", steps=1,
                             linked_sha256="a"*64, checked_sha256="a"*64),
            kernel=dict(status="passed", theorems=names)))
        self.binding = dict(kind="query", id=self.key, query=sha, versions=context,
                            files={"IR": "a"*64}, owners=["hyperliquid-funding"])
        self.old = {self.key: dict(inputs=deepcopy(self.binding), status="passed", action="run",
                                   origin="1"*40, evidence=u.check_artifacts(self.key, d, self.binding))}

    def test_real_single_theorem_recheck(self):
        # A synthetic archive of the two actual Funding declarations. Changing
        # one proof term leaves the other theorem and its closure intact.
        names = ["Formal.hyperliquid_funding_direction", "Formal.hyperliquid_funding_rounding"]
        selected = u.select(u.inventory(ROOT), names, [])
        modules, _ = u.dependencies(ROOT, selected)
        root = self.base/"archive"
        test_properties.stage(root)
        for path in [*modules, "lake-manifest.json", "lakefile.toml", "lean-toolchain"]:
            (root/path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT/path, root/path)
        args = SimpleNamespace(theorem=names, query=[], command="verify", output=self.base/"first",
                               receipt=None, receipt_sha256=None)
        with patch.dict(os.environ, SHA="1"*40):
            initial = u.run(root, args)
        self.assertEqual([initial["units"][n]["action"] for n in names], ["run", "run"])
        path = root/"Claims/HyperliquidFunding.lean"
        path.write_text(path.read_text().replace("  ⟨(direction mode size", "  id ⟨(direction mode size"))
        args.receipt = Path(initial["receipt"])
        args.receipt_sha256 = initial["receipt_sha256"]
        args.output = self.base/"second"
        with patch.dict(os.environ, SHA="2"*40):
            rerun = u.run(root, args)
        self.assertEqual([rerun["units"][n]["action"] for n in names], ["run", "reuse"])
        self.assertEqual([rerun["units"][n]["origin"] for n in names], ["2"*40,"1"*40])

    def test_inventory(self):
        inventory = u.inventory(ROOT)
        self.assertEqual(len(inventory), 24)
        self.assertEqual({n for n in inventory if "/" in n},
                         {"Goat/equivalence", "Metis/equivalence"} |
                         {p+"/"+q for p in ("Margin", "Funding", "Liquidation") for q in ("symbolic","samples")})
        for key in ("Funding/floor", "Goat/rollback", "Metis", "Funding", "../symbolic", "Formal.gateway_paid_once"):
            with self.assertRaises(ValueError):
                u.select(inventory, [], [key])

    def test_single_query_dependency(self):
        query = ["Margin/symbolic", "Margin/samples"]
        selection = u.select(u.inventory(ROOT), [], query)
        _, bindings = u.dependencies(ROOT, selection)
        fragment = "Projects/Hyperliquid/Rules/MarginSamples.lean.in"
        self.assertIn(fragment, bindings[query[1]]["files"])
        self.assertNotIn(fragment, bindings[query[0]]["files"])
        self.assertIn("Lib/SmtEval.lean", bindings[query[0]]["files"])

    def test_zf_unit_selection(self):
        command = [ROOT/"zf", "units"]
        keys = ["Formal.gateway_paid_once", "Goat/equivalence"]
        args = ["plan", "--theorem", keys[0], "--query", keys[1]]
        data = json.loads(subprocess.check_output([*command, *args, "--json"]))
        self.assertEqual(data["status"], "plan-only")
        self.assertEqual(sorted(data["units"]), keys)
        text = subprocess.check_output([*command, *args], text=True)
        for key in keys:
            self.assertIn("run " + key, text)
        for flags in (["plan", "--base", "HEAD"], ["verify"], ["plan", "--receipt", "old"],
                      [*args, "--repository", "x", "--checkout", ".", "--commit", "HEAD"],
                      ["plan", "--root", str(self.base)]):
            p = subprocess.run([*command, *flags], capture_output=True, text=True)
            self.assertEqual(p.returncode, 2)
            self.assertNotIn("Traceback", p.stderr)

    def test_source_owners(self):
        available = u.inventory(ROOT)
        for project, size in (("goat", 7), ("metis", 4), ("hyperliquid", 13)):
            owners = [pid for pid, row in u.properties.load(ROOT).items() if row["project"] == project]
            selected = u.source_units(available, owners)
            self.assertEqual(len(selected), size)
            self.assertTrue(all(set(item["owners"]) <= set(owners) for item in selected.values()))
        available["shared"] = dict(owners=["a", "b"])
        self.assertEqual(list(u.source_units(available, ["b", "a"])), ["shared"])
        with self.assertRaisesRegex(ValueError, "without proof units"):
            u.source_units(available, ["a", "unknown"])

    def test_bound_source_and_empty_selection(self):
        args = SimpleNamespace(command="plan", repository="example", checkout=self.base, base=None,
                               commit="a"*40, theorem=[], query=[], output=self.base/"out",
                               receipt=None, receipt_sha256=None)
        source = dict(recheck=["metis-principal", "metis-settlement"], fallback=True, impact="unknown")
        with patch.object(u, "revision", return_value="b"*40), patch(
                "tools.reports.upstream_run.prepare", return_value=dict(source=source)):
            result = u.run(ROOT, args)
            self.assertTrue(result["source"]["fallback"])
            self.assertEqual(result["formal_revision"], "b"*40)
            self.assertIn("Metis/equivalence", result["units"])
            self.assertEqual(len(result["units"]), 4)
            source["recheck"] = []
            self.assertEqual(u.run(ROOT, args)["units"], {})
            args.command = "verify"
            with self.assertRaisesRegex(ValueError, "no registered proof units"):
                u.run(ROOT, args)
            self.assertFalse(args.output.exists())

    def test_plan_and_reuse(self):
        self.assertEqual(u.decide(self.binding, self.old, self.base)[0], "candidate")
        self.assertEqual(u.decide(self.binding, self.old, self.base, live=True)[0], "reuse")
        for override in ({"owners":["goat-settlement"]}, {"query":"0"*64},
                         {"versions":{}}, {"files":{"IR":"b"*64}}):
            with self.subTest(override=override):
                self.assertEqual(u.decide(self.binding | override, self.old, self.base, live=True)[0], "run")

    def test_missing_and_replaced(self):
        for name in u.QUERY_FILES:
            path = self.base/self.key/name
            raw = path.read_bytes()
            with self.subTest(artifact=name):
                path.unlink()
                self.assertEqual(u.decide(self.binding, self.old, self.base, live=True)[0], "run")
                path.write_bytes(raw+b" ")
                self.assertEqual(u.decide(self.binding, self.old, self.base, live=True)[0], "run")
                path.write_bytes(raw)

    def test_failed_foreign_and_untrusted_receipts(self):
        receipt = self.base/"units.json"
        doc = dict(commit="1"*40, scope=u.SCOPE, controller=u.plan.controller(),
                   units=self.old, status="verified-selection")
        u.verify.write(receipt, doc)
        sha = u.evidence.digest(receipt)
        self.assertEqual(u.baseline(receipt,sha)[0], self.old)
        self.assertFalse(u.baseline(receipt,None)[0])
        for edit in ({"status":"failed"}, {"scope":u.plan.SCOPE}, {"controller":"0"*64}):
            u.verify.write(receipt, doc | edit)
            self.assertFalse(u.baseline(receipt,sha)[0])
            self.assertFalse(u.baseline(receipt,u.evidence.digest(receipt))[0])

    def test_wrong_query_or_lean_audit(self):
        path = self.base/self.key/"result.json"
        original = u.c.read(path)
        for change in ("identity", "missing", "unapproved", "cpc"):
            row = deepcopy(original)
            if change == "identity":
                row["id"] = "Liquidation/symbolic"
            elif change == "missing":
                del row["kernel"]["theorems"]["Meaning.Funding.unsat"]
            elif change == "unapproved":
                row["kernel"]["theorems"]["Meaning.Funding.unsat"] = ["sorryAx"]
            else:
                row["certificate"]["query_sha256"] = "1"*64
            u.verify.write(path, row)
            with self.assertRaises(ValueError):
                u.check_artifacts(self.key,path.parent,self.binding)


if __name__ == "__main__":
    unittest.main()
