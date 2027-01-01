"""Exercise incremental decisions with synthetic receipts and the real property catalog."""
from copy import deepcopy
from hashlib import sha256
import json
import os
import shutil
from pathlib import Path
import subprocess
import sys
from types import SimpleNamespace
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tools.reports import impact, model_inputs, plan, properties, verify
from tools.reports.test_impact import FORMAL, commit, init
from tools.reports.test_properties import stage

BRIDGES = "tools/transitions/kernel/Meaning.lean.in"
FUNDING = "Projects/Hyperliquid/Semantics/Meaning.lean.in"
RULES = "Projects/Hyperliquid/Rules/Meaning.lean"
GOAT = "goat-principal"


class VerificationPlan(unittest.TestCase):
    def setUp(self):
        env = {k:v for k,v in os.environ.items() if not k.startswith("GIT_")}
        env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull, GIT_ALLOW_PROTOCOL="")
        self.enterContext(patch.dict(os.environ, env, clear=True))
        tmp = Path(self.enterContext(TemporaryDirectory()))
        self.root = tmp/"formal"
        init(self.root, FORMAL)
        stage(self.root)
        for name in impact.FRAGMENTS:
            output = self.root/name
            output.parent.mkdir(parents=True, exist_ok=True)
            output.write_bytes((ROOT/name).read_bytes())
        self.base = commit(self.root)
        self.catalog = properties.load(self.root)
        inputs = plan.inputs(self.root, self.base, self.catalog)
        tools = "lean lake make git cargo rustc forge python platform".split()
        self.live = dict(environment={k: "fixture" for k in tools}, proofs={
            k: {n: dict(axioms=["propext"], closure=plan.digest(n)) for n in p["claims"]}
            for k, p in self.catalog.items()})
        self.receipt = tmp/"receipt.json"
        self.graph = b'{"schema":"lean-dependencies/v1","symbols":{},"targets":{}}'
        (tmp/"graph.json").write_bytes(self.graph)
        checks = {}
        for key, prop in self.catalog.items():
            log = (key+" fixture\n").encode()
            (tmp/(key+".log")).write_bytes(log)
            checks[key] = dict(command=prop["command"], exit=0, status="passed", inputs=inputs[key],
                               origin=self.base, action="run",
                               proofs=self.live["proofs"][key], log=sha256(log).hexdigest())
        self.data = dict(graph=sha256(self.graph).hexdigest(), status="passed", scope=plan.SCOPE, commit=self.base, controller=plan.controller(),
                         environment=self.live["environment"], checks=checks)
        self.save(self.data)
        self.expected = sha256(self.receipt.read_bytes()).hexdigest()

    def save(self, data):
        # Recompute the internal checksum so negative cases exercise the semantic checks.
        self.receipt.write_text(json.dumps(dict(data, checksum=plan.digest(data))))

    def change(self, name):
        path = self.root/name
        with path.open("a") as stream:
            stream.write("\n")
        return impact.analyze(self.root, commit(self.root), base=self.base)

    def check(self, info, rerun=None, **kwargs):
        if rerun is None:
            rerun = set(self.catalog)
        result = plan.plan(self.root, info, receipt=self.receipt, **kwargs)
        tasks = result["tasks"]
        self.assertEqual(tasks[0]["id"], "audit")
        self.assertEqual(tasks[0]["action"], "run")
        self.assertCountEqual([t["id"] for t in tasks[1:]], self.catalog.keys())
        self.assertEqual(result["recheck"], len(rerun))
        self.assertEqual(result["reuse"], len(self.catalog)-len(rerun))
        self.assertIn("make check-generated-evidence", result["separate"])
        self.assertIn("make check-all", result["separate"])
        for task in tasks[1:]:
            self.assertEqual(task["needs"], ["audit"])
            self.assertEqual(task["command"], self.catalog[task["id"]]["command"])
            if task["id"] in rerun:
                self.assertEqual(task["action"], "run")
                self.assertNotEqual(task["evidence"], "matched")
            else:
                self.assertEqual(task["action"], "reuse")
                self.assertEqual(task["evidence"], "matched")
        return result

    def test_shared_bridge_template(self):
        info = self.change(BRIDGES)
        bridges = {"goat-settlement", "metis-settlement"}
        self.assertTrue(self.check(info, bridges)["provisional"])
        verified = self.check(info, bridges, live=self.live, expected=self.expected)
        self.assertFalse(verified["provisional"])
        self.check(info, force=True, live=self.live)

    def test_shared_rule_template(self):
        info = self.change(RULES)
        self.check(info, {"hyperliquid-margin", "hyperliquid-liquidation"}, live=self.live)

    def test_individual_property_checks_keep_global_audit_separate(self):
        for profile in ("Margin", "Liquidation"):
            for suffix in ("", "Samples"):
                name = f"Projects/Hyperliquid/Rules/{profile}{suffix}.lean.in"
                with self.subTest(fragment=name):
                    path = self.root/name
                    original = path.read_bytes()
                    info = self.change(name)
                    self.check(info, {"hyperliquid-"+profile.lower()}, live=self.live)
                    # Next comparison still uses the original base commit.
                    path.write_bytes(original)

    def test_mutation_cannot_hide_a_changed_fragment(self):
        info = self.change(FUNDING)
        self.check(info, {"hyperliquid-funding"}, live=self.live)
        # Remove the impact edge. Input hashes still prevent reuse of this task.
        info.update(properties=[], status="unaffected")
        self.check(info, {"hyperliquid-funding"}, live=self.live)

    def test_unrecognized_shared_change_invalidates_inputs(self):
        info = self.change("README.md")
        self.assertEqual(info["status"], "unaffected")
        self.check(info, live=self.live)

    def test_unknown_and_upstream(self):
        info = self.change(BRIDGES)
        self.check(dict(info, status="unknown"), live=self.live)
        self.check(dict(info, repository="GOATNetwork/bitvm-node"), live=self.live)

    def test_model_closures_and_unreviewed_drivers(self):
        # Use the project's real Lean imports. The temporary tree has a synthetic
        # build driver and its own reviewed signature, separate from production.
        for prefix in ("Projects/BitVML2Contracts", "Projects/BitVMNode", "Projects/Metis",
                       "Projects/Hyperliquid", "Composition/BitVM", "Composition/Metis",
                       "Claims", "Lib", "tests"):
            for src in (ROOT/prefix).rglob("*.lean"):
                dst = self.root/src.relative_to(ROOT)
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(src, dst)
        makefile = self.root/"Makefile"
        makefile.write_text("check:\n\ttrue\n")
        self.base = commit(self.root)
        cat, _, imports = impact._snapshot(self.root, self.base)
        record, deps = model_inputs.inspect_tree(impact._git(self.root, "ls-tree", "-rz", self.base),
                                                 cat, imports)
        self.assertEqual(deps.keys(), cat.keys())
        record["builds"] = {record.pop("makefile"):record.pop("drivers")}
        lock = self.receipt.parent/"review.json"
        lock.write_text(json.dumps(record))
        with patch.object(model_inputs, "LOCK", lock):
            baseline = plan.inputs(self.root, self.base, cat)
            for model, consumers in [
                ("Projects/Hyperliquid/Margin/Model.lean",
                 {"hyperliquid-margin", "hyperliquid-liquidation"}),
                ("Composition/BitVM/Machine/Domain.lean", {"goat-principal", "goat-settlement"}),
                ("Projects/Metis/ERC20/Model.lean", {"metis-principal", "metis-settlement"}),
                ("Projects/Hyperliquid/Funding/Model.lean", {"hyperliquid-funding"}),
                ("Makefile", set(cat)),
                ("Composition/Metis/Principal/check.py", set(cat)),
            ]:
                with self.subTest(model=model):
                    path = self.root/model
                    original = path.read_bytes() if path.exists() else None
                    path.write_bytes((original or b"")+b"\n")
                    revision = commit(self.root)
                    target, _, _ = impact._snapshot(self.root, revision)
                    current = plan.inputs(self.root, revision, target)
                    self.assertEqual({k for k in cat if current[k] != baseline[k]}, consumers)
                    if original is None:
                        path.unlink()
                    else:
                        path.write_bytes(original)

    def test_mismatched_target_audit(self):
        info = self.change(FUNDING)
        live = deepcopy(self.live)
        proof = next(iter(live["proofs"][GOAT].values()))
        proof["closure"] = plan.digest("different closure")
        self.check(info, {GOAT, "hyperliquid-funding"}, live=live)
        self.check(info, live=dict(self.live, environment=dict(self.live["environment"], lean="changed")))

    def test_stale_input_or_axioms(self):
        info = self.change(FUNDING)
        for key in ("inputs", "axioms"):
            with self.subTest(key=key):
                data = deepcopy(self.data)
                check = data["checks"][GOAT]
                if key == "inputs":
                    check["inputs"] = plan.digest("old inputs")
                else:
                    next(iter(check["proofs"].values()))["axioms"] = ["Classical.choice"]
                self.save(data)
                self.check(info, {GOAT, "hyperliquid-funding"}, live=self.live)

    def test_missing_claim_or_disallowed_axiom(self):
        info = self.change(FUNDING)
        name = self.catalog[GOAT]["claims"][0]
        for key in ("missing", "axiom"):
            data = deepcopy(self.data)
            proof = data["checks"][GOAT]["proofs"]
            if key == "missing":
                del proof[name]
            else:
                proof[name]["axioms"] = ["sorryAx"]
            self.save(data)
            self.check(info, live=self.live)

    def test_missing_or_changed_log(self):
        info = self.change(FUNDING)
        log = self.receipt.parent/(GOAT+".log")
        original = log.rename(log.with_suffix(".old"))
        log.symlink_to(original)
        self.check(info, live=self.live)
        log.unlink()
        log.write_text("a different run")
        self.check(info, live=self.live)
        log.unlink()
        self.check(info, live=self.live)
        original.rename(log)
        self.receipt.unlink()
        self.check(info, live=self.live)

    def test_receipt_must_belong_to_base_and_controller(self):
        info = self.change(FUNDING)
        for key, value in [("commit", info["commit"]), ("scope", "another-scope"), ("status", "failed"),
                           ("controller", plan.digest("different tools")),
                           ("environment", dict(self.live["environment"], git=""))]:
            with self.subTest(key=key):
                self.save(dict(self.data, **{key: value}))
                self.check(info, live=self.live)
        self.save(self.data)
        self.check(info, expected="0"*64, live=self.live)
        self.receipt.write_text(json.dumps(dict(self.data, checksum="0"*64)))
        self.check(info, live=self.live)

    def test_failed_task_hidden_behind_passed_summary(self):
        info = self.change(FUNDING)
        for key, value in [("status", "failed"), ("command", "make check-metis-transitions"),
                           ("exit", 1), ("exit", False), ("origin", "missing")]:
            with self.subTest(key=key, value=value):
                data = deepcopy(self.data)
                data["checks"][GOAT][key] = value
                self.save(data)
                self.check(info, live=self.live)
        data = deepcopy(self.data)
        del data["checks"][GOAT]
        self.save(data)
        self.check(info, live=self.live)

    def test_incomplete_audit(self):
        info = self.change(FUNDING)
        for incomplete in ({}, {GOAT: self.live["proofs"][GOAT]}, None):
            with self.subTest(proofs=incomplete):
                self.check(info, live=dict(self.live, proofs=incomplete))
        for key in ("inputs", "proofs"):
            with self.subTest(key=key):
                data = deepcopy(self.data)
                del data["checks"][GOAT][key]
                self.save(data)
                self.check(info, live=self.live)

    def recorded(self):
        info = self.change(BRIDGES)
        out = self.receipt.parent/"recorded"
        out.mkdir()
        base = json.loads(self.graph)
        base["targets"] = {n: {"fingerprint":t["closure"]} for proofs in self.live["proofs"].values()
                           for n,t in proofs.items()}
        base["symbols"] = {"Shared": {"fingerprint":"before"}}
        raw = json.dumps(base).encode()
        self.receipt.with_name("graph.json").write_bytes(raw)
        self.save(dict(self.data, graph=sha256(raw).hexdigest()))
        current = deepcopy(self.live)
        name = self.catalog[GOAT]["claims"][0]
        current["proofs"][GOAT][name]["closure"] = plan.digest("new dependency")
        base["targets"][name]["fingerprint"] = current["proofs"][GOAT][name]["closure"]
        base["symbols"]["Shared"]["fingerprint"] = "after"
        (out/"graph.json").write_text(json.dumps(base))
        args = SimpleNamespace(output=out, commit=info["commit"])
        with patch.object(verify, "_env", return_value=current["environment"]), \
             patch.object(verify, "_audit", return_value=current["proofs"]):
            result = verify.audit(self.root, args)
        self.assertFalse((out/"receipt.json").exists())
        return info, name, Path(result["audit"]), result["audit_sha256"]

    def test_recorded_graph_can_add_but_not_discharge_a_check(self):
        info, name, audit, checksum = self.recorded()
        p = self.check(info, {"goat-settlement", "metis-settlement", GOAT},
                       audit=audit, audit_expected=checksum)
        self.assertTrue(p["provisional"])
        self.assertEqual(p["comparison"], "recorded")
        self.assertEqual(p["declarations"]["modified"], ["Shared"])
        self.assertEqual(p["declarations"]["affected"], [name])
        with self.assertRaises(ValueError):
            plan.read_receipt(audit, info["commit"])

    def test_bad_target_graph_triggers_full_plan(self):
        info, name, audit, checksum = self.recorded()
        self.check(info, audit=audit, audit_expected="0"*64)
        self.check(info, audit_expected=checksum)
        self.check(dict(info, commit=self.base), audit=audit)
        audit.with_name("graph.json").write_bytes(b"{}")
        self.check(info, audit=audit, audit_expected=checksum)
        for status in ("pending", "failed"):
            audit.write_text(json.dumps({"status":status}))
            result = self.check(info, audit=audit)
            self.assertIn("target audit is "+status, result["fallback"])
            self.assertNotIn("declarations", result)
        for status in ("pending", "failed"):
            self.receipt.write_text(json.dumps({"status":status}))
            self.assertIn("baseline verification is "+status, self.check(info)["fallback"])

    def test_broken_graph_invalidates_receipt(self):
        info = self.change(BRIDGES)
        (self.receipt.parent/"graph.json").write_bytes(b"{}")
        self.check(info, live=self.live)

    def test_graph_and_proof_must_agree(self):
        info = self.change(BRIDGES)
        graph = json.loads(self.graph)
        name = self.catalog[GOAT]["claims"][0]
        graph["targets"][name] = {"fingerprint": "new"}
        result = self.check(info, {"goat-settlement", "metis-settlement", GOAT},
                            live=dict(self.live, graph=graph))
        self.assertEqual(result["declarations"]["affected"], [name])

    def test_parent_make_flags_cannot_hide_failure(self):
        path = self.receipt.parent/"fail.mk"
        path.write_text("check:\n\t@false\n")
        for key in ("MAKEFLAGS", "GNUMAKEFLAGS", "MFLAGS", "MAKEFILES"):
            for flag in ("n", "i"):
                with self.subTest(key=key, flag=flag), patch.dict(os.environ, {key:flag}):
                    env = verify._make_env(self.base)
                    self.assertNotIn(key, env)
                    self.assertNotEqual(subprocess.run(["make", "-f", str(path)], env=env,
                                                       capture_output=True).returncode, 0)

    def test_runner_replaces_previous_success_on_failure(self):
        info = self.change(FUNDING)
        out = self.receipt.parent/"results"
        args = SimpleNamespace(output=out, base=self.base, commit=info["commit"], full=False,
                               receipt=self.receipt, receipt_sha256=self.expected)
        # Only Git actually runs. The fixtures do not execute any tracked Lean or Make code.
        def invoke(argv, *, stdout, check, **kwargs):
            self.assertEqual(argv, ["make", "check-hyperliquid-funding"])
            self.assertTrue(check)
            self.assertEqual(kwargs["env"]["SHA"], info["commit"])
            self.assertNotIn("MAKEFLAGS", kwargs["env"])
            if outcome == "empty":
                return
            stdout.write(b"captured output\n")
            if outcome == "failure":
                raise subprocess.CalledProcessError(2, argv)

        os.environ["MAKEFLAGS"] = "n"
        out.mkdir()
        (out/"graph.json").write_bytes(self.graph)
        runner = SimpleNamespace(run=invoke, STDOUT=subprocess.STDOUT)
        with patch.object(verify, "subprocess", runner), \
             patch.object(verify, "_env", return_value=self.live["environment"]), \
             patch.object(verify, "_audit", return_value=self.live["proofs"]):
            for failure, error in [("failure", subprocess.CalledProcessError), ("empty", ValueError)]:
                with self.subTest(failure=failure):
                    outcome = "passed"
                    prior = verify.run(self.root, args)
                    self.assertEqual(prior["status"], "passed")
                    self.assertEqual(prior["checks"][GOAT]["origin"], self.base)
                    self.assertEqual(prior["checks"]["hyperliquid-funding"]["origin"], info["commit"])
                    outcome = failure
                    with self.assertRaises(error):
                        verify.run(self.root, args)
                    failed = json.loads((out/"receipt.json").read_bytes())
                    self.assertEqual(failed["status"], "failed")
                    with self.assertRaises(ValueError):
                        plan.read_receipt(out/"receipt.json", info["commit"])


if __name__ == "__main__":
    unittest.main()
