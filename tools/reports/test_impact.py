"""Check commit impact against the real catalog using disposable, offline histories."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tools.reports import evidence, impact, properties
from tools.reports.test_properties import stage

FORMAL = "ProjectZKM/ziren-formal"
GATEWAY = "GOATNetwork/bitvm-L2-contracts"
NODE = "GOATNetwork/bitvm-node"
GATEWAY_V1 = "contract Gateway { function amount() external pure returns (uint) { return 1; } }"
GATEWAY_V2 = GATEWAY_V1.replace("return 1", "return 2")


def git(directory, *args):
    return subprocess.run(["git", "-c", "core.hooksPath=" + os.devnull, *args], cwd=directory,
                          check=True, text=True, capture_output=True).stdout.strip()


def init(directory, name):
    directory.mkdir()
    git(directory, "init", "-q", "--object-format=sha1")
    git(directory, "remote", "add", "origin", f"https://github.com/{name}.git")


def commit(directory):
    git(directory, "add", "-A")
    git(directory, "-c", "user.name=test", "-c", "user.email=test@example.invalid",
        "commit", "-qm", "fixture")
    return git(directory, "rev-parse", "HEAD")


class Impact(unittest.TestCase):
    def setUp(self):
        # Never inherit a caller's checkout, commit hooks, filters or fetch configuration.
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull, GIT_ALLOW_PROTOCOL="")
        self.enterContext(patch.dict(os.environ, env, clear=True))
        tmp = Path(self.enterContext(TemporaryDirectory()))
        self.root, self.checkout = tmp/"formal", tmp/"upstream"
        init(self.root, FORMAL)
        stage(self.root)
        lib = self.root/"Lib"
        lib.mkdir(exist_ok=True)
        for name in ("Simulation.lean", "Execution.lean"):
            (lib/name).write_bytes((ROOT/"Lib"/name).read_bytes())
        self.catalog = properties.load(self.root)
        self.initial = commit(self.root)

    def change(self, name):
        with (self.root/name).open("a") as file:
            file.write("\n")
        return commit(self.root)

    def affected(self, result, *expected):
        self.assertEqual(result["status"], "affected", result)
        self.assertCountEqual([p["id"] for p in result["properties"]], expected)
        for row in result["properties"]:
            self.assertEqual(row["command"], self.catalog[row["id"]]["command"])
            self.assertTrue(row["reasons"])
            prop = self.catalog[row["id"]]
            self.assertCountEqual(row["invalidated"], prop["claims"] + evidence.inventory(prop["profile"]))
        json.dumps(result, allow_nan=False)

    def unknown(self, result):
        self.assertEqual(result["status"], "unknown", result)
        self.assertTrue(result["unknown"])

    def cli(self, *args, code=0):
        result = subprocess.run([sys.executable, ROOT/"zf", "--root", self.root, "impact", *args],
                                text=True, capture_output=True)
        self.assertEqual(result.returncode, code, result.stderr+result.stdout[:240])
        return result.stdout

    def test_cli_recheck_scope(self):
        current = self.change("Projects/Hyperliquid/Rules/Model.lean")
        data = json.loads(self.cli("--commit", current[:10], "--base", self.initial, "--json"))
        self.affected(data, "hyperliquid-liquidation", "hyperliquid-margin")
        self.assertIn("make check-generated-evidence", data["commands"])
        for p in data["properties"]:
            profile = self.catalog[p["id"]]["profile"]
            tasks = p["obligations"]
            self.assertEqual(tasks["certificates"], [profile+"/samples", profile+"/symbolic"])
            self.assertEqual(len(tasks["solver"]), 8)
            self.assertEqual(len(tasks["witness_replay"]), 2)
        text = self.cli("--commit", current)
        for token in ("make check-hyperliquid-margin", "Margin/symbolic", "Liquidation/samples",
                      self.initial, "Projects/Hyperliquid/Rules/Model.lean"):
            self.assertIn(token, text)
        missing = json.loads(self.cli("--commit", "e"*40, "--json", code=1))
        self.unknown(missing)

    def test_cli_upstream_and_unbound_origin(self):
        source, _ = self.upstream(GATEWAY, "src/Gateway.sol")
        source.write_text(GATEWAY_V2)
        args = ("--checkout", self.checkout, "--repository", GATEWAY,
                "--commit", commit(self.checkout), "--json")
        result = json.loads(self.cli(*args))
        self.affected(result, "goat-principal", "goat-settlement")
        self.assertEqual([s["name"] for s in result["symbols"]], ["Gateway.amount"])
        self.assertEqual(result["unregistered"], [])
        git(self.checkout, "remote", "remove", "origin")
        self.unknown(json.loads(self.cli(*args, code=1)))

    def test_cli_upstream_indirect_only(self):
        init(self.checkout, GATEWAY)
        gate = self.checkout/"src/Gateway.sol"
        gate.parent.mkdir()
        gate.write_text('import "./Helper.sol"; contract Gateway {\n'
                        '    function settle() external pure returns (uint) { return Helper.value(); }\n}')
        helper = gate.parent/"Helper.sol"
        original = "library Helper { function value() internal pure returns (uint) { return 1; } }"
        helper.write_text(original)
        initial = commit(self.checkout)
        self.pin_source(GATEWAY, initial)
        helper.write_text(original.replace("return 1", "return 2"))
        args = ("--checkout", self.checkout, "--repository", GATEWAY, "--commit", commit(self.checkout))
        result = json.loads(self.cli(*args, "--json", code=1))
        self.unknown(result)
        self.assertIn("Unmapped upstream file: src/Helper.sol", result["unknown"])
        self.assertEqual(result["unregistered"], ["src/Helper.sol"])
        rows = {p["id"]: p for p in result["properties"]}
        self.assertEqual(set(rows), {"goat-principal", "goat-settlement"})
        for pid, row in rows.items():
            self.assertIn(row["command"], result["commands"])
            self.assertCountEqual(row["obligations"]["public_theorems"], self.catalog[pid]["claims"])
        self.assertEqual(rows["goat-principal"]["obligations"]["solver"], [])
        self.assertIn("Goat/equivalence", rows["goat-settlement"]["obligations"]["certificates"])
        self.assertIn("Goat/equivalence/z3", rows["goat-settlement"]["obligations"]["solver"])
        self.assertIn("Goat/rollback", rows["goat-settlement"]["obligations"]["witness_replay"])
        text = self.cli(*args, code=1)
        for token in ("src/Gateway.sol -> src/Helper.sol", "Gateway.settle -> Helper.value",
                      "src/Gateway.sol#L2", "Unknown", "make check-generated-evidence"):
            self.assertIn(token, text)

        # A direct edit to the registered file must select the same rechecks.
        self.pin_source(GATEWAY, args[-1])
        gate.write_text(gate.read_text().replace("Helper.value()", "Helper.value() + 1"))
        direct = json.loads(self.cli(*args[:-1], commit(self.checkout), "--json"))
        self.affected(direct, "goat-principal", "goat-settlement")
        self.assertEqual(direct["commands"], result["commands"])
        for item in direct["properties"]:
            for field in ("invalidated", "obligations"):
                self.assertEqual(item[field], rows[item["id"]][field])

    def test_cli_unparseable_upstream(self):
        source, _ = self.upstream(GATEWAY, "src/Gateway.sol")
        source.write_text("contract Gateway {")
        args = ("--checkout", self.checkout, "--repository", GATEWAY, "--commit", commit(self.checkout))
        report = json.loads(self.cli(*args, "--json", code=1))
        self.unknown(report)
        self.assertTrue(any("Unbalanced" in reason for reason in report["unknown"]))
        self.assertFalse(report["symbols"])
        self.assertEqual(len(report["properties"]), 2)
        self.assertTrue(any("Incomplete" in message for message in report["warnings"]))

    def test_missing_parent_is_not_a_root(self):
        current = self.change("Claims/MetisPrincipal.lean")
        # A shallow boundary retains the parent header but has no parent object.
        clone = self.checkout
        subprocess.run(["git", "clone", "--depth=1", "--no-local", "--quiet", self.root, clone],
                       env=dict(os.environ, GIT_ALLOW_PROTOCOL="file"), check=True)
        data = impact.analyze(clone, current)
        self.unknown(data)
        self.assertEqual(data["base"], self.initial)

    def test_initial_commit(self):
        result = impact.analyze(self.root, self.initial)
        self.affected(result, *self.catalog)
        self.assertIsNone(result["base"])
        self.assertEqual({c["status"] for c in result["changes"]}, {"A"})

    def test_historical_rules_and_explicit_range(self):
        first = self.change("Composition/BitVM/Transitions/rules.json")
        second = self.change("Claims/MetisPrincipal.lean")
        result = impact.analyze(self.root, first)
        self.affected(result, "goat-settlement")
        self.assertEqual((result["repository"], result["commit"], result["base"]),
                         (FORMAL, first, self.initial))
        self.affected(impact.analyze(self.root, second), "metis-principal")
        self.affected(impact.analyze(self.root, second, base=self.initial),
                      "goat-settlement", "metis-principal")
        self.assertEqual(git(self.root, "rev-parse", "HEAD"), second)
        self.assertFalse(git(self.root, "status", "--porcelain"))

    def test_shared_inputs(self):
        for name, expected in [
            ("Lib/Simulation.lean", ["goat-settlement", "metis-settlement"]),
            # Simulation imports Execution. Both Metis properties also reach it via ERC20.Model.
            ("Lib/Execution.lean", ["goat-settlement", "metis-settlement", "metis-principal"]),
            ("Projects/Metis/ERC20/Model.lean", ["metis-settlement", "metis-principal"]),
            ("Projects/Hyperliquid/Rules/Model.lean", ["hyperliquid-margin", "hyperliquid-liquidation"]),
            ("Projects/Hyperliquid/rules.json", ["hyperliquid-margin", "hyperliquid-liquidation",
                                                "hyperliquid-funding"]),
        ]:
            with self.subTest(name=name):
                self.affected(impact.analyze(self.root, self.change(name)), *expected)

    def test_query_fragment_boundaries(self):
        for name, profiles in impact.FRAGMENTS.items():
            path = self.root/name
            path.parent.mkdir(parents=True, exist_ok=True)
            keys = [key for key, p in self.catalog.items() if p["profile"] in profiles]
            self.affected(impact.analyze(self.root, self.change(name)), *keys)
        # A genuinely shared tool must still reach all five profiles.
        self.assertEqual(impact.FRAGMENTS["tools/transitions/kernel/Meaning.lean.in"], {"Goat", "Metis"})

    def test_shared_verification_tools(self):
        (self.root/"tools/solvers").mkdir(parents=True, exist_ok=True)
        pipeline = self.change("tools/solvers/fixture.py")
        profiled = [key for key, record in self.catalog.items() if record["profile"] is not None]
        self.affected(impact.analyze(self.root, pipeline), *profiled)
        build = self.change("Makefile")
        self.affected(impact.analyze(self.root, build), *self.catalog)

    def test_unrelated(self):
        result = impact.analyze(self.root, self.change("README.md"))
        self.assertEqual(result["status"], "unaffected", result)
        self.assertFalse(result["properties"])
        self.assertFalse(result["unknown"])

    def test_missing_history(self):
        current = self.change("README.md")
        missing = "d" * 40
        self.unknown(impact.analyze(self.root, missing))
        self.unknown(impact.analyze(self.root, current, base=missing))
        with self.assertRaises(ValueError):
            impact.analyze(self.root, current, checkout=self.root)

    def test_broken_target_still_reports_old_bindings(self):
        old = "Composition/Metis/Principal/Proofs.lean"
        new = "Composition/Metis/Principal/Proofs renamed.lean"
        removed = "Claims/GoatPrincipal.lean"
        (self.root/old).rename(self.root/new)
        (self.root/removed).unlink()
        result = impact.analyze(self.root, commit(self.root))
        self.unknown(result)
        self.assertCountEqual([p["id"] for p in result["properties"]], ["metis-principal", "goat-principal"])
        changes = {c["path"]: c for c in result["changes"]}
        self.assertEqual(changes[new]["status"], "R")
        self.assertEqual(changes[new]["old_path"], old)
        self.assertEqual(changes[removed]["status"], "D")

    def test_removed_catalog(self):
        registry = self.root/"registry/properties"
        (registry/"goat.json").unlink()
        current = commit(self.root)
        self.affected(impact.analyze(self.root, current), "goat-settlement", "goat-principal")
        for path in registry.glob("*.json"):
            path.unlink()
        self.unknown(impact.analyze(self.root, commit(self.root)))

    def test_source_version_change(self):
        current = self.pin_source(NODE, "a"*40)
        self.affected(impact.analyze(self.root, current), "goat-principal")

    def test_archive_not_worktree(self):
        # Neither the Python in a historical audit nor the current uncommitted
        # catalog should participate in loading a committed snapshot.
        audit = self.root/"Composition/Metis/Principal/check.py"
        audit.write_text("Non-executable audit text: Claims/MetisPrincipal.lean #print axioms\n")
        current = commit(self.root)
        manifest = self.root/"registry/properties/metis.json"
        manifest.write_text("incomplete")
        self.affected(impact.analyze(self.root, current), "metis-principal")
        self.assertEqual(manifest.read_text(), "incomplete")

    def upstream(self, name, path, *, pin=True):
        init(self.checkout, name)
        source = self.checkout/path
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_text("pub fn amount() -> u64 { 1 }" if path.endswith(".rs") else GATEWAY_V1)
        initial = commit(self.checkout)
        if pin:
            self.pin_source(name, initial)
        return source, initial

    def pin_source(self, name, revision):
        pins = self.root/"sources.json"
        sources = json.loads(pins.read_bytes())
        sources[name]["rev"] = revision
        pins.write_text(json.dumps(sources))
        return commit(self.root)

    def analyze_upstream(self, name):
        return impact.analyze(self.root, commit(self.checkout), repository=name, checkout=self.checkout)

    def test_upstream_shared_location(self):
        source, initial = self.upstream(GATEWAY, "src/Gateway.sol")
        source.write_text(GATEWAY_V2)
        result = self.analyze_upstream(GATEWAY)
        self.affected(result, "goat-principal", "goat-settlement")
        self.assertEqual(result["base"], initial)
        self.assertEqual(result["repository"], GATEWAY)
        self.assertEqual(result["pins"], [initial])
        self.assertTrue(result["warnings"])

    def test_upstream_line_anchors(self):
        source, _ = self.upstream(NODE, "crates/goat/src/transactions/take1.rs")
        source.unlink()
        self.affected(self.analyze_upstream(NODE), "goat-principal")

    def test_upstream_pin_mismatch(self):
        source, _ = self.upstream(GATEWAY, "src/Gateway.sol", pin=False)
        source.write_text(GATEWAY_V2)
        result = self.analyze_upstream(GATEWAY)
        self.unknown(result)
        self.assertCountEqual([p["id"] for p in result["properties"]], ["goat-settlement", "goat-principal"])
        (self.checkout/"README.md").write_text("documentation\n")
        self.unknown(self.analyze_upstream(GATEWAY))

    def test_upstream_unrelated_at_pinned_commit(self):
        self.upstream(GATEWAY, "src/Gateway.sol", pin=False)
        (self.checkout/"README.md").write_text("documentation\n")
        current = commit(self.checkout)
        self.pin_source(GATEWAY, current)
        result = impact.analyze(self.root, current, repository=GATEWAY, checkout=self.checkout)
        self.assertEqual(result["status"], "unaffected", result)
        self.assertFalse(result["properties"])

    def test_upstream_unregistered(self):
        repo = "other/bridge"
        self.upstream(repo, "src/Gateway.sol", pin=False)
        (self.checkout/"README.md").write_text("documentation\n")
        self.unknown(self.analyze_upstream(repo))

    def test_upstream_unmapped_code(self):
        gateway, _ = self.upstream(GATEWAY, "src/Gateway.sol")
        gateway.write_text(GATEWAY_V2)
        (self.checkout/"src/Helper.sol").write_text("library Helper {}")
        result = self.analyze_upstream(GATEWAY)
        self.unknown(result)
        self.assertCountEqual([p["id"] for p in result["properties"]], ["goat-settlement", "goat-principal"])

    def test_upstream_wrong_checkout(self):
        source, _ = self.upstream(GATEWAY, "src/Gateway.sol")
        source.write_text(GATEWAY_V2)
        self.unknown(self.analyze_upstream(NODE))


if __name__ == "__main__":
    unittest.main()
