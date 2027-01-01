"""Check source hints against the real property catalog and disposable upstream histories."""
import json
import os
import shutil
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tools.reports import impact, properties, source_scope, upstream_run, upstream_symbols, zf
from tools.reports.test_impact import GATEWAY, NODE, commit, init
from tools.reports.test_properties import stage

GATE = "src/Gateway.sol"
PARSER = "src/libraries/BitvmTxParser.sol"
SPEC = "spec/protocol/bridge.json"
INFO = "hyperliquid/info.py"
SDK = "hyperliquid-dex/hyperliquid-python-sdk"


class Upstream(unittest.TestCase):
    def test_upstream_check_inventory(self):
        catalog = properties.load(ROOT)
        for repo, name in upstream_run.PROJECTS.items():
            with self.subTest(repo=repo):
                pins = {p["sources"][repo] for p in catalog.values() if repo in p["sources"]}
                pin, = pins
                family = {k for k,p in catalog.items() if p["project"] == name}
                one = sorted(family)[0]
                scope = dict(project=name, status="complete", affected=[one])
                data = dict(repository=repo, pins=[pin], commit=pin, base="f"*40, status="unknown",
                            unknown=["unmapped"], properties=[], source_scope=scope)
                request = upstream_run.project_plan("a"*40, data, catalog)
                self.assertEqual(request["source"]["recheck"], [one])
                self.assertEqual(request["source"]["impact"], "unknown")
                self.assertEqual(request["base"], "a"*40)
                for gap in (dict(status="unknown"), dict(unresolved=["missing"])):
                    item = dict(data, source_scope=dict(scope, **gap))
                    result = upstream_run.project_plan("a"*40, item, catalog)
                    self.assertEqual(set(result["source"]["recheck"]), family)
                    self.assertTrue(result["source"]["fallback"])
                for invalid in (dict(base=None),dict(commit="b"*40),dict(pins=[]),
                                dict(source_scope=dict(scope, project="other")),
                                dict(source_scope=dict(scope, affected=["outside"]))):
                    with self.assertRaises(ValueError):
                        upstream_run.project_plan("a"*40, dict(data, **invalid), catalog)

    def test_archive_and_git_must_agree(self):
        import io
        import tarfile
        from hashlib import sha256
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            stage(root)
            tree = root/"src"
            init(tree, GATEWAY)
            (tree/"src").mkdir()
            target = tree/GATE
            target.write_text("before")
            base = commit(tree)
            target.write_text("solidity")
            pin = commit(tree)
            source = dict(repository=GATEWAY, commit=pin, base=base, pins=[pin])
            archive = root/".work/solidity/downloads"/(pin+".tgz")
            archive.parent.mkdir(parents=True)
            for content, valid in [(b"solidity", True), (b"wrong", False)]:
                with tarfile.open(archive, "w:gz") as tar:
                    info = tarfile.TarInfo("repo/"+GATE)
                    info.size = len(content)
                    tar.addfile(info, io.BytesIO(content))
                pins = json.loads((root/"sources.json").read_bytes())
                pins[GATEWAY] = dict(rev=pin,archive_sha256=sha256(archive.read_bytes()).hexdigest())
                (root/"sources.json").write_text(json.dumps(pins))
                catalog = properties.load(root)
                if valid:
                    result = upstream_run.bound_files(root, tree, source, catalog)
                    self.assertIn(GATE, result["paths"])
                    archive.write_bytes(b"corrupt")
                with self.assertRaises(ValueError):
                    upstream_run.bound_files(root, tree, source, catalog)
            with self.assertRaises(ValueError):
                upstream_run.origin(tree, SDK)

    def compare(self, repo, before, edits):
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull, GIT_ALLOW_PROTOCOL="")
        self.enterContext(patch.dict(os.environ, env, clear=True))
        root = Path(self.enterContext(TemporaryDirectory()))
        tree = root/"upstream"
        init(tree, repo)
        stage(root)
        for changes in (before, edits):
            for key, content in changes.items():
                target = tree/key
                target.parent.mkdir(parents=True, exist_ok=True)
                if content is None:
                    target.unlink()
                else:
                    target.write_text(content)
            revision = commit(tree)
        if repo in (GATEWAY, NODE):
            pins = json.loads((root/"sources.json").read_text())
            pins[repo]["rev"] = revision
            (root/"sources.json").write_text(json.dumps(pins))
        # Neither the source nor the worktree is executable input for this operation.
        (tree/next(iter(before))).write_text("dirty worktree")
        report = impact.analyze(root, revision, repository=repo, checkout=tree)
        unknown = set(report["unknown"])
        commands = list(report["commands"])
        result = upstream_symbols.enrich(tree, properties.load(root), report)
        self.assertTrue(unknown.issubset(result["unknown"]))
        self.assertTrue(set(commands) <= set(result["commands"]))
        json.dumps(result, allow_nan=False)
        return result

    def test_interface_and_parser(self):
        interface = "src/interfaces/IGateway.sol"
        src = """import {IGateway} from './interfaces/IGateway.sol';
import {BitvmTxParser} from './libraries/BitvmTxParser.sol';
contract Gateway is IGateway {
    // function bogus() { }
    function settle(GraphData memory d) external {
        require(d.n == BitvmTxParser.K, "function bogus(){");
    }
}"""
        data = "interface IGateway { struct GraphData { uint n; } }"
        parser = "library BitvmTxParser { uint constant K = 1; }"
        result = self.compare(GATEWAY, {GATE: src, interface: data, PARSER: parser}, {
            GATE: src.replace("==", "!="), interface: data.replace("uint", "uint64"),
            PARSER: parser.replace("= 1", "= 2")})
        self.assertEqual(result["status"], "unknown")
        self.assertCountEqual(result["unregistered"], [PARSER, interface])
        names = {item["name"] for item in result["symbols"]}
        self.assertEqual(names, {"Gateway.settle", "IGateway.GraphData", "BitvmTxParser.K"})
        edge = next(e for e in result["dependencies"] if e["path"] == PARSER)
        self.assertEqual(edge["chain"], [GATE, PARSER])
        self.assertEqual(edge["properties"], ["goat-principal", "goat-settlement"])
        self.assertIn(dict(path=GATE, caller="Gateway.settle", callee="BitvmTxParser.K", line=6),
                      edge["references"])

    def test_previous_chain_and_cycle(self):
        src = 'import "./libraries/BitvmTxParser.sol"; contract G { function f() public { g(); } }'
        base = {GATE: src, PARSER: 'import "../Gateway.sol"; function g() {}'}
        result = self.compare(GATEWAY, base, {GATE: 'contract G { function f() public {} }', PARSER: None})
        self.assertIn(PARSER, result["unregistered"])
        self.assertTrue(any(item["name"] == "g" and item["status"] == "removed"
                            and item["after"] is None for item in result["symbols"]))
        self.assertEqual([e["revision"] for e in result["dependencies"] if e["path"] == PARSER],
                         [result["base"]])

    def test_rename_preserves_unchanged_functions(self):
        body = "contract Gateway { function settle() external {} }"
        report = self.compare(GATEWAY, {GATE: body}, {GATE: None, "src/Renamed.sol": body})
        self.assertEqual(report["status"], "unknown")
        self.assertEqual(report["changes"][0]["status"], "R")
        self.assertFalse(report["symbols"])

    def test_no_phantom_deletion_when_import_dropped(self):
        entry = 'import "./libraries/BitvmTxParser.sol"; contract G { function f() public { g(); } }'
        report = self.compare(GATEWAY, {GATE: entry, PARSER: "function g() {}"},
                              {GATE: "contract G { function f() public {} }",
                               PARSER: "function g() {} function h() {}"})
        self.assertIn(PARSER, report["unregistered"])
        self.assertCountEqual([(s["name"], s["status"]) for s in report["symbols"]],
                              [("G.f", "modified"), ("h", "added")])

    def test_rust_crate_and_anchor(self):
        take = "crates/goat/src/transactions/take1.rs"
        helper = "crates/goat/src/shared.rs"
        code = 'use crate::shared::output;\nimpl Take { pub fn build() { output(); } }'
        result = self.compare(NODE, {take: code, helper: 'pub fn output() {}'},
                              {helper: 'pub fn output() { println!(r#"}"#); }'})
        self.assertEqual(result["unregistered"], [helper])
        dep = result["dependencies"][0]
        self.assertEqual(dep["properties"], ["goat-principal"])
        self.assertEqual(dep["chain"], [take, helper])
        self.assertEqual(dep["references"][0]["caller"], "Take.build")
        self.assertEqual(result["symbols"][0]["name"], "output")

    def test_spec_and_transitive_solidity(self):
        case = "contracts/test/FreshERC20Bridge.t.sol"
        fixture = "contracts/test/BridgeFixture.sol"
        src = "contracts/contracts/l1/L1BridgeHub.sol"
        data = {case: 'import {Fixture} from "./BridgeFixture.sol";',
                fixture: 'import "../contracts/l1/L1BridgeHub.sol";',
                src: "contract Hub { constructor() {} }", SPEC: json.dumps({"abi": src, "limit": 32})}
        result = self.compare("metisl2/metis", data, {src: "contract Hub { constructor(uint x) {} }",
                                                     SPEC: json.dumps({"abi": src, "limit": 64})})
        self.assertEqual(result["unregistered"], [src])
        self.assertCountEqual([item["name"] for item in result["symbols"]], ["limit", "Hub.constructor"])
        for chain in [[case, fixture, src], [SPEC, src]]:
            self.assertIn(chain, [e["chain"] for e in result["dependencies"]])

    def test_python_alias_and_no_execution(self):
        helper = "hyperliquid/utils/prices.py"
        code = """from .utils.prices import mark as quote
raise Exception("never execute upstream code")
class Info:
    def __init__(self):
        self.mark = quote(1)
"""
        report = self.compare(SDK, {INFO: code, helper: "def mark(q): return q"},
                              {INFO: code.replace("quote(1)", "quote(2)"),
                               helper: "def mark(q): return 2*q"})
        self.assertEqual(report["unregistered"], [helper])
        self.assertCountEqual([s["name"] for s in report["symbols"]], ["Info.__init__", "mark"])
        dep = next(e for e in report["dependencies"] if e["path"] == helper)
        self.assertEqual(len(dep["properties"]), 3)
        self.assertEqual(dep["references"][0]["line"], 5)

    def test_unknown_syntax_does_not_fabricate_removals(self):
        report = self.compare(GATEWAY, {GATE: "contract G { function f() external {} }"},
                              {GATE: "contract G {"})
        self.assertEqual(report["status"], "unknown")
        self.assertFalse(report["symbols"])
        self.assertTrue(any("Unbalanced" in reason for reason in report["unknown"]))

    def test_unresolved_local_import(self):
        src = 'import "./missing.sol"; contract G { function f() external { g(); } }'
        report = self.compare(GATEWAY, {GATE: src}, {GATE: src.replace("g()", "h()")})
        self.assertEqual(report["status"], "unknown")
        self.assertTrue(any("missing.sol" in reason for reason in report["unknown"]))


class SourceScope(unittest.TestCase):
    def setUp(self):
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull, GIT_ALLOW_PROTOCOL="")
        self.enterContext(patch.dict(os.environ, env, clear=True))
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.tree = self.root/"upstream"
        init(self.tree, GATEWAY)
        stage(self.root)
        driver = Path(source_scope.DRIVERS["goat"][0])
        self.driver = self.root/driver
        self.driver.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(ROOT/driver, self.driver)
        for name, text in {
            GATE: 'import "./libraries/BitvmTxParser.sol"; contract G { function f() public { g(); } }',
            PARSER: "function g() {}",
            "foundry.toml": '[profile.default]\nsrc="src"\n',
            "foundry.lock": "{}",
        }.items():
            path = self.tree/name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        self.initial = commit(self.tree)
        pins = json.loads((self.root/"sources.json").read_text())
        pins[GATEWAY]["rev"] = self.initial
        (self.root/"sources.json").write_text(json.dumps(pins))

    def compare(self):
        data = impact.analyze(self.root, commit(self.tree), base=self.initial, repository=GATEWAY, checkout=self.tree)
        result = zf.source_impact(self.root, self.tree, data)
        json.dumps(result, allow_nan=False)
        return result

    def test_both_snapshots_exclude_only_outside_staging(self):
        script = self.tree/"script/Example.sol"
        script.parent.mkdir()
        script.write_text("contract Use {}")
        data = self.compare()
        self.assertEqual(data["status"], "unknown")
        scope = data["source_scope"]
        self.assertEqual(scope["status"], "complete", scope)
        self.assertEqual(scope["affected"], [])
        self.assertEqual(scope["excluded"], ["script/Example.sol"])
        self.assertEqual(len(scope["endpoints"]), 2)
        old, new = scope["endpoints"]
        self.assertEqual(old["digest"], new["digest"])

    def test_indirect_input_and_unmapped_staged_file(self):
        (self.tree/PARSER).write_text("function g() { return; }")
        (self.tree/"src/Other.sol").write_text("library Other {}")
        scope = self.compare()["source_scope"]
        self.assertEqual(scope["status"], "complete", scope)
        self.assertEqual(scope["unregistered"], [PARSER])
        self.assertCountEqual(scope["inputs"], [PARSER, "src/Other.sol"])
        self.assertEqual(scope["affected"], ["goat-principal", "goat-settlement"])
        self.assertFalse(scope["excluded"])

    def test_cross_boundary_import_never_exempted(self):
        (self.tree/GATE).write_text('import "../outside.sol"; contract G { function f() public {} }')
        (self.tree/"outside.sol").write_text("contract Outside {}")
        scope = self.compare()["source_scope"]
        self.assertEqual(scope["status"], "unknown")
        self.assertIn("outside.sol", scope["unresolved"])
        self.assertFalse(scope["excluded"])

    def test_changed_driver_and_controls_force_fallback(self):
        (self.tree/"foundry.toml").write_text('[profile.default]\nsrc="alt"')
        scope = self.compare()["source_scope"]
        self.assertEqual(scope["status"], "unknown")
        self.assertFalse(scope["excluded"])
        self.driver.write_text("raise RuntimeError('never run')")
        (self.tree/"example.sol").write_text("contract Example {}")
        scope = self.compare()["source_scope"]
        self.assertEqual(scope["status"], "unknown")
        self.assertIn("example.sol", scope["unresolved"])
        self.assertTrue(any("consumer" in note for note in scope["reasons"]))

    def test_missing_anchor_and_partial_diff(self):
        (self.tree/GATE).unlink()
        data = self.compare()
        scope = data["source_scope"]
        self.assertEqual(scope["status"], "unknown")
        self.assertIn(GATE, scope["unresolved"])
        data["changes"].clear()
        scope = source_scope.analyze(self.tree, properties.load(self.root), data, root=self.root)
        self.assertEqual(scope["status"], "unknown")
        self.assertTrue(any("Diff" in note for note in scope["reasons"]))

    def test_renamed_file_crosses_staging_boundary(self):
        old = self.tree/"script/Test.sol"
        old.parent.mkdir()
        old.write_text("contract Added {}")
        self.initial = commit(self.tree)
        pins = json.loads((self.root/"sources.json").read_text())
        pins[GATEWAY]["rev"] = self.initial
        (self.root/"sources.json").write_text(json.dumps(pins))
        old.rename(self.tree/"src/Test.sol")
        scope = self.compare()["source_scope"]
        self.assertEqual(scope["status"], "complete", scope)
        self.assertEqual(scope["inputs"], ["src/Test.sol"])
        self.assertEqual(scope["excluded"], ["script/Test.sol"])
        self.assertEqual(scope["affected"], ["goat-principal", "goat-settlement"])

    def test_unreviewed_python_closure_and_layout(self):
        for name in source_scope.SDK_INPUTS | source_scope.SDK_OUTSIDE:
            module = self.tree/name
            module.parent.mkdir(parents=True, exist_ok=True)
            module.write_text("# not an approved SDK module")
        revision = commit(self.tree)
        tree = source_scope._inventory(self.tree, revision)
        with self.assertRaisesRegex(ValueError, "API closure"):
            source_scope._sdk(self.tree, tree)
        tree["hyperliquid/api/__init__.py"] = tree[INFO]
        with self.assertRaisesRegex(ValueError, "package layout"):
            source_scope._sdk(self.tree, tree)

    def test_staged_metis_vectors_and_external_file(self):
        self.assertTrue(source_scope._selector("metis", "spec/testvectors/bridge/asset.json"))
        self.assertTrue(source_scope._selector("metis", "contracts/script/Deploy.sol"))
        self.assertFalse(source_scope._selector("metis", "spec/testvectors/bridge-v2/asset.json"))

    def test_archive_metadata_is_not_documentation(self):
        (self.tree/".gitattributes").write_text("src/Gateway.sol export-ignore\n")
        scope = self.compare()["source_scope"]
        self.assertEqual(scope["status"], "unknown")
        self.assertFalse(scope["excluded"])


if __name__ == "__main__":
    unittest.main()
