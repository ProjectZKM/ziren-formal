"""Check source hints against the real property catalog and disposable upstream histories."""
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tools.reports import impact, properties, upstream_symbols
from tools.reports.test_impact import GATEWAY, NODE, commit, init
from tools.reports.test_properties import stage

GATE = "src/Gateway.sol"
PARSER = "src/libraries/BitvmTxParser.sol"
SPEC = "spec/protocol/bridge.json"
INFO = "hyperliquid/info.py"
SDK = "hyperliquid-dex/hyperliquid-python-sdk"


class Upstream(unittest.TestCase):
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


if __name__ == "__main__":
    unittest.main()
