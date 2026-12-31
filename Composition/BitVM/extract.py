"""Structural projection of the Gateway's withdrawal paths from solc JSON ASTs."""
import json


def require(condition, where):
    if not condition:
        raise ValueError(f"Unsupported settlement syntax in {where}")


def term(e):
    """A small closed vocabulary for the expressions retained in this slice."""
    match e["nodeType"]:
        case "Identifier":
            return e["name"]
        case "Literal":
            return e["value"]
        case "ElementaryTypeNameExpression":
            return e["typeName"]["name"]
        case "MemberAccess":
            return (term(e["expression"]), e["memberName"])
        case "IndexAccess":
            return ("get", term(e["baseExpression"]), term(e["indexExpression"]))
        case "FunctionCall":
            return (term(e["expression"]), *(term(a) for a in e["arguments"]))
        case "BinaryOperation":
            return (e["operator"], term(e["leftExpression"]), term(e["rightExpression"]))
        case "Assignment":
            return (e["operator"], term(e["leftHandSide"]), term(e["rightHandSide"]))
        case _:
            raise ValueError(f"Unsupported expression {e['nodeType']}")


def functions(out, source, contract):
    ast = json.loads((out / f"{source}.sol/{contract}.json").read_text())["ast"]
    c, = (n for n in ast["nodes"] if n.get("name") == contract)
    return {n["name"]: n for n in c["nodes"] if n["nodeType"] == "FunctionDefinition"}


def steps(function):
    return function["body"]["statements"]


def binding(s):
    decl, = s["declarations"]
    return decl["name"], term(s["initialValue"])


def packing(parser, fields):
    init, ret = steps(parser["_computeTxid"])
    name, (fn, *args) = binding(init)
    require(name == "rawTx" and fn == ("abi", "encodePacked") and ret["nodeType"] == "Return"
            and term(ret["expression"]) == ("_hash256", name), "_computeTxid")
    hash_ret, = steps(parser["_hash256"])
    require(hash_ret["nodeType"] == "Return" and term(hash_ret["expression"]) ==
            ("sha256", (("abi", "encodePacked"), ("sha256", "raw"))), "_hash256")
    require(all(owner == "bitcoinTx" for owner, _ in args), "packed transaction")
    return [fields[field] for _, field in args]


def entry(gateway, function, raw_tx, tx_proof, event):
    post = steps(gateway["postGraphData"])
    stores = [term(s["expression"]) for s in post if s["nodeType"] == "ExpressionStatement"
              and s["expression"]["nodeType"] == "Assignment"]
    require(("=", ("get", "graphDataMap", "graphId"), "graphData") in stores, "graph storage")
    fn = gateway[function]
    modifier, = fn["modifiers"]
    init, dispatch = steps(fn)
    require(modifier["modifierName"]["name"] == "onlyCommittee"
            and binding(init) == ("graphData", ("get", "graphDataMap", "graphId")), "entry")
    call, graph, tx, proof, (owner, key), happy = term(dispatch["expression"])
    require((call, graph, tx, proof, owner, happy) ==
            ("_finalizeWithdraw", "graphId", raw_tx, tx_proof, "graphData", event),
            "dispatch")
    return key


def revert_if(s):
    require(s["nodeType"] == "IfStatement" and not s.get("falseBody"), "revert guard")
    body = s["trueBody"]
    if body["nodeType"] == "Block":
        body, = body["statements"]
    require(body["nodeType"] == "RevertStatement", "revert")
    return term(s["condition"])


def actions(fn):
    # Resolve the local aliases that select the withdrawal, peg-in and graph.
    wd, instance, peg, graph, status, binding_guard, txid, equal, inclusion, a, b, reward, pay, emit = steps(fn)
    require([binding(s) for s in [wd, instance, peg, graph, txid, reward]] == [
        ("withdrawData", ("get", "withdrawDataMap", "graphId")),
        ("instanceId", ("withdrawData", "instanceId")),
        ("peginData", ("get", "peginDataMap", "instanceId")),
        ("graphData", ("get", "graphDataMap", "graphId")),
        ("takeTxid", (("BitvmTxParser", "_computeTxid"), "rawTakeTx")),
        ("rewardAmountSats", ("_operatorReward", ("peginData", "peginAmountSats")))], "aliases")
    require(term(emit["condition"]) == "happyPath", "event dispatch")
    guard = {
        ("!=", ("withdrawData", "status"), ("WithdrawStatus", "Processing")): "processing",
        ("||", ("==", ("graphData", "peginTxid"), ("bytes32", "0")),
         ("!=", ("graphData", "peginTxid"), ("withdrawData", "peginTxid"))): "pegMatch",
        ("!=", "takeTxid", "expectedTxid"): "txMatch",
    }
    effect = {
        ("_verifyMerkleInclusion", "takeProof", "takeTxid", "false"): "verified",
        ("=", ("peginData", "status"), ("PeginStatus", "Claimed")): "claim",
        ("=", ("withdrawData", "status"), ("WithdrawStatus", "Complete")): "complete",
        ("_safeTransfer", "pegBTC", ("withdrawData", "operatorAddress"),
         ("_amountFromSats", "rewardAmountSats")): "pay",
    }
    return (["committee"] + [guard[revert_if(s)] for s in (status, binding_guard, equal)]
            + [effect[term(s["expression"])] for s in (inclusion, a, b, pay)])


UNHAPPY = "finishWithdrawUnhappyPath", "rawTake2Tx", "take2Proof", "false"
HAPPY = "finishWithdrawHappyPath", "rawTake1Tx", "take1Proof", "true"


def project_happy(out):
    """The happy path differs from the unhappy one in the selected field and event."""
    selector = entry(functions(out, "Gateway", "GatewayUpgradeable"), *HAPPY)
    return "\n".join([
        "-- Generated by Composition/BitVM/check.py from the pinned solc AST.",
        "import Composition.BitVM.Extraction", "", "namespace Composition.BitVM.Happy", "",
        "/-- The posted field passed to the shared `_finalizeWithdraw`. -/",
        f"def expected : Field := .{selector}", "", "end Composition.BitVM.Happy", ""])


def project(out, bindings):
    gateway = functions(out, "Gateway", "GatewayUpgradeable")
    parser = functions(out, "BitvmTxParser", "BitvmTxParser")
    data = {"part": {}, "field": {}, "txid": {}}
    for line in bindings.splitlines():
        group, key, value = line.split()
        if group in ("array", "row"):  # used by entries.py
            continue
        require(key not in data[group], "duplicate Rust field")
        data[group][key] = value
    roles = {k: data["txid"][v] for k, v in data["field"].items() if v in data["txid"]}
    parts = packing(parser, data["part"])
    route = actions(gateway["_finalizeWithdraw"])
    selector = entry(gateway, *UNHAPPY)
    require(selector in roles, "unmapped GraphData field")
    lines = ["-- Generated by Composition/BitVM/check.py from the pinned Rust and solc ASTs.",
             "import Composition.BitVM.Domain", "", "namespace Composition.BitVM", "",
             "def role {w v : Nat} : Field → _root_.BitVM.Graph.Tx w v"]
    lines.extend(f"  | .{key} => .{role}" for key, role in roles.items())
    lines += ["", f"def expected : Field := .{selector}"]
    for name, ty, items in [("packed", "Part", parts), ("route", "Action", route)]:
        values = ", ".join("." + v for v in items)
        lines += ["", f"def {name} : List {ty} :=", f"  [{values}]"]
    return "\n".join(lines + ["", "end Composition.BitVM", ""])
