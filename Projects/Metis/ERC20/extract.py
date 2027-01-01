"""Project selected typed Solidity guards and layout fields into Lean."""
import json
import subprocess
import tomllib

from stage import check

TEST = "test/FreshERC20Bridge.t.sol"
CASES = ["testPrincipalRoundTripAndRealSpenders", "testRetiredDisabledDepositCancelRefundAndReplay"]


def compile_ast(repo, solc):
    profile = tomllib.loads((repo / "foundry.toml").read_text())["profile"]["default"]
    check(profile["solc"] == "0.8.39" and profile["evm_version"] == "amsterdam", "Unexpected compiler profile")
    request = dict(language="Solidity", sources={TEST: {"urls": [TEST]}}, settings=dict(
        remappings=profile["remappings"], evmVersion=profile["evm_version"], experimental=profile["experimental"],
        outputSelection={"*": {"": ["ast"]}}))
    data = json.loads(subprocess.check_output([solc, "--base-path", ".", "--standard-json"],
                                             cwd=repo, text=True, input=json.dumps(request)))
    for error in data.get("errors", []):
        check(error["severity"] != "error", error["formattedMessage"])
    return {k: v["ast"] for k, v in data["sources"].items() if not k.startswith("dependencies/")}


def nodes(tree, kind):
    if isinstance(tree, dict):
        if tree.get("nodeType") == kind:
            yield tree
        tree = tree.values()
    elif not isinstance(tree, list):
        return
    for child in tree:
        yield from nodes(child, kind)


def body(ast, contract, function):
    fn, = (f for c in nodes(ast, "ContractDefinition") if c["name"] == contract
           for f in c["nodes"] if f["nodeType"] == "FunctionDefinition" and f["name"] == function)
    return fn["body"]["statements"]


def calls(tree, name):
    for n in nodes(tree, "FunctionCall"):
        f = n["expression"]
        if f.get("memberName", f.get("name")) == name:
            yield n["arguments"]


def one(tree, name):
    args, = calls(tree, name)
    return args


def path(x):
    if x["nodeType"] == "Identifier":
        return x["name"]
    if x["nodeType"] == "MemberAccess":
        return path(x["expression"]) + "." + x["memberName"]
    raise ValueError(f"Unsupported field {x['nodeType']}")


def expr(x, enums):
    """Only unsigned comparisons, well-bounded casts, boolean connectives and tag packing."""
    kind = x["nodeType"]
    if kind in ("Identifier", "MemberAccess"):
        return path(x)
    if kind == "Literal" and x["kind"] == "number":
        return str(int(x["value"], 0))
    if kind == "TupleExpression":
        inner, = x["components"]
        return expr(inner, enums)
    if kind == "FunctionCall" and x["kind"] == "typeConversion":
        arg, = x["arguments"]
        target = x["expression"]["typeName"]["name"]
        if target == "address" and arg.get("value") == "0":
            return "0"
        if target == "uint8":
            enum, tag = path(arg).split(".")
            return str(enums[enum].index(tag))
        check(target == "uint256" and arg["typeDescriptions"]["typeString"] == "uint64", "Unexpected conversion")
        return expr(arg, enums)
    if kind == "BinaryOperation":
        op = {"&&": "&&", "||": "||", "==": "==", "!=": "!=", "<<": "<<<", "|": "|||",
              "<": "<", "<=": "≤", ">=": "≥"}[x["operator"]]
        value = f"({expr(x['leftExpression'], enums)} {op} {expr(x['rightExpression'], enums)})"
        return f"(decide {value})" if op in ("<", "≤", "≥") else value
    raise ValueError(f"Unsupported Solidity expression {kind}")


def direction(ast, contract):
    d, = [x["memberName"] for x in nodes(body(ast, contract, ""), "MemberAccess")
          if x["expression"].get("name") == "Direction"]
    return d


def bindings(ast):
    """Check the identity preimage, actual payout units and the two standard test fixtures."""
    def fn(c, f):
        return body(ast, c, f)
    args = one(fn("BridgeCodec", "messageID"), "encode")
    check(one(args[0], "keccak256")[0]["value"] == "METIS_MESSAGE_ID_V1" and
          list(map(path, args[1:])) == ["source", "nonce", "e.sourceSender", "e.messageType", "e.payload"],
          "Message identity fields changed")
    refund = one(fn("GenericOutbox", "_refundable"), "messageID")
    check(list(map(path, refund[:2])) == ["sourceDomain", "nonce"] and
          list(map(path, one(refund, "Envelope")[:2])) == ["sender", "MessageType.AssetTransfer"] and
          list(map(path, one(refund, "encode"))) == ["t"], "Refund identity changed")
    check(path(one(fn("BridgeAssetToken", "mintBridgeAsset"), "_mint")[1]) == "t.amount"
          and list(map(path, one(fn("BridgeAssetToken", "burnBridgeAsset"), "_burn"))) == ["payer", "amount"],
          "Representation units changed")
    for func, op, amount in [("lockERC20", "+=", "amount"), ("payERC20", "-=", "t.amount")]:
        statements = fn("L1BridgeEscrow", func)
        update, = nodes(statements, "Assignment")
        check(path(update["leftHandSide"]["baseExpression"]) == "lockedERC20" and update["operator"] == op and
              path(update["rightHandSide"]) == amount == path(one(statements, "transferExact")[-1]),
              "Escrow units changed")
    amounts = []
    for name in CASES:
        test = fn("FreshERC20BridgeTest", name)
        check(path(one(test, "_both")[0]) == "AssetKind.Standard", "Fixture asset changed")
        amounts.append(int(one(test, "AssetTransfer")[1]["value"]))
    check(amounts[0] == amounts[1], "Fixture amounts differ")
    return amounts[0]


def render(ast, spec):
    fixture = bindings(ast)
    bridge = ast[spec["abi"].removeprefix("contracts/")]
    lines = ["/- Generated from the Solidity AST and the bridge protocol. See extract.py. -/",
             "namespace Metis.ERC20", ""]
    enums = {}
    for name, key in [("Direction", "direction"), ("ResultCode", "result"), ("DebitStatus", "debit"),
                      ("SendStatus", "send"), ("ReceiveStatus", "receive"), ("Payout", "payout")]:
        enum, = [n for n in nodes(bridge, "EnumDefinition") if n["name"] == name]
        tags = [v["name"] for v in enum["members"]]
        check(tags == spec[key], f"Enum mismatch {name}")
        enums[name] = tags
        lines.extend([f"inductive {name} where", "  | " + " | ".join(tags), "  deriving DecidableEq, Repr", ""])
    for name in ("SourceDomain", "AssetTransfer", "SendRoute", "ReceiveRoute"):
        struct, = [n for n in nodes(bridge, "StructDefinition") if n["name"] == name]
        lines.append(f"structure {name} where")
        for field in struct["members"]:
            ty = field["typeDescriptions"]["typeString"]
            typ = ty[5:] if ty.startswith("enum ") and ty[5:] in enums else {
                k: "Nat" for k in ["address", "uint32", "uint64", "uint256", "bytes32"]}[ty]
            lines.append(f"  {field['name']} : {typ}")
        lines.extend(["  deriving DecidableEq, Repr", ""])

    def get(c, f):
        return body(ast, c, f)
    def emit(header, value):
        lines.extend(["def " + header + " :=", "  " + value, ""])
    def lower(node):
        return expr(node, enums)

    ret, = get("GenericDelivery", "_pending")
    emit("pending (code : ResultCode) : Bool", lower(ret["expression"]))
    guards = [node["condition"] for node in nodes(get("GenericDelivery", "_deliver"), "IfStatement")
              if any(x["name"] == "paused" for x in nodes(node["condition"], "Identifier"))]
    asset_guard, generic_guard = map(lower, guards)
    check(asset_guard == generic_guard, "Delivery branches disagree on pause semantics")
    emit("blocked (paused : Bool) (code : ResultCode) : Bool", asset_guard)
    route, = [args[0] for args in calls(get("GenericDelivery", "_verify"), "require") if
              any(x["expression"].get("name") == "ReceiveStatus" for x in nodes(args[0], "MemberAccess"))]
    emit("routeOK (route : ReceiveRoute) (nonce : Nat) : Bool", lower(route))
    first, second = get("OutboxStorage", "checkCancellation")
    check(first["trueBody"]["nodeType"] == "Return" and "falseBody" not in first, "Cancellation branch changed")
    emit("cancelOK (word nonce : Nat) (status : SendStatus) (cutoff : Nat) : Bool",
         lower(first["condition"]) + " ||\n  " + lower(one(second, "require")[0]))
    req, ret = get("Principal", "payee")
    emit("validPayees (t : AssetTransfer) : Bool", lower(one(req, "require")[0]))
    term = ret["expression"]
    emit("payee (purpose : Payout) (t : AssetTransfer) : Nat",
         f"if {lower(term['condition'])} then {lower(term['trueExpression'])} else {lower(term['falseExpression'])}")
    lines += ["inductive Anchor where", "  | Applied | Accepted", "  deriving DecidableEq, Repr", ""]
    for action, contracts in [("delivery", ["L1BridgeDispatcher", "L2BridgeDispatcher"]),
                              ("refund", ["L1BridgeHub", "L2Outbox"])]:
        lines.append(f"def {action}Anchor : Direction → Anchor")
        for contract in contracts:
            if action == "delivery":
                auth = get(contract, "_authenticate")
                method, = [x["memberName"] for x in nodes(auth, "MemberAccess")
                           if x["memberName"] in ("verifyAccepted", "verifyApplied")]
                anchor = method.removeprefix("verify")
            else:
                method, = [x["name"] for x in nodes(get(contract, "consumeRefund"), "Identifier")
                           if x["name"] in ("_read", "_origin")]
                one(get(contract, method), {"_read": "accepted", "_origin": "getOrigin"}[method])
                anchor = {"_read": "Accepted", "_origin": "Applied"}[method]
            lines.append(f"  | .{direction(ast, contract)} => .{anchor}")
        lines.append("")
    lines += [f"def fixtureAmount : Nat := {fixture}", "", "end Metis.ERC20", ""]
    return "\n".join(lines)
