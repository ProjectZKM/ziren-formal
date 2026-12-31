"""Projection of the Gateway's remaining state-changing entries from solc JSON ASTs.

Expressions are resolved through local aliases before they are compared with the
closed vocabularies below. An unknown write, call or guard on projected storage stops
the extraction."""
import json

from extract import functions, require, steps

TABLES = ("verifierAssertTxids", "operatorChallengeNackTxids")
# Source order of the enums. The Lean constructors carry the same names.
ENUMS = {
    "DisproveTxType": ["disprove", "quickChallenge", "challengeIncompleteKickoff", "pubinDisprove",
                       "operatorChallengeNack", "operatorCommitTimeout"],
    "PeginStatus": ["none", "pending", "withdrawable", "processing", "locked", "claimed", "discarded"],
    "WithdrawStatus": ["none", "processing", "initialized", "canceled", "complete", "disproved"],
}
SETTLING = ["finishWithdrawHappyPath", "finishWithdrawUnhappyPath", "finishWithdrawDisproved"]
ENTRIES = ["postPeginRequest", "answerPeginRequest", "postPeginData", "postGraphData",
           "initWithdraw", "committeeCancelWithdraw", "proceedWithdraw", "unlockOperatorStake"]
INST, GRAPH = ("arg", "instanceId"), ("arg", "graphId")
WD = ("get", "withdrawDataMap", GRAPH)
POSTED = ("get", "graphDataMap", GRAPH)
PEG = {"argument": ("get", "peginDataMap", INST),
       "stored": ("get", "peginDataMap", (WD, "instanceId"))}
ZERO = ("bytes32", "0"), "0"


def lower(name):
    return name[0].lower() + name[1:]


def expr(e, env):
    """Resolve locals through `env`. Free names denote contract state and libraries."""
    match e["nodeType"]:
        case "Identifier":
            return env.get(e["name"], e["name"])
        case "Literal":
            return e["value"]
        case "ElementaryTypeNameExpression":
            return e["typeName"]["name"]
        case "MemberAccess":
            return (expr(e["expression"], env), e["memberName"])
        case "IndexAccess":
            return ("get", expr(e["baseExpression"], env), expr(e["indexExpression"], env))
        case "FunctionCall":
            return (expr(e["expression"], env), *(expr(a, env) for a in e["arguments"]))
        case "BinaryOperation":
            return (e["operator"], expr(e["leftExpression"], env), expr(e["rightExpression"], env))
        case "UnaryOperation":
            return (e["operator"], expr(e["subExpression"], env))
        case "TupleExpression" if len(e["components"]) == 1:
            return expr(e["components"][0], env)
        case _:
            raise ValueError(f"Unsupported expression {e['nodeType']}")


def bind(names, value, env):
    if len(names) == 1:
        env[names[0]] = value
    else:
        env.update((n, ("item", i, value)) for i, n in enumerate(names) if n)


def assigned(s, env):
    """Names and value of a local declaration or a tuple assignment to locals."""
    if s["nodeType"] == "VariableDeclarationStatement":
        names = [d and d["name"] for d in s["declarations"]]
        return names, expr(s["initialValue"], env) if s.get("initialValue") else None
    e = s["expression"] if s["nodeType"] == "ExpressionStatement" else {}
    if e.get("nodeType") == "Assignment" and e["operator"] == "=":
        lhs = e["leftHandSide"]
        parts = lhs["components"] if lhs["nodeType"] == "TupleExpression" else [lhs]
        if all(p and p["nodeType"] == "Identifier" and p["name"] in env for p in parts):
            return [p["name"] for p in parts], expr(e["rightHandSide"], env)
    return None


def reverts(s, env):
    """The disjuncts of a guard, each of which reverts the call."""
    if s["nodeType"] != "IfStatement" or s.get("falseBody"):
        return None
    body = s["trueBody"]
    inner = body["statements"] if body["nodeType"] == "Block" else [body]
    if len(inner) != 1 or inner[0]["nodeType"] != "RevertStatement":
        return None

    def split(c):
        return split(c[1]) + split(c[2]) if c[0] == "||" else [c]
    return split(expr(s["condition"], env))


def arguments(fn):
    return {p["name"]: ("arg", p["name"]) for p in fn["parameters"]["parameters"]}


def contract(out, source, name):
    ast = json.loads((out / f"{source}.sol/{name}.json").read_text())["ast"]
    return {n.get("name"): n for n in ast["nodes"]}


def check_enums(out):
    c = contract(out, "IGateway", "IGateway")["IGateway"]
    found = {n["name"]: [lower(m["name"]) for m in n["members"]]
             for n in c["nodes"] if n["nodeType"] == "EnumDefinition"}
    require(found == ENUMS, "status and dispute enums")


# ---- parser library ----

def constants(out):
    c = contract(out, "BitvmTxParser", "BitvmTxParser")["BitvmTxParser"]
    return {n["name"]: n["value"]["value"] for n in c["nodes"]
            if n["nodeType"] == "VariableDeclaration" and n.get("constant")
            and n.get("value", {}).get("nodeType") == "Literal"}


def parsed(parser, name, args):
    """Returned values of a transaction parser as txid, outpoint and reward projections."""
    fn = parser[name]
    params = [p["name"] for p in fn["parameters"]["parameters"]]
    returned = [p["name"] for p in fn["returnParameters"]["parameters"]]
    env = dict(zip(params, args, strict=True), **dict.fromkeys(returned))
    for s in steps(fn):
        done = assigned(s, env)
        require(done and done[1], name)
        names, (callee, *actual) = done
        match callee:
            case "_computeTxid":
                values = [("txid", *actual)]
            case "_parseInputOutpoint":
                values = [("parent", *actual), ("vout", *actual)]
            case "_parseOpReturnAddress":
                (raw, field), index = actual
                require(field == "outputVector", name)
                values = [("reward", raw, index)]
            case _:
                values = parsed(parser, callee, actual)
        env.update(zip(names, values, strict=True))
    return [env[n] for n in returned]


# ---- finishWithdrawDisproved ----

def parsing(s, env, parser):
    """Bind the results of a library parser. Other statements return False."""
    done = assigned(s, env)
    if not done or not done[1] or not isinstance(done[1][0], tuple):
        return False
    names, ((owner, callee), *args) = done
    if owner != "BitvmTxParser":
        return False
    match callee:
        case "_computeTxid":
            values = [("txid", *args)]
        case "_parseInputOutpoint":
            values = [("parent", *args), ("vout", *args)]
        case _:
            values = parsed(parser, callee, args)
    env.update(zip(names, values, strict=True))
    return True


def identify(statements, env, parser, consts):
    """Checks on one supplied transaction, in source order."""
    def ref(e):
        match e:
            case (("get", "graphDataMap", ("arg", "graphId")), str(field)):
                return f"(.field .{field})"
            case ("get", (("get", "graphDataMap", ("arg", "graphId")), str(table)), ("arg", "txnIndex")):
                require(table in TABLES, "indexed array")
                return f"(.entry .{table})"
        raise ValueError(f"Unsupported identifier {e}")

    def slot(e):
        match e:
            case ("BitvmTxParser", str(name)):
                return f"(.const {int(consts[name])})"
            case ("uint32", ((_, str(table)), "length")):
                require(e == ("uint32", ((POSTED, table), "length")) and table in TABLES, "array size")
                return f"(.size .{table})"
        raise ValueError(f"Unsupported output index {e}")

    raw, tests, open_ = None, [], {}
    for s in statements:
        if parsing(s, env, parser):
            continue
        guards = reverts(s, env)
        if guards is None:
            done = assigned(s, env)
            require(done is not None, "dispute statement")
            bind(*done, env)
            continue
        for g in guards:
            match g:
                case ("<=", ((_, str(table)), "length"), ("arg", "txnIndex")):
                    require(g[1] == ((POSTED, table), "length") and table in TABLES, "index bound")
                    tests.append(f".inRange .{table}")
                    continue
                case ("!=", ("parent", tx, index), parent):
                    require((tx, index) not in open_, "outpoint order")
                    open_[tx, index] = ref(parent)
                case ("!=", ("vout", tx, index), at):
                    tests.append(f".input {int(index)} {open_.pop((tx, index))} {slot(at)}")
                case ("!=", ("txid", tx), other):
                    tests.append(f".txidIs {ref(other)}")
                case ("==", ("txid", tx), other):
                    tests.append(f".txidIsNot {ref(other)}")
                case ("!", (("BitvmTxParser", "_hasInputOutpoint"), tx, parent, at)):
                    tests.append(f".spends {ref(parent)} {slot(at)}")
                case _:
                    raise ValueError(f"Unsupported dispute guard {g}")
            require(raw in (None, tx), "one transaction per branch")
            raw = tx
    require(not open_, "outpoint without index")
    return raw, tests


def verified(s, env, proof, txid):
    return expr(s["expression"], env) == ("_verifyMerkleInclusion", ("arg", proof), env[txid], "true")


def block(s):
    return s["statements"] if s["nodeType"] == "Block" else [s]


def kinds(cond):
    """Members of a disjunction of comparisons with the dispute type."""
    if cond[0] == "||":
        return kinds(cond[1]) + kinds(cond[2])
    op, kind, (enum, name) = cond
    require((op, kind, enum) == ("==", ("arg", "disproveTxType"), "DisproveTxType"), "dispute type")
    return [lower(name)]


PAYMENT = [
    ("stakeToken", ("IERC20", (("stakeManagement", "stakeTokenAddress"),))),
    ("operatorStakeAddress", (("stakeManagement", "pubkeyToAddress"), (POSTED, "operatorPubkey"))),
    ("slashAmount", "minSlashAmount"),
    ("operatorStake", (("stakeManagement", "stakeOf"),
                       (("stakeManagement", "pubkeyToAddress"), (POSTED, "operatorPubkey")))),
]


def dispute(gateway, parser, consts):
    fn = gateway["finishWithdrawDisproved"]
    modifier, = fn["modifiers"]
    require(modifier["modifierName"]["name"] == "onlyCommittee", "disprove authorization")
    env = arguments(fn)
    body = steps(fn)
    route = ["committee"]
    at = 0
    while (done := assigned(body[at], env)) is not None:
        bind(*done, env)
        at += 1
    require(env["withdrawData"] == WD and env["graphData"] == POSTED, "disprove aliases")
    require(reverts(body[at], env) == [("==", (WD, "status"), ("WithdrawStatus", "Disproved"))],
            "disproved guard")
    route.append("open")
    at += 1
    while (done := assigned(body[at], env)) is not None:
        require(done[1] is None, "dispute locals")
        bind(*done, env)
        at += 1

    start = body[at]
    require(start["nodeType"] == "IfStatement" and not block(start["trueBody"]), "optional start")
    op, types, empty = expr(start["condition"], env)
    require(op == "&&" and empty == ("==", ((("arg", "rawChallengeStartTx"), "inputVector"), "length"), "0"),
            "empty start transaction")
    omissible = kinds(types)
    *checks, inclusion = block(start["falseBody"])
    raw, start_tests = identify(checks, env, parser, consts)
    require(raw == ("arg", "rawChallengeStartTx")
            and env["challengeStartTxid"] == ("txid", raw)
            and verified(inclusion, env, "challengeStartTxProof", "challengeStartTxid"), "start transaction")
    require(env["challengerAddress"][:2] == ("reward", raw), "challenger reward")
    route.append("start")
    at += 1
    while (done := assigned(body[at], env)) is not None:
        require(done[1] is None, "dispute locals")
        bind(*done, env)
        at += 1

    finish, node = {}, body[at]
    while node["nodeType"] == "IfStatement":
        kind, = kinds(expr(node["condition"], env))
        local = dict(env, challengeFinishTxid=None, disproverAddress=None)
        raw, tests = identify(block(node["trueBody"]), local, parser, consts)
        require(kind not in finish and raw == ("arg", "rawChallengeFinishTx")
                and local["challengeFinishTxid"] == ("txid", raw), f"{kind} transaction")
        reward = local["disproverAddress"]
        require(reward is None or reward[:2] == ("reward", raw), f"{kind} reward")
        finish[kind] = tests
        node = node["falseBody"]
    require(block(node)[0]["nodeType"] == "RevertStatement" and list(finish) == ENUMS["DisproveTxType"],
            "dispute types")
    route.append("finish")
    # From here on the identifier is whichever one its branch computed.
    env["challengeFinishTxid"], env["disproverAddress"] = "finishTxid", "disprover"
    env["challengerAddress"] = "challenger"
    checked, write, *rest = body[at + 1:]
    require(verified(checked, env, "challengeFinishTxProof", "challengeFinishTxid"), "finish inclusion")
    route.append("verified")
    require(assignment(write["expression"], env) == ((WD, "status"), ("WithdrawStatus", "Disproved")), "disproved write")
    route.append("disproved")

    *aliases, cap, slash, first, second, pay1, pay2, emit = rest
    for s, (name, value) in zip(aliases, PAYMENT, strict=True):
        require(assigned(s, env) == ([name], value), name)
        bind([name], value if name != "slashAmount" else name, env)
    token, operator, stake = env["stakeToken"], env["operatorStakeAddress"], env["operatorStake"]
    low, = block(cap["trueBody"])
    require(expr(cap["condition"], env) == ("<", stake, "slashAmount") and not cap.get("falseBody")
            and assigned(low, env) == (["slashAmount"], stake), "slash cap")
    require(expr(slash["expression"], env) == (("stakeManagement", "slashStake"), operator, "slashAmount"),
            "slash")
    route.append("slash")
    for s, amount in ((first, "minChallengerReward"), (second, "minDisproverReward")):
        (name,), value = assigned(s, env)
        require(value == amount, "reward amount")
        env[name] = value
    for s, to, amount, action in ((pay1, "challenger", "minChallengerReward", "payChallenger"),
                                  (pay2, "disprover", "minDisproverReward", "payDisprover")):
        pay, = block(s["trueBody"])
        require(expr(s["condition"], env) == ("!=", to, ("address", "0")) and not s.get("falseBody")
                and expr(pay["expression"], env) == ("_safeTransfer", token, to, amount), action)
        route.append(action)
    require(emit["nodeType"] == "EmitStatement", "disprove event")
    return omissible, start_tests, finish, route


def assignment(e, env):
    require(e["nodeType"] == "Assignment" and e["operator"] == "=", "assignment")
    return expr(e["leftHandSide"], env), expr(e["rightHandSide"], env)


def project_dispute(out, bindings):
    check_enums(out)
    gateway = functions(out, "Gateway", "GatewayUpgradeable")
    parser = functions(out, "BitvmTxParser", "BitvmTxParser")
    groups = {}
    for line in bindings.splitlines():
        group, key, value = line.split()
        groups.setdefault(group, {})[key] = value
    omissible, start, finish, route = dispute(gateway, parser, constants(out))
    lines = ["-- Generated by Composition/BitVM/check.py from the pinned Rust and solc ASTs.",
             "import Composition.BitVM.Disprove.Domain", "", "namespace Composition.BitVM.Disprove", "",
             "/-- Graph roles that produce the posted arrays. -/",
             "def row {w v : Nat} : Table → List (_root_.BitVM.Graph.Tx w v)"]
    lines += [f"  | .{t} => List.ofFn .{groups['row'][groups['array'][t]]}" for t in TABLES]
    lines += ["", "/-- Types for which an empty start input vector skips the challenge. -/",
              "def omissible : Kind → Bool"]
    lines += [f"  | .{k} => {str(k in omissible).lower()}" for k in ENUMS["DisproveTxType"]]
    lines += ["", "def startTests : List Test :=", f"  [{', '.join(start)}]", "",
              "def finishTests : Kind → List Test"]
    lines += [f"  | .{k} =>\n    [{(',' + chr(10) + '      ').join(tests)}]" for k, tests in finish.items()]
    lines += ["", "def route : List Action :=", f"  [{', '.join('.' + a for a in route)}]", "",
              "end Composition.BitVM.Disprove", ""]
    return "\n".join(lines)


# ---- the other entries ----

def tracked(e):
    """Whether an expression reads a projected field of the three maps."""
    if not isinstance(e, tuple):
        return False
    if len(e) == 2 and e[1] in ("status", "peginTxid") and e[0] in (WD, POSTED, *PEG.values()):
        return True
    return any(tracked(x) for x in e)


def status(e, enum):
    require(e[0] == enum and lower(e[1]) in ENUMS[enum], "status")
    return "." + lower(e[1])


def site(e):
    found = [k for k, v in PEG.items() if e == v]
    require(len(found) == 1, "peg-in selection")
    return "." + found[0]


def guard(disjuncts, parsed_pegin):
    """Lean guard for a revert condition, or None if it reads no projected field."""
    zero = ("==", (POSTED, "peginTxid"), ZERO[0])
    if len(disjuncts) == 2 and disjuncts[0] == zero:
        op, left, right = disjuncts[1]
        require(op == "!=" and left == (POSTED, "peginTxid"), "graph binding")
        owner = {(PEG["argument"], "peginTxid"): "pegin", (WD, "peginTxid"): "withdrawal"}[right]
        return f".graphBound .{owner}"
    require(len(disjuncts) == 1 or not any(map(tracked, disjuncts)), "compound guard")
    match disjuncts[0]:
        case ("!=", (record, "status"), value) if record == WD:
            return f".withdrawIn [{status(value, 'WithdrawStatus')}]"
        case ("!=", (record, "status"), value):
            return f".peginIs {site(record)} {status(value, 'PeginStatus')}"
        case ("!", ("||", ("==", (a, "status"), x), ("==", (b, "status"), y))) if a == b == WD:
            return f".withdrawIn [{status(x, 'WithdrawStatus')}, {status(y, 'WithdrawStatus')}]"
        case ("!=", left, value) if left == (POSTED, "peginTxid") and value in ZERO:
            return ".graphUnposted"
        case ("!=", (("arg", "graphData"), "peginTxid"), right):
            require(right == (PEG["argument"], "peginTxid"), "posted peg-in")
            return ".graphOnPegin"
        case ("!=", ("item", 3, call), right) if call == parsed_pegin:
            require(right == INST, "parsed instance")
            return ".instanceParsed"
        case ("!=", (("BitvmTxParser", "_computeTxid"), ("arg", _)), (record, str(field))):
            require(record == POSTED, "transaction match")
            return f".txidIs .{field}"
    require(not any(map(tracked, disjuncts)), f"guard {disjuncts}")
    return None


PARSED_PEGIN = ("BitvmTxParser", "_parsePegin"), ("arg", "rawPeginTx")
PEGIN_TXID = ("item", 0, PARSED_PEGIN)
LOCK = ("_amountFromSats", (PEG["argument"], "peginAmountSats"))
FEE = ("+", "minPeginFeeSats", ("/", ("*", ("item", 1, PARSED_PEGIN), "peginFeeRate"), "rateMultiplier"))
CALLS = {
    ("_verifyMerkleInclusion", ("arg", "peginProof"), PEGIN_TXID, "false"): ".verified",
    ("_verifyMerkleInclusion", ("arg", "kickoffProof"),
     (("BitvmTxParser", "_computeTxid"), ("arg", "rawKickoffTx")), "false"): ".verified",
    (("pegBTC", "mint"), ("item", 2, PARSED_PEGIN),
     ("_amountFromSats", ("-", ("item", 1, PARSED_PEGIN), FEE))): ".mint",
    (("pegBTC", "mint"), ("address", "this"), ("_amountFromSats", FEE)): ".mint",
    ("_safeTransferFrom", "pegBTC", ("msg", "sender"), ("address", "this"), LOCK): ".escrow",
    ("_safeTransfer", "pegBTC", (WD, "operatorAddress"), (WD, "lockAmount")): ".refund",
    (("pegBTC", "burn"), (WD, "lockAmount")): ".burn",
}
# Calls that change neither the projected maps nor pegBTC balances.
NEUTRAL = {("committeeManagement", "executeNoncedSignatures"), ("stakeManagement", "unlockStake"),
           ("instanceIds", "push"), (("get", "instanceIdToGraphIds", INST), "push"),
           ((PEG["argument"], "committeeAddresses"), "push")}
WRITES = {
    ((WD, "peginTxid"), (PEG["argument"], "peginTxid")): ".setWithdrawTxid",
    ((PEG["argument"], "peginTxid"), PEGIN_TXID): ".setPeginTxid",
    ((WD, "instanceId"), INST): ".setInstance",
    (POSTED, ("arg", "graphData")): ".setGraph",
}


def effect(e, env):
    if e["nodeType"] == "FunctionCall":
        call = expr(e, env)
        if call in CALLS:
            return CALLS[call]
        require(call[0] in NEUTRAL, f"call {call}")
        return None
    left, right = assignment(e, env)
    if (left, right) in WRITES:
        return WRITES[left, right]
    if left == (WD, "status"):
        return f".setWithdraw {status(right, 'WithdrawStatus')}"
    if isinstance(left, tuple) and left[-1] == "status":
        return f".setPegin {site(left[0])} {status(right, 'PeginStatus')}"
    # The remaining fields of both records are outside the projection.
    record = left[1][0] if left[0] == "get" else left[0]
    field = left[1][1] if left[0] == "get" else left[1]
    require(record in (WD, *PEG.values()) and (record, field) not in
            {(WD, "instanceId"), (WD, "peginTxid"), (PEG["argument"], "peginTxid")}, f"write {left}")
    return None


def program(statements, env):
    ops = []
    for s in statements:
        match s["nodeType"]:
            case "EmitStatement":
                continue
            case "InlineAssembly":
                code = str(s["AST"])
                require("sstore" not in code and "call" not in code.lower().replace("yulfunctioncall", ""),
                        "inline assembly")
                continue
            case "IfStatement":
                guards = reverts(s, env)
                if guards is None:
                    require(not s.get("falseBody") and program(block(s["trueBody"]), dict(env)) == [],
                            "conditional write")
                else:
                    ops.append(guard(guards, PARSED_PEGIN))
                continue
        done = assigned(s, env)
        if done:
            bind(*done, env)
        else:
            ops.append(effect(s["expression"], env))
    return [op for op in ops if op]


def check_surface(out):
    """The three settling entries and ENTRIES are all functions that can write storage."""
    gateway = functions(out, "Gateway", "GatewayUpgradeable")
    source = contract(out, "Gateway", "GatewayUpgradeable")
    c, policy = source["GatewayUpgradeable"], source["BitvmPolicy"]
    require([b["baseName"]["name"] for b in c["baseContracts"]] == ["BitvmPolicy", "Initializable", "IGateway"]
            and all(n["nodeType"] == "VariableDeclaration" for n in policy["nodes"]), "base contracts")
    writers = {"public": set(), "internal": set()}
    for f in (n for n in c["nodes"] if n["nodeType"] == "FunctionDefinition"):
        require(f["kind"] in ("function", "constructor"), "fallback function")
        if f["kind"] == "function" and f["stateMutability"] not in ("view", "pure"):
            writers["public" if f["visibility"] in ("public", "external") else "internal"].add(f["name"])
    require(writers["public"] == {"initialize", *SETTLING, *ENTRIES}, "state-changing entries")
    require(writers["internal"] == {"_finalizeWithdraw", "_safeTransfer", "_safeTransferFrom"},
            "state-changing helpers")
    require("DataMap" not in json.dumps(gateway["initialize"]), "initializer")
    pegin = functions(out, "BitvmTxParser", "BitvmTxParser")["_parsePegin"]
    values = [assigned(s, dict(peginTxid=None)) for s in steps(pegin)[1:2]]
    require([p["name"] for p in pegin["returnParameters"]["parameters"]] ==
            ["peginTxid", "peginAmountSats", "depositorAddress", "instanceId"]
            and values == [(["peginTxid"], ("_computeTxid", "bitcoinTx"))], "_parsePegin")
    return gateway


def project_machine(out):
    check_enums(out)
    gateway = check_surface(out)
    lines = ["-- Generated by Composition/BitVM/check.py from the pinned solc AST.",
             "import Composition.BitVM.Machine.Domain", "", "namespace Composition.BitVM.Machine", "",
             "/-- Projected guards and writes of each entry in source order. -/",
             "def program : Entry → List Op"]
    for name in ENTRIES:
        ops = program(steps(gateway[name]), arguments(gateway[name]))
        rows = [", ".join(ops[i:i + 3]) for i in range(0, len(ops), 3)]
        lines.append(f"  | .{name} =>\n    [{(',' + chr(10) + '      ').join(rows)}]")
    return "\n".join(lines + ["", "end Composition.BitVM.Machine", ""])
