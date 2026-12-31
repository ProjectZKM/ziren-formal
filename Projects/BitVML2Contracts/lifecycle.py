"""Translate every state-changing StakeManagement entry from the typed solc AST."""
from extract import contract, one, require, single

ADDRESS, WORD, BYTES = "address", "uint256", "bytes32"
# The parameter list fixes the calling interface of each entry. The ABI must
# contain exactly these state-changing functions.
ENTRIES = {
    "initialize": (["stakeToken", "gatewayAddress"], None),
    "stake": (["amount"], ("StakeDeposited", ["sender", "amount"])),
    "unstake": (["amount"], ("StakeWithdrawn", ["sender", "amount"])),
    "lockStake": (["operator", "amount"], ("StakeLocked", ["operator", "amount"])),
    "unlockStake": (["operator", "amount"], ("StakeUnlocked", ["operator", "amount"])),
    "slashStake": (["operator", "amount"], ("StakeSlashed", ["operator", "amount"])),
    "registerPubkey": (["pubkey", "pubkeyPrefix", "signature"], ("PubkeyRegistered", ["sender", "pubkey"])),
    "unregisterPubkey": ([], ("PubkeyUnregistered", ["sender", "temp"])),
}
PARAMETERS = {"operator": ADDRESS, "amount": WORD, "stakeToken": "contract IERC20",
              "gatewayAddress": ADDRESS, "pubkey": BYTES, "pubkeyPrefix": "bytes1",
              "signature": "bytes"}
SLOTS = {"stakeToken": "contract IERC20", "gatewayAddress": ADDRESS}
MAPS = {"stakes": (ADDRESS, WORD), "lockedStakes": (ADDRESS, WORD),
        "addressToPubkey": (ADDRESS, BYTES), "pubkeyToAddress": (BYTES, ADDRESS)}
COMPARE = {"==": "eq", "!=": "ne", ">=": "ge", ">": "gt"}
BUILTIN = {"msg": -15, "require": -18, "this": -28}
TOKEN = {"transfer": ("function (address,uint256) external returns (bool)", [ADDRESS, WORD]),
         "transferFrom": ("function (address,address,uint256) external returns (bool)",
                          [ADDRESS, ADDRESS, WORD])}


def type_of(n):
    return n["typeDescriptions"]["typeString"]


def builtin(n, name):
    return (n["nodeType"] == "Identifier" and n["name"] == name
            and n["referencedDeclaration"] == BUILTIN[name])


class Lower:
    def __init__(self, source, fn):
        self.source = source
        # Declaration IDs identify names. A local that shadows storage gets its own ID.
        self.refs = {}
        for name, ty in SLOTS.items():
            self.state(source, name, ty, f".slot .{name}")
        for name, (key, value) in MAPS.items():
            self.state(source, name, f"mapping({key} => {value})", name)
        parameters, self.event = ENTRIES[fn["name"]]
        declared = fn["parameters"]["parameters"]
        require([d["name"].lstrip("_") for d in declared] == parameters, fn)
        for arg, name in zip(declared, parameters):
            require(type_of(arg) == PARAMETERS[name], arg)
            self.refs[arg["id"]] = f".arg .{name}"
        self.temp = None

    def state(self, source, name, ty, target):
        slot = one(source["nodes"], "VariableDeclaration", name)
        require(slot["stateVariable"] and slot["mutability"] == "mutable" and type_of(slot) == ty, slot)
        self.refs[slot["id"]] = target

    def ref(self, n):
        require(n["nodeType"] == "Identifier" and n["referencedDeclaration"] in self.refs, n)
        return self.refs[n["referencedDeclaration"]]

    def read(self, n):
        """Return the mapping and key of an indexed storage access."""
        require(n["nodeType"] == "IndexAccess", n)
        name = self.ref(n["baseExpression"])
        require(name in MAPS and type_of(n["indexExpression"]) == MAPS[name][0], n)
        return name, self.word(n["indexExpression"])

    def word(self, n):
        match n:
            case {"nodeType": "Identifier"}:
                target = self.ref(n)
                require(target.startswith(".") and target != ".arg .signature", n)
                return target if target == ".temp" else f"({target})"
            case {"nodeType": "MemberAccess", "memberName": "sender", "expression": base}:
                require(builtin(base, "msg"), n)
                return ".sender"
            case {"nodeType": "Literal", "kind": "number", "value": value}:
                require(n.get("subdenomination") is None, n)
                return f"(.lit {int(value, 0)})"
            case {"nodeType": "FunctionCall", "kind": "typeConversion", "arguments": [arg]}:
                require(type_of(n) in (ADDRESS, BYTES), n)
                if builtin(arg, "this"):
                    require(type_of(n) == ADDRESS, n)
                    return ".self"
                # Only a zero literal or a contract handle converts without changing bits.
                require(arg["nodeType"] == "Literal" and arg["value"] == "0"
                        or type_of(n) == ADDRESS and type_of(arg) == "contract IERC20", n)
                return self.word(arg)
            case {"nodeType": "IndexAccess"}:
                name, key = self.read(n)
                return f"(.read .{name} {key})"
            case {"nodeType": "BinaryOperation", "operator": "+" | "-" as op}:
                require(type_of(n) == WORD, n)
                return (f"(.{'add' if op == '+' else 'sub'} {self.word(n['leftExpression'])} "
                        f"{self.word(n['rightExpression'])})")
        raise ValueError(f"Unsupported word at {n['src']}")

    def condition(self, n):
        require(n["nodeType"] == "BinaryOperation", n)
        a, b, op = n["leftExpression"], n["rightExpression"], n["operator"]
        if op == "||":
            return f"(.or {self.condition(a)} {self.condition(b)})"
        if op not in COMPARE:
            raise ValueError(f"Unsupported condition at {n['src']}")
        require(n["commonType"]["typeString"] in (ADDRESS, WORD, BYTES), n)
        return f"(.{COMPARE[op]} {self.word(a)} {self.word(b)})"

    def token(self, n):
        """Recognize a call to the stored token through its IERC20 declaration."""
        require(n["nodeType"] == "FunctionCall" and n["kind"] == "functionCall", n)
        member = n["expression"]
        require(member["nodeType"] == "MemberAccess" and member["memberName"] in TOKEN
                and type_of(member["expression"]) == "contract IERC20"
                and self.ref(member["expression"]) == ".slot .stakeToken", member)
        signature, types = TOKEN[member["memberName"]]
        require(type_of(member) == signature and [type_of(a) for a in n["arguments"]] == types, n)
        return f".{member['memberName']} " + " ".join(self.word(a) for a in n["arguments"])

    def prefix_guard(self, n):
        """Recognize the revert unless the key prefix byte is 0x02 or 0x03."""
        require(not n.get("falseBody") and n["trueBody"]["nodeType"] == "RevertStatement", n)
        test = n["condition"]
        require(test["nodeType"] == "BinaryOperation" and test["operator"] == "&&", test)
        accepted = []
        for side in (test["leftExpression"], test["rightExpression"]):
            require(side["nodeType"] == "BinaryOperation" and side["operator"] == "!="
                    and side["commonType"]["typeString"] == "bytes1"
                    and self.ref(side["leftExpression"]) == ".arg .pubkeyPrefix"
                    and side["rightExpression"]["nodeType"] == "Literal", side)
            accepted.append(f"(.eq (.arg .pubkeyPrefix) (.lit {int(side['rightExpression']['value'], 0)}))")
        return f".require (.or {accepted[0]} {accepted[1]})"

    def signature(self, n):
        """Check the arguments of the library call and leave its result abstract."""
        member = n["expression"]
        require(member["memberName"] == "verifyBtcSignature"
                and type_of(member["expression"]) == "type(library BtcUtils)", n)
        digest, key, sig = n["arguments"]
        require(digest["nodeType"] == "FunctionCall" and key["nodeType"] == "FunctionCall", n)
        getter = one(self.source["nodes"], "FunctionDefinition", "getRegisterPubkeyDigest")
        require(digest["expression"]["referencedDeclaration"] == getter["id"]
                and [self.word(a) for a in digest["arguments"]] == [".sender"], digest)
        pack = key["expression"]
        require(pack["nodeType"] == "MemberAccess" and pack["memberName"] == "encodePacked"
                and [self.ref(a) for a in key["arguments"]] == [".arg .pubkeyPrefix", ".arg .pubkey"], key)
        require(self.ref(sig) == ".arg .signature", sig)
        return ".verifySignature"

    def expression(self, e):
        match e["nodeType"]:
            case "UnaryOperation":
                require(e["operator"] == "delete", e)
                name, key = self.read(e["subExpression"])
                return f".write .{name} {key} (.lit 0)"
            case "Assignment":
                left, op = e["leftHandSide"], e["operator"]
                value = self.word(e["rightHandSide"])
                if left["nodeType"] == "Identifier":
                    target = self.ref(left)
                    require(op == "=" and target.startswith(".slot "), e)
                    return f".assign {target.removeprefix('.slot ')} {value}"
                name, key = self.read(left)
                if op in ("+=", "-="):
                    require(type_of(left) == WORD, e)
                    value = f"(.{'add' if op == '+=' else 'sub'} (.read .{name} {key}) {value})"
                elif op != "=":
                    raise ValueError(f"Unsupported update at {e['src']}")
                return f".write .{name} {key} {value}"
            case "FunctionCall" if builtin(e["expression"], "require"):
                cond, reason = e["arguments"]
                require(reason["nodeType"] == "Literal" and reason["kind"] == "string", reason)
                if cond["nodeType"] == "FunctionCall":
                    return self.token(cond)
                return f".require {self.condition(cond)}"
            case "FunctionCall" if e["expression"]["nodeType"] == "MemberAccess":
                return self.signature(e)
        raise ValueError(f"Unsupported expression at {e['src']}")

    def statement(self, n):
        match n["nodeType"]:
            case "ExpressionStatement":
                return self.expression(n["expression"])
            case "VariableDeclarationStatement":
                local, = n["declarations"]
                require(self.temp is None and type_of(local) == BYTES
                        and local["storageLocation"] == "default", n)
                value = self.word(n["initialValue"])
                self.temp = local["id"]
                self.refs[self.temp] = ".temp"
                return f".bind {value}"
            case "IfStatement" if n["trueBody"]["nodeType"] == "Block":
                test = self.condition(n["condition"])
                yes, no = (self.statement(single(n[k])) for k in ("trueBody", "falseBody"))
                return f".branch {test}\n      ({yes} .done)\n      ({no} .done)"
            case "IfStatement":
                return self.prefix_guard(n)
        raise ValueError(f"Unsupported statement at {n['src']}")

    def emit(self, n):
        require(n["nodeType"] == "EmitStatement", n)
        call = n["eventCall"]
        name, arguments = self.event
        require(call["expression"]["nodeType"] == "Identifier" and call["expression"]["name"] == name, call)
        names = {"sender": ".sender", "temp": ".temp"}
        require([self.word(a) for a in call["arguments"]]
                == [names.get(a, f"(.arg .{a})") for a in arguments], call)

    def program(self, fn):
        body = fn["body"]
        require(body["nodeType"] == "Block", body)
        statements = body["statements"]
        code = []
        if fn["name"] == "initialize":
            modifier, = fn["modifiers"]
            require(modifier["modifierName"]["name"] == "initializer" and not modifier.get("arguments"), modifier)
            code.append(".initializer")
        else:
            require(not fn["modifiers"], fn)
            *statements, event = statements
        code += [self.statement(s) for s in statements]
        if fn["name"] != "initialize":
            self.emit(event)
        return " <|\n    ".join(code + [".done"])


def entries(artifact):
    """Read the state-changing interface from the ABI."""
    allowed = {"constructor", "function", "event", "error"}
    kinds = {f["type"] for f in artifact["abi"]}
    if not kinds <= allowed:
        raise ValueError(f"Unsupported ABI entries {sorted(kinds - allowed)}")
    names = [f["name"] for f in artifact["abi"]
             if f["type"] == "function" and f["stateMutability"] not in ("view", "pure")]
    if sorted(names) != sorted(ENTRIES):
        raise ValueError(f"Unexpected state-changing entries {names}")
    return names


def extract_lifecycle(artifact):
    entries(artifact)
    source = contract(artifact)
    names = list(ENTRIES)
    lines = ["-- Generated by lifecycle.py from the solc AST.",
             "import Projects.BitVML2Contracts.Lifecycle.Semantics", "", "namespace Stake.Lifecycle", "",
             "/-- The state-changing functions in the ABI. -/", "inductive Entry where"]
    lines += [f"  | {name}" for name in names] + [""]
    for name in names:
        fn = one(source["nodes"], "FunctionDefinition", name)
        require(fn["stateMutability"] == "nonpayable" and fn["visibility"] in ("external", "public")
                and not fn["returnParameters"]["parameters"], fn)
        lines += [f"def {name}Code : Code :=", f"    {Lower(source, fn).program(fn)}", ""]
    lines += ["def Entry.code : Entry → Code"] + [f"  | .{name} => {name}Code" for name in names]
    return "\n".join(lines + ["", "end Stake.Lifecycle", ""])
