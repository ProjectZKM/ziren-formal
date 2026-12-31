"""Translate a guarded, single-slot update from the typed solc AST."""

ENTRY_POINTS = {"lockStake": "StakeLocked", "unlockStake": "StakeUnlocked"}


def require(ok, node):
    if not ok:
        raise ValueError(f"Unsupported {node.get('nodeType')} at {node.get('src')}")


def one(nodes, kind, name):
    item, = (n for n in nodes if n["nodeType"] == kind and n["name"] == name)
    return item


def contract(artifact):
    return one(artifact["ast"]["nodes"], "ContractDefinition", "StakeManagement")


class Lower:
    def __init__(self, source, fn):
        require(fn["visibility"] == "external" and fn["stateMutability"] == "nonpayable"
                and not fn["modifiers"] and not fn["returnParameters"]["parameters"], fn)
        operator, amount = fn["parameters"]["parameters"]
        self.refs = {}
        for arg, name, ty in [(operator, "operator", "address"), (amount, "amount", "uint256")]:
            require(arg["name"] == name and arg["typeDescriptions"]["typeString"] == ty, arg)
            self.refs[name] = arg["id"]
        for name in ("gatewayAddress", "stakes", "lockedStakes"):
            slot = one(source["nodes"], "VariableDeclaration", name)
            ty = "address" if name == "gatewayAddress" else "mapping(address => uint256)"
            require(slot["stateVariable"] and slot["typeDescriptions"]["typeString"] == ty, slot)
            self.refs[name] = slot["id"]

    def ref(self, n, *names):
        require(n["nodeType"] == "Identifier" and n["name"] in names
                and self.refs[n["name"]] == n["referencedDeclaration"], n)
        return n["name"]

    def word(self, n):
        match n:
            case {"nodeType": "Identifier"}:
                self.ref(n, "amount")
                return ".amount"
            case {"nodeType": "Literal", "kind": "number", "value": "0"}:
                return ".zero"
            case {"nodeType": "IndexAccess", "baseExpression": base, "indexExpression": idx}:
                self.ref(idx, "operator")
                return {"stakes": ".total", "lockedStakes": ".locked"}[
                    self.ref(base, "stakes", "lockedStakes")]
            case {"nodeType": "BinaryOperation", "operator": op, "leftExpression": a,
                  "rightExpression": b} if op in ("+", "-"):
                return f"(.{'add' if op == '+' else 'sub'} {self.word(a)} {self.word(b)})"
        raise ValueError(f"Unsupported word at {n['src']}")

    def condition(self, n):
        require(n["nodeType"] == "BinaryOperation", n)
        a, b = n["leftExpression"], n["rightExpression"]
        match n["operator"]:
            case "==":
                require(a["nodeType"] == "MemberAccess" and a["memberName"] == "sender"
                        and a["expression"]["typeDescriptions"]["typeIdentifier"] == "t_magic_message", a)
                return {"operator": ".callerIsOperator", "gatewayAddress": ".callerIsGateway"}[
                    self.ref(b, "operator", "gatewayAddress")]
            case "||":
                return f"(.either {self.condition(a)} {self.condition(b)})"
            case ">=":
                return f"(.ge {self.word(a)} {self.word(b)})"
        raise ValueError(f"Unsupported condition at {n['src']}")

    def update(self, n):
        if n["nodeType"] == "IfStatement":
            test = self.condition(n["condition"])
            yes, no = (self.update(single(n[k])) for k in ("trueBody", "falseBody"))
            return f"(.branch {test} {yes} {no})"
        require(n["nodeType"] == "ExpressionStatement", n)
        e = n["expression"]
        require(e["nodeType"] == "Assignment" and self.word(e["leftHandSide"]) == ".locked", e)
        value = self.word(e["rightHandSide"])
        match e["operator"]:
            case "=":
                return f"(.write {value})"
            case "+=" | "-=":
                op = "add" if e["operator"] == "+=" else "sub"
                return f"(.write (.{op} .locked {value}))"
        raise ValueError(f"Unsupported update at {e['src']}")

    def program(self, fn):
        body = fn["body"]
        require(body["nodeType"] == "Block", body)
        *guards, write, emit = body["statements"]
        require(emit["nodeType"] == "EmitStatement", emit)
        event = emit["eventCall"]
        require(event["expression"]["nodeType"] == "Identifier"
                and event["expression"]["name"] == ENTRY_POINTS[fn["name"]], event)
        who, qty = event["arguments"]
        self.ref(who, "operator")
        self.ref(qty, "amount")
        program = self.update(write)
        for stmt in reversed(guards):
            require(stmt["nodeType"] == "ExpressionStatement", stmt)
            call = stmt["expression"]
            require(call["nodeType"] == "FunctionCall" and call["expression"]["name"] == "require"
                    and call["expression"]["referencedDeclaration"] < 0, call)
            cond, reason = call["arguments"]
            require(reason["nodeType"] == "Literal" and reason["kind"] == "string", reason)
            program = f"(.require {self.condition(cond)}\n    {program})"
        return program


def single(block):
    require(block["nodeType"] == "Block", block)
    stmt, = block["statements"]
    return stmt


def extract(artifact):
    source = contract(artifact)
    lines = ["-- Generated by extract.py from the solc AST.", "import Projects.BitVML2Contracts.Semantics", "", "namespace Stake", ""]
    for name in ENTRY_POINTS:
        fn = one(source["nodes"], "FunctionDefinition", name)
        program = Lower(source, fn).program(fn)
        lines += [f"def {name} : Program :=", f"  {program}", ""]
    return "\n".join(lines + ["end Stake", ""])
