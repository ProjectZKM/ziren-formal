"""Translate the GPU projection of Ledger.claim from Python's syntax tree."""
import ast
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def same(left, right):
    return ast.dump(left) == ast.dump(right)


def expr(node):
    match node:
        case ast.Name(id=name):
            return name
        case ast.Attribute(ast.Attribute(ast.Name("self"), "capacity"), "gpus"):
            return "s.capacity"
        case ast.Attribute(value, field):
            return f"{expr(value)}.{field}"
        case ast.List([]):
            return "([] : List String)"
        case ast.Call(ast.Attribute(ast.Name("self"), "claims"), [], []):
            return "s.claims"
        case ast.Call(ast.Attribute(ast.Name("self"), "busy"), [], []):
            return "s.busy"
        case ast.Call(ast.Attribute(ast.Name("self"), "get"), [holder], []):
            return f"s.claims.find? (fun row => row.holder == {expr(holder)})"
        case ast.Call(ast.Name("len"), [seq], []):
            return f"{expr(seq)}.length"
        case ast.Call(ast.Name("set"), [seq], []):
            # Set values are consumed only by membership tests.
            return expr(seq)
        case ast.Call(ast.Name("Claim"), [], fields):
            return "({ " + ", ".join(f"{k.arg} := {expr(k.value)}" for k in fields) + " } : Claim)"
        case ast.UnaryOp(ast.Not(), x):
            return f"(!{expr(x)})"
        case ast.Compare(ast.Tuple(xs), [ast.Eq()], [ast.Tuple(ys)]):
            require(len(xs) == len(ys) > 0, "unexpected replay key")
            return " && ".join(f"({expr(x)} == {expr(y)})" for x, y in zip(xs, ys))
        case ast.Compare(left, [op], [right]):
            x, y = expr(left), expr(right)
            if isinstance(op, ast.NotIn):
                return f"(!{y}.contains {x})"
            if isinstance(op, ast.In):
                return f"({y}.contains {x})"
            symbol = {ast.Lt: "<", ast.NotEq: "!=", ast.Eq: "=="}[type(op)]
            return f"({x} {symbol} {y})"
        case ast.BinOp(left, ast.BitAnd(), right):
            return f"({expr(left)}.filter (fun x => {expr(right)}.contains x))"
        case ast.Subscript(seq, ast.Slice(None, upper, None)) if upper is not None:
            return f"({expr(seq)}.take {expr(upper)})"
        case ast.ListComp(ast.Name(x), [ast.comprehension(ast.Name(y), seq, [test], 0)]) if x == y:
            return f"({expr(seq)}.filter (fun {x} => {expr(test)}))"
        case ast.SetComp(ast.Name(x), [ast.comprehension(ast.Name(row), seq, [], 0),
                                     ast.comprehension(ast.Name(y), inner, [], 0)]) if x == y:
            return f"({expr(seq)}.flatMap (fun {row} => {expr(inner)}))"
        case _:
            raise ValueError(f"unsupported expression at line {node.lineno}")


def scalar_boundary(node):
    """Leave the non-GPU resource comparison opaque, excluding effects and GPU reads."""
    require(isinstance(node, ast.ListComp), "expected scalar shortage comprehension")
    permitted = {"name", "have", "want", "free", "need"}
    for part in ast.walk(node):
        if isinstance(part, ast.Name):
            require(part.id in permitted, "unexpected scalar variable")
        if isinstance(part, ast.Attribute):
            require(part.attr in {"cpus", "memory_bytes", "disk_bytes"}, "unexpected scalar field")
        require(not isinstance(part, (ast.Call, ast.NamedExpr, ast.Await, ast.Yield)),
                "effect at scalar boundary")


def indent(text):
    return "\n".join("  " + line for line in text.splitlines())


def block(stmts, continuation=None):
    """Lower lexical bindings and branches to pure decisions in continuation order."""
    if not stmts:
        require(continuation is not None, "missing return")
        return continuation
    first, *rest = stmts
    match first:
        case ast.If(test, [ast.Expr(ast.Call(ast.Attribute(ast.Name("short"), "append"), [_], []))], []):
            head = f"let short := short || decide {expr(test)}"
        case ast.If(test, body, []):
            cond = expr(test)
            if isinstance(test, ast.Attribute) and test.attr == "gpus":
                cond += " != 0"
            tail = block(rest, continuation)
            return f"if {cond} then\n{indent(block(body, tail))}\nelse\n{indent(tail)}"
        case ast.Assign([ast.Name("free")], ast.Call(ast.Attribute(ast.Name("self"), "free"),
                                                      [ast.Name("claims")], [])):
            return block(rest, continuation)
        case ast.Assign([ast.Name("short")], value):
            scalar_boundary(value)
            head = "let short := s.scalarShort"
        case ast.Assign([ast.Name(var)], value) | ast.AnnAssign(ast.Name(var), _, value):
            head = f"let {var} := {expr(value)}"
        case ast.Raise(ast.Call(ast.Name(exc), [_], []), None) if not rest:
            return {"ValueError": ".conflict", "NoRoom": ".noRoom"}[exc]
        case ast.Expr(ast.Call(ast.Attribute(ast.Name("self"), "_write"), [arg], [])):
            require(len(rest) == 1 and isinstance(rest[0], ast.Return) and same(rest[0].value, arg),
                    "write and return must agree")
            return f".write {expr(arg)}"
        case ast.Return(value) if not rest:
            return f".replay {expr(value)}"
        case _:
            raise ValueError(f"unsupported statement at line {first.lineno}")
    return head + "\n" + block(rest, continuation)


def translate(tree):
    [ledger] = [n for n in tree.body if isinstance(n, ast.ClassDef) and n.name == "Ledger"]
    [method] = [n for n in ledger.body if isinstance(n, ast.FunctionDef) and n.name == "claim"]
    args = method.args
    require([a.arg for a in args.args] == ["self", "holder", "need"] and
            [a.arg for a in args.kwonlyargs] == ["replace"] and
            not (args.posonlyargs or args.vararg or args.kwarg or method.decorator_list) and
            isinstance(args.kw_defaults[0], ast.Constant) and args.kw_defaults[0].value is False,
            "unexpected claim interface")
    body = method.body
    if ast.get_docstring(method) is not None:
        body = body[1:]
    match body:
        case [ast.With([ast.withitem(ast.Call(ast.Attribute(ast.Name("self"), "_locked"), [], []), None)],
                       [ast.If(ast.Compare(ast.NamedExpr(ast.Name(old), lookup), [ast.IsNot()],
                                           [ast.Constant(None)]), reuse, []), *admission])]:
            pass
        case _:
            raise ValueError("expected a single locked lookup and admission")
    params = "(s : Snapshot) (holder : String) (need : Need)"
    tail = "admitRequest s holder need"
    return (
        "-- Generated by Projects/ZkmFleet/GPU/extract.py\nimport Projects.ZkmFleet.GPU.Model\n\nnamespace Fleet.GPU\n\n"
        f"def admitRequest {params} : Decision :=\n{indent(block(admission))}\n\n"
        f"def claim {params} (replace : Bool) : Decision :=\n"
        f"  match {expr(lookup)} with\n"
        f"  | none => {tail}\n"
        f"  | some {old} =>\n{indent(indent(block(reuse, tail)))}\n\n"
        "end Fleet.GPU\n"
    )


def source(repo: Path):
    path = repo / "bridge/fleet_bridge/ledger.py"
    return ast.parse(path.read_text(), filename=str(path))
