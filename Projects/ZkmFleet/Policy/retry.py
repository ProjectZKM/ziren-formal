"""Project the normal post-attempt branch and the budget fold from the Python AST."""
import ast
from pathlib import Path
import sys


def path(node):
    match node:
        case ast.Name(id=name):
            return name
        case ast.Attribute(value=obj, attr=field):
            return path(obj) + "." + field
    raise ValueError(ast.dump(node))


def expr(node):
    match node:
        case ast.BoolOp(op=op, values=values):
            join = {ast.And: " && ", ast.Or: " || "}[type(op)]
            return "(" + join.join(map(expr, values)) + ")"
        case ast.UnaryOp(op=ast.Not(), operand=x):
            return "(!" + expr(x) + ")"
        case ast.Compare(left=x, ops=[ast.Gt()], comparators=[y]):
            return f"(decide ({expr(x)} > {expr(y)}))"
        case ast.Compare(left=x, ops=[ast.IsNot()], comparators=[ast.Constant(value=None)]):
            return f"({expr(x)}.isSome)"
        case ast.Compare(left=x, ops=[ast.Is()], comparators=[y]):
            return f"({expr(x)} == {expr(y)})"
        case ast.Compare(left=x, ops=[ast.In()], comparators=[ast.Tuple(elts=states)]):
            return "(" + " || ".join(f"({expr(x)} == {expr(s)})" for s in states) + ")"
        case ast.Call(func=f, args=[], keywords=[]) if path(f) == "self.dir.state":
            return "state"
        case ast.Constant(value=n) if type(n) is int:
            return str(n)
        case ast.Attribute(attr="oom", value=x):
            return f"({expr(x)} == some .oom)"
        case ast.Attribute() | ast.Name():
            return {
                "a.ok": "a.ok", "result.ok": "a.ok",
                "a.cause": "a.cause", "result.cause": "a.cause",
                "JobState.CANCELLED": ".cancelled", "JobState.PREEMPTED": ".preempted",
                "FailureCause.PREEMPTED": "some .preempted",
                "retries": "retries", "oom_restarts": "restarts",
                "spec.retry": "retries", "spec.restart_on_oom": "restarts",
            }[path(node)]
    raise ValueError(ast.dump(node))


def lower(stmts, end, pad="  "):
    """Model returns and continue as exits. Thread the continuation into each arm."""
    if not stmts:
        if end is None:
            raise ValueError("missing loop outcome")
        return end
    head, *rest = stmts
    match head:
        case ast.If(test=test, body=yes, orelse=no):
            y = lower(yes + rest, end, pad + "  ")
            n = lower(no + rest, end, pad + "  ")
            return f"if {expr(test)} then\n{pad}  {y}\n{pad}else\n{pad}  {n}"
        case ast.AugAssign(target=x, op=ast.Sub(), value=y) if path(x) in {"retries", "oom_restarts"}:
            return f"let {expr(x)} := {expr(x)} - {expr(y)}\n{pad}" + lower(rest, end, pad)
        case ast.Continue() if end is not None:
            return end
        case ast.Return(value=None) if end is None:
            return ".stopped"
        case ast.Expr(value=ast.Call(func=f, args=[], keywords=kv)) if path(f) == "self.dir.update":
            if end is not None or any(k.arg is None for k in kv):
                raise ValueError("unexpected directory update")
            state, = [path(k.value) for k in kv if k.arg == "state"]
            if not rest and state == "JobState.RETRYING":
                return ".retrying retries restarts"
            if rest and isinstance(rest[0], ast.Return) and rest[0].value is None:
                return {"JobState.SUCCEEDED": ".succeeded", "JobState.FAILED": ".failed"}[state]
    raise ValueError(ast.dump(head))


def pair(node):
    match node:
        case ast.Tuple(elts=[a, b]):
            return f"({expr(a)}, {expr(b)})"
    raise ValueError(ast.dump(node))


def generate(source, change=False):
    module = ast.parse(source.read_text())
    runner, = [x for x in module.body if isinstance(x, ast.ClassDef) and x.name == "JobRunner"]
    run, = [x for x in runner.body if isinstance(x, ast.FunctionDef) and x.name == "_run"]
    match run.body:
        case [ast.Try(body=[*_, ast.While(test=ast.Constant(value=True), orelse=[], body=[
              _, ast.Expr(value=ast.Call(func=f, args=[ast.Name(id="result")], keywords=[])),
              ast.Assign(targets=[ast.Name(id="code")], value=code), *tail])])]:
            if path(f) != "attempts.append" or path(code) != "result.exit_code":
                raise ValueError("changed attempt boundary")
        case _:
            raise ValueError("unexpected retry loop")
    if change:
        tail[0].test = ast.UnaryOp(op=ast.Not(), operand=tail[0].test)
    budget, = [x for x in module.body if isinstance(x, ast.FunctionDef) and x.name == "budgets"]
    match budget.body:
        case [ast.Expr(value=ast.Constant(value=str())),
              ast.Assign(targets=[t], value=start),
              ast.For(target=ast.Name(id="a"), iter=ast.Name(id="attempts"), body=body, orelse=[]),
              ast.Return(value=value)] if path_pair(t) == path_pair(value) == ["retries", "oom_restarts"]:
            step = lower(body, pair(value))
        case _:
            raise ValueError("unexpected budget fold")
    return f"""import Projects.ZkmFleet.Policy.Model

namespace Fleet.Policy

def outcome (a : Attempt) (state : State) (retries restarts : Int) : Decision :=
  {lower(tail, None)}

def debit (b : Int × Int) (a : Attempt) : Int × Int :=
  let (retries, restarts) := b
  {step}

def budgets (retries restarts : Int) (attempts : List Attempt) : Int × Int :=
  attempts.foldl debit {pair(start)}

end Fleet.Policy
"""


def path_pair(node):
    if not isinstance(node, ast.Tuple):
        raise ValueError(ast.dump(node))
    return list(map(path, node.elts))


if __name__ == "__main__":
    print(generate(Path(sys.argv[1])), end="")
