"""Decode the restricted SMT-LIB used by the five disagreement queries.

Evaluate neither solver verdicts nor witnesses. Emit the negation of the
conjunction of *all* assertions, universally closing every input variable.
"""
import hashlib
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import bridge_queries
from run import ROOT, bridge_inputs, module

CASES = ("margin", "funding", "liquidation", "goat", "metis")
INT, BOOL = "Int", "Bool"


def require(ok, why):
    if not ok:
        raise ValueError(why)


def cases():
    cases = module(ROOT/"Projects/Hyperliquid/queries.py").cases()
    for _, _, rules in bridge_inputs(ROOT):
        cases.extend(bridge_queries.cases(rules))
    require(len(cases) == 22 and len({q["id"] for q in cases}) == 22, "review query inventory")
    return cases


def queries():
    selected = [q for q in cases() if q["expected"] == "unsat"]
    require([q["id"] for q in selected] == [f"{x}-normal" for x in CASES], "query inventory")
    return selected


def read(text):
    """Whitespace and parentheses only. No comments, attributes or quoted symbols."""
    stack = [[]]
    for token in re.findall(r"[()]|[^\s()]+", text, re.ASCII):
        if token == "(":
            stack.append([])
        elif token == ")":
            require(len(stack) > 1, "unmatched close")
            expr = stack.pop()
            stack[-1].append(expr)
        else:
            require(re.fullmatch(r"[A-Za-z][A-Za-z_0-9]*|set-logic|declare-const|define-fun|0|[1-9][0-9]*|[+*=<>-]|=>|<=|>=", token),
                    f"unsupported token {token}")
            stack[-1].append(token)
    require(len(stack) == 1, "unclosed expression")
    return stack[0]


BINARY = {"=": "=", "distinct": "≠", "<": "<", "<=": "≤", ">": ">", ">=": "≥",
          "div": "/", "mod": "%", "*": "*", "=>": "→"}
VARIADIC = {"and": "∧", "or": "∨", "+": "+", "-": "-"}
RESERVED = set(BINARY) | set(VARIADIC) | {"let", "not", "ite", "xor", "true", "false", "Int", "Bool"}


def bind(env, name, args, result):
    require(isinstance(name, str) and name.isidentifier() and name not in RESERVED
            and name not in env and result in (INT, BOOL), f"invalid binding {name}")
    env[name] = (args, result)


def term(expr, env):
    if isinstance(expr, str):
        if expr.isdigit():
            return f"({expr} : Int)", INT
        require(expr in env and not env[expr][0], f"unknown constant {expr}")
        return "q_" + expr, env[expr][1]
    require(len(expr) >= 2 and isinstance(expr[0], str), "application")
    op, *args = expr
    if op == "let":
        require(len(args) == 2 and isinstance(args[0], list) and args[0], "empty let")
        inner, lines = env.copy(), []
        for name, value in args[0]:
            # Bindings are simultaneous in SMT-LIB. Reject shadowing.
            text, ty = term(value, env)
            bind(inner, name, (), ty)
            lines.append(f"let q_{name} := {text}")
        text, ty = term(args[1], inner)
        return "(" + "\n      ".join([*lines, text]) + ")", ty
    ts, sorts = zip(*(term(x, env) for x in args))
    if op in env:
        sig, result = env[op]
        require(sorts == sig, "function arguments")
        return f"(q_{op} {' '.join(ts)})", result
    if op == "ite":
        require(len(ts) == 3 and sorts[0] == BOOL and sorts[1] == sorts[2], "ite")
        return f"(if {ts[0]} then {ts[1]} else {ts[2]})", sorts[1]
    if op in ("not", "-") and len(ts) == 1:
        require(sorts[0] == (BOOL if op == "not" else INT), "unary sort")
        return ("(¬ " if op == "not" else "(-") + ts[0] + ")", sorts[0]
    if op in ("and", "or") and sorts == (BOOL,):
        return ts[0], BOOL
    if op in ("distinct", "xor") and sorts == (BOOL, BOOL):
        return f"(¬ ({ts[0]} ↔ {ts[1]}))", BOOL
    if op in ("and", "or", "=>") or (op == "=" and sorts[0] == BOOL):
        operand = BOOL
    else:
        operand = INT
    require(all(t == operand for t in sorts), f"sort error {op}")
    if op in VARIADIC:
        require(len(ts) >= 2, "arity")
        symbol = VARIADIC[op]
    else:
        require(op in BINARY and len(ts) == 2, f"unsupported application {op}")
        symbol = "↔" if op == "=" and operand == BOOL else BINARY[op]
    # div/mod use Lean's Euclidean operations only with a positive literal
    # or a nullary definition whose value is a positive literal.
    if op in ("div", "mod"):
        require(isinstance(args[1], str) and args[1].isdigit() and int(args[1]) > 0,
                "non-positive or symbolic denominator")
    if op == "*":
        require(any(isinstance(x, str) and x.isdigit() for x in args), "nonlinear product")
    sep = f" {symbol} " if len(ts) <= 3 else f" {symbol}\n      "
    return "(" + sep.join(ts) + ")", INT if op in ("+", "-", "*", "div", "mod") else BOOL


def statement(q):
    commands = read(q["body"])
    require(commands and commands[0] == ["set-logic", "QF_LIA"], "logic")
    env, variables, definitions, assertions, constants = {}, [], [], [], {}

    def resolve(expr):
        # Inline nullary integer literals before checking divisors.
        if isinstance(expr, str):
            return constants.get(expr, expr)
        return [resolve(x) for x in expr]

    for cmd in commands[1:]:
        match cmd:
            case ["declare-const", name, "Int"]:
                bind(env, name, (), INT)
                variables.append(name)
            case ["define-fun", name, params, sort, body] if isinstance(params, list):
                local, args = env.copy(), []
                for param, ty in params:
                    require(ty == INT, "only Int parameters")
                    bind(local, param, (), INT)
                    args.append(f" (q_{param} : Int)")
                text, ty = term(resolve(body), local)
                require(ty == sort, "result sort")
                for i, (param, _) in enumerate(params):
                    if not re.search(rf"\bq_{param}\b", text):
                        args[i] = " (_ : Int)"
                bind(env, name, (INT,) * len(params), sort)
                if not params and isinstance(body, str) and body.isdigit():
                    constants[name] = body
                else:
                    definitions.append(f"  let q_{name}{''.join(args)} := {text}")
            case ["assert", body]:
                text, ty = term(resolve(body), env)
                require(ty == BOOL, "assertion")
                assertions.append(text)
            case _:
                raise ValueError(f"unsupported command {cmd}")
    require(variables == q["variables"] and assertions, "query shape")
    require(re.fullmatch("[A-Za-z][A-Za-z0-9_-]*", q["id"]), "query identifier")
    # A deliberate rule mutation can leave a helper unused. Keep its
    # definition for review and mark the binding as intentionally unused.
    for i, line in enumerate(definitions):
        helper = line.split()[1]
        if not re.search(rf"\b{helper}\b", " ".join(definitions[i+1:] + assertions)):
            definitions[i] = line.replace("let q_", "let _q_", 1)
    name = q["id"].removesuffix("-normal").replace("-", "_")
    names = " ".join("q_" + v for v in variables)
    binders = [f"  ∀ ({names} : Int),"] if variables else []
    digest = hashlib.sha256(q["body"].encode()).hexdigest()
    return "\n".join([f"-- {q['id']} sha256 {digest}", f"def {name} : Prop :=",
                      *binders, *definitions,
                      *[f"  {a} →" for a in assertions], "  False\n"])


def render():
    return "import Std\n\nnamespace Obligations\n\n" + "\n".join(
        statement(q) for q in queries()) + "\nend Obligations\n"


if __name__ == "__main__":
    print(render(), end="")
