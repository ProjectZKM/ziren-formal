"""Render a Boolean interpretation of actual generated solver commands."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from audit import audit, compile_lean
from render import statement
from render import read, require, ROOT

PROFILES = {
    "Goat": "transition-semantics/Goat/equivalence",
    "Metis": "transition-semantics/Metis/equivalence",
    **{f"{name}{suffix}": f"{name.lower()}-semantics/solver/{case}"
       for name in ["Funding", "Margin", "Liquidation"]
       for case, suffix in [("symbolic", ""), ("samples", "Samples")]},
}


def expr(x, env):
    if isinstance(x, str):
        if x.isdigit():
            return f"({x} : Int)", "Int"
        return env[x]
    op, *args = x
    if op == "let":
        [(v, a)], b = args
        term, ty = expr(a, env)
        body, res = expr(b, {**env, v: (v, ty)})
        return f"(let {v} := {term}; {body})", res
    ts, sorts = zip(*(expr(arg, env) for arg in args))
    if op in env:
        fn, ty = env[op]
        return f"({fn} {' '.join(ts)})", ty
    if op == "ite":
        return f"(if {ts[0]} then {ts[1]} else {ts[2]})", sorts[1]
    if op == "not" or (op == "-" and len(ts) == 1):
        return ("(!" if op == "not" else "(-") + ts[0] + ")", sorts[0]
    if op in ["or", "and", "+", "-", "*", "div", "mod"]:
        sym = {"or": "||", "and": "&&", "div": "/", "mod": "%"}.get(op, op)
        s = ts[0]
        for t in ts[1:]:
            s = f"({s} {sym} {t})"
        return s, sorts[0]
    if sorts == ("Bool", "Bool"):
        symbol = {"xor": "!=", "distinct": "!=", "=": "=="}[op]
        return f"({ts[0]} {symbol} {ts[1]})", "Bool"
    require(op in ["distinct", "=", "<", ">", "<=", ">="], op)
    symbol = {"distinct": "≠", "<=": "≤", ">=": "≥"}.get(op, op)
    return f"(decide ({ts[0]} {symbol} {ts[1]}))", "Bool"


def definitions(name, commands):
    out = [f"namespace Meaning.{name}"]
    env, assertions = {}, []
    for cmd in commands[1:]:
        if cmd[0] == "declare-const":
            env[cmd[1]] = (f'(i "{cmd[1]}")', "Int")
        elif cmd[0] == "define-fun":
            _, var, params, sort, body = cmd
            e, ty = expr(body, {**env, **{x: (x, t) for x, t in params}})
            require(ty == sort, var)
            decl = "".join(f" ({x} : {t})" for x, t in params)
            binder = "i" if "i " in e or " i)" in e else "_i"
            out.append(f"def q_{var} ({binder} : Valuation){decl} : {ty} :=\n  {e}")
            env[var] = (f"(q_{var} i)", sort)
        elif cmd[0] == "assert":
            assertions.append(cmd[1])
        else:
            raise ValueError(cmd)
    text, ty = expr(["and", *assertions], env)
    require(ty == "Bool", "goal")
    binder = "i" if "i " in text or " i)" in text else "_i"
    out.append(f"def disagreement ({binder} : Valuation) : Bool :=\n  {text}")
    return "\n\n".join(out) + f"\nend Meaning.{name}\n"


def ir(cmds):
    def term(x):
        if isinstance(x, str):
            return f'(sym "{x}")'
        return "(.group [" + ", ".join(map(term, x)) + "])"
    def command(cmd):
        if cmd[0] == "declare-const":
            return f'.input "{cmd[1]}".toList'
        if cmd[0] == "define-fun":
            _, v, args, ty, e = cmd
            return f'.define "{v}".toList [{", ".join(map(term,args))}] "{ty}".toList {term(e)}'
        require(cmd[0] == "assert", "bad command")
        return ".check " + term(cmd[1])
    return "def commands : List Command := [\n  " + ",\n  ".join(map(command, cmds[1:])) + "]\n"


def input_module(name, text):
    commands = read(text)
    # A list literal for each short chunk avoids quadratic reduction of long
    # string iterators. The kernel parses the actual ASCII characters.
    require(text.isascii() and re.fullmatch(r"[()\w=<>+*/ \t\n\r-]+", text, re.ASCII), "input grammar")
    chunks = ",\n".join(repr(list(text[i:i+20])) for i in range(0, len(text), 20))
    return f"""import Lib.SmtEval
open Lib.SmtCodec
set_option maxRecDepth 275000
set_option maxHeartbeats 10000000
{definitions(name, commands)}
namespace Meaning.{name}
{ir(commands)}
def raw : List Char := List.flatten [{chunks}]

theorem parsed : read raw = some commands := by rfl
theorem valid : validAll (lower commands) = true := by rfl
theorem exact_syntax : parse (serialize commands) = parse raw := syntax_preserved parsed valid

theorem computes (i : Valuation) : holds 256 i commands = some (disagreement i) := by rfl
end Meaning.{name}
"""


def conclusion(name):
    return f"""
namespace Meaning.{name}

theorem meaning (i : Valuation) : holds 256 i commands = some (!business i) :=
  (computes i).trans (congrArg some (correspondence i))

theorem evaluated (i : Valuation) :
    (read raw).bind (holds 256 i) = some false := by
  rw [parsed]\n  change holds 256 i commands = some false\n  rw [meaning, business_true]
  rfl

theorem unsat : ¬ ∃ i, models 256 i raw := by
  have certified := (no_disagreement 256 valid business meaning).mpr business_true
  simpa only [models, canonical parsed valid] using certified
end Meaning.{name}
"""


INTERFACES = ("parsed", "valid", "exact_syntax", "computes", "correspondence",
              "business_true", "safe", "meaning", "evaluated", "unsat")
RULES = ROOT/"Projects/Hyperliquid/Rules"
FUNDING = ROOT/"Projects/Hyperliquid/Semantics"
BRIDGE = ROOT/"tools/transitions/kernel"


def compile_module(directory, name, source, names):
    path = directory/(name+".lean")
    path.write_text(source + "\n" + "\n".join(f"#print axioms {x}" for x in names) + "\n")
    result = subprocess.run(["lean", "-s", "262144", "-DwarningAsError=true", "-o",
                             name+".olean", path.name], cwd=directory, timeout=480, text=True,
                            env={**os.environ, "LEAN_PATH": str(directory)+":"+os.getenv("LEAN_PATH", "")},
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    return audit(result.stdout, names)


def prove(inputs, directory):
    require(set(inputs) == set(PROFILES), "eight inputs required")
    statements = []
    for k in ("Goat", "Metis"):
        data = inputs[k]
        vs = [c[1] for c in read(data) if c[0] == "declare-const"]
        statements.append(statement(dict(body=data, variables=vs, id=k.lower()+"-equivalence")))
    (directory/"Queries.lean").write_text("import Std\nnamespace Kernel\n" +
                                           "\n".join(statements)+"\nend Kernel\n")
    (directory/"Proofs.lean").write_bytes((BRIDGE/"Proofs.lean").read_bytes())
    for module in ("Queries", "Proofs"):
        compile_lean(directory, module)

    def prove_input(k):
        return compile_module(directory, "Input"+k, input_module(k, inputs[k]),
                       [f"Meaning.{k}.{n}" for n in INTERFACES[:4]])

    with ThreadPoolExecutor(max_workers=2) as pool:
        checked = {k: v for result in pool.map(prove_input, PROFILES) for k, v in result.items()}

    groups = [
        ("Bridge", ["Goat", "Metis"], "Proofs", [BRIDGE/"Meaning.lean.in"]),
        ("Funding", ["Funding", "FundingSamples"], "Projects.Hyperliquid.Semantics.Emit",
         [FUNDING/"Meaning.lean.in"]),
        ("Rules", list(PROFILES)[4:], "Projects.Hyperliquid.Rules.Meaning",
         [RULES/(k+".lean.in") for k in list(PROFILES)[4:]]),
    ]
    for group, keys, module, templates in groups:
        source = "\n".join([f"import {module}", *("import Input"+k for k in keys), "open Lib.SmtCodec",
                            "set_option maxRecDepth 10000", "set_option maxHeartbeats 10000000",
                            *(f.read_text() for f in templates), *(conclusion(k) for k in keys)])
        names = [f"Meaning.{k}.{n}" for k in keys for n in INTERFACES[4:]]
        names.extend(f"Meaning.{k}.original" for k in keys if k in ("Margin","Liquidation","Funding"))
        if group == "Rules":
            names.extend("Hyperliquid.Rules.Meaning."+n for n in
                         re.findall(r"^theorem (\w+)", (RULES/"Meaning.lean").read_text(), re.M))
        checked.update(compile_module(directory, group+"Audit", source, names))
    print("PASS 8 original character streams, successful evaluations at depth 256, "
          "business correspondences and kernel refutations")
    return checked


if __name__ == "__main__":
    with TemporaryDirectory() as work:
        prove({k: (ROOT/".work"/p/"query.smt2").read_bytes().decode("ascii")
               for k, p in PROFILES.items()}, Path(work))
