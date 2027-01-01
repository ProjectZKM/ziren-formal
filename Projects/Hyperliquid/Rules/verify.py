"""Compare the executable rules with TLC and reconstruct the actual SMT statements in Lean."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.extend([str(ROOT / "tools/solvers/kernel"), str(ROOT), str(ROOT / "tools/transitions")])
from render import module, require, statement
from audit import audit
from runner import linear
from tools.transitions.run import jar, parse_dump

LEAN = ["lean", "-DwarningAsError=true"]
CUT = 150_000_000 * 10**11


def emit(out, family, queries):
    out.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=out) as tmp:
        subprocess.run([*LEAN, "--run", HERE / "Emit.lean", tmp, family], cwd=ROOT, check=True)
        files = {"Generated.lean", "Rules.tla", "normal.cfg", "mutant.cfg", *(f"{q}.smt2" for q in queries)}
        require({p.name for p in Path(tmp).iterdir()} == files, "Incomplete rule generation")
        for name in files:
            (Path(tmp) / name).replace(out / name)


def replay(task, v):
    """The exact distinguishing conditions, including the admissible input domain."""
    if set(v) != set(task["variables"]) or any(type(x) is not int for x in v.values()):
        return False
    if "n" in v:
        return v["leverage"] >= 0 and (v["n"] == CUT if task["id"] == "boundary" else v["n"] > CUT)
    e, r, f = v["equity"], v["required"], v["failed"]
    return v["lots"] != 0 and r >= 0 and f in (0, 1) and (
        e == r if task["id"] == "boundary" else f == 1 and 3*e == 2*r and e < r)


def application(family, values, change=None):
    args = " ".join(f"({v})" for v in values)
    if not change:
        return f"generated {args}"
    fn = "margin cut" if family == "margin" else "liquidation"
    return f"Hyperliquid.Rules.{fn} {args} .{change}"


def unsat(task, name):
    # Reconstruct the quantifiers, definitions and every assertion from the bytes.
    proof = f"theorem {name}_unsat : {name} := by\n  dsimp only [{name}]\n"
    if name.endswith("_samples"):
        proof += "  decide +kernel"
    elif name.startswith("margin"):
        proof += "  intro n l h bad\n  repeat' split at bad\n  all_goals omega"
    else:
        proof += "  intro lots equity required failed h bad\n  omega"
    return [statement(task), proof]


def solve(out, family, queries):
    original = next(q for q in module(HERE.parent / "queries.py").cases() if q["id"] == family + "-normal")
    source = unsat(original, family)
    for name in queries:
        variables = [] if name == "samples" else original["variables"]
        verdict = "unsat" if name in ("symbolic", "samples") else "sat"
        task = dict(id=name, variables=variables, expected=verdict, body=(out / f"{name}.smt2").read_text())
        folder = out / "solver" / name
        rows = linear(task, replay, folder)
        require([r["backend"] for r in rows] == ["z3", "cvc5"], "Missing solver")
        body = (folder / "query.smt2").read_bytes()
        require(body == task["body"].encode(), "Solver input changed")
        for row in rows:
            require(row["ok"] and row["input_sha256"] == sha256(body).hexdigest(), str(row))
        print("PASS SMT", family, name, verdict, "z3 cvc5")
        q = dict(task, id=f"{family}-{name}", body=body.decode())
        prop = f"{family}_{name}"
        if verdict == "unsat":
            source.extend(unsat(q, prop))
            continue
        source.append(statement(q))
        for row in rows:
            values = [row["witness"][k] for k in variables]
            args = " ".join(f"({v})" for v in values)
            reference = application(family, values)
            mutant = application(family, values, name)
            source.append(f"""theorem {prop}_{row['backend']} : ¬ {prop} ∧ {reference} ≠ {mutant} := by
  constructor
  · intro h
    apply h {args} <;> decide +kernel
  · decide +kernel""")
    return source


def tlc(out, mode):
    with TemporaryDirectory(dir=out) as tmp:
        wd = Path(tmp)
        for name in ("Rules.tla", f"{mode}.cfg"):
            (wd / name).write_bytes((out / name).read_bytes())
        r = subprocess.run(["java", "-Xmx512m", "-XX:+UseParallelGC", "-jar", str(jar()),
                            "-workers", "1", "-noGenerateSpecTE", "-dump", "all",
                            "-dumpTrace", "json", "trace.json", "-config", f"{mode}.cfg", "Rules.tla"],
                           cwd=wd, text=True, capture_output=True, timeout=60)
        log = r.stdout + r.stderr
        (out / f"{mode}.log").write_text(log)
        if mode == "normal":
            require(r.returncode == 0 and "Model checking completed. No error" in log, log)
            dump = (wd / "all.dump").read_text().replace("<<", "[").replace(">>", "]")
            states = list(parse_dump(dump.replace("TRUE", "true").replace("FALSE", "false")))
        else:
            require(r.returncode == 12 and "Invariant Consistent is violated" in log, log)
            trace = json.loads((wd / "trace.json").read_text())["counterexample"]["state"]
            states = [s for _, s in trace]
        require([s["idx"] for s in states] == list(range(1, len(states)+1)), "Missing TLC state")
        (out / f"{mode}.json").write_text(json.dumps(states, indent=2) + "\n")
        return states


def replay_tlc(out, family):
    states, mutant = tlc(out, "normal"), tlc(out, "mutant")
    margin = family == "margin"
    count, end, change = (18, 7, "boundary") if margin else (10, 6, "backstop")
    require((len(states), len(mutant)) == (count, end) and states[:end-1] == mutant[:-1]
            and states[end-1]["args"] == mutant[-1]["args"], "TLC coverage or fault boundary")
    require(len({tuple(s["args"]) for s in states}) == count, "Duplicate TLC input")
    if margin:
        require({tuple(s["args"]) for s in states} ==
                {(x, l) for x in (-1, 0, 1) for l in (0, 1, 20, 21, 40, 41)}, "Missing tier case")
    else:
        require(mutant[-1]["args"] == [1, 2, 3, 1], "Expected exact backstop boundary")
    claims = []
    for i, state in enumerate([*states, mutant[-1]]):
        args, obs = list(state["args"]), list(state["observed"])
        require(all(type(a) is int for a in args) and list(map(type, obs)) ==
                ([int, bool, int] if margin else [bool, bool]), "Malformed TLC observation")
        if margin:
            args[0] += CUT
            obs[2] += CUT
        expected = "(" + ", ".join(str(a).lower() for a in obs) + ")"
        actual = application(family, args)
        if i < count:
            claims.append(f"{actual} = {expected}")
        else:
            claims.extend([f"{actual} ≠ {expected}", f"{application(family, args, change)} = {expected}"])
    print("PASS TLC", family, count, "states, first mutant disagreement", end)
    return "theorem tlc_replay :\n    " + " ∧\n    ".join(claims) + " := by decide +kernel"


def verify(family):
    out = ROOT / ".work" / f"{family}-semantics"
    queries = ["symbolic", "samples", "boundary", "deduction" if family == "margin" else "backstop"]
    emit(out, family, queries)
    generated = (out / "Generated.lean").read_text()
    proofs = [*solve(out, family, queries), replay_tlc(out, family)]
    scope = "Hyperliquid.Rules." + family.capitalize() + "Code"
    names = ["Hyperliquid.Rules." + n for n in re.findall(
        r"^theorem (\w+)", (HERE / "Model.lean").read_text(), re.M)]
    names.append(scope + ".generated_correct")
    names.extend("Evidence." + n for n in re.findall(r"^theorem (\w+)", "\n".join(proofs), re.M))
    require(len(names) == len(set(names)) == 15, "Review theorem inventory")
    source = [generated, "namespace Evidence", f"open Hyperliquid.Rules {scope}",
              "set_option maxHeartbeats 4000000", "set_option maxRecDepth 8192",
              "set_option synthInstance.maxSize 4096", *proofs, "end Evidence"]
    source.extend(f"#print axioms {name}" for name in names)
    (out / "Audit.lean").write_text("\n\n".join(source) + "\n")
    r = subprocess.run([*LEAN, out / "Audit.lean"], cwd=ROOT, text=True, stdout=subprocess.PIPE, timeout=120)
    (out / "audit.log").write_text(r.stdout)
    print(r.stdout, end="")
    r.check_returncode()
    audit(r.stdout, names)
    print(f"PASS {family} {len(names)} audits including original and generated UNSAT proofs and 4 SAT replays")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=("margin", "liquidation"))
    verify(parser.parse_args().family)
