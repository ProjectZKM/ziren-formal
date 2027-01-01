"""Compile one signed payment rule, audit its proofs and compare the generated targets."""
from fractions import Fraction
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
OUT = ROOT / ".work/funding-semantics"
sys.path[:0] = [str(ROOT / "tools/transitions"), str(ROOT / "tools/solvers")]
from run import jar
from runner import linear

LEAN = ["lean", "-DwarningAsError=true"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def samples(d):
    rows = [tuple(map(int, line.split())) for line in (OUT / "samples.tsv").read_text().splitlines()]
    inputs = {g for g, _ in rows}
    require(len(inputs) == len(rows) == 31 and d == 10**23, "Review payment fixtures or scale")
    boundary = {0, 1, d-1, d, d+1, 2*d-1, 2*d, 2*d+1, 2**256-1, 2**256, 2**256+1, 10**60*d}
    require(inputs == {-g for g in inputs} and boundary <= inputs, "Missing signed boundary")
    for g, p in rows:
        require(int(Fraction(-g, d)) == p, f"Independent check failed for {g}")
    return rows


def solve(d):
    def replay(task, witness):
        g = witness["gross"]
        p = int(Fraction(-g, d))
        if task["id"] == "floor":
            return 0 < g < d and (-g)//d != p
        return task["id"] == "direction" and g > 2**256 and g % d == 0 and -p != p

    checks = []
    for name in ("symbolic", "samples", "floor", "direction"):
        task = dict(id=name, body=(OUT / f"{name}.smt2").read_text(),
                    variables=[] if name == "samples" else ["gross"],
                    expected="sat" if name in ("floor", "direction") else "unsat")
        results = linear(task, replay, OUT / "solver" / name)
        require([r["backend"] for r in results] == ["z3", "cvc5"], "Missing solver")
        for row in results:
            require(row["ok"], f"SMT disagreement {row}")
            if row["status"] == "sat":
                g = row["witness"]["gross"]
                p = int(Fraction(-g, d))
                mutant = f"Funding.payment .floor {g} 1 1" if name == "floor" else f"-generated {g}"
                checks.append(f"example : generated {g} = ({p}) ∧ generated {g} ≠ {mutant} := by decide +kernel")
        print("PASS SMT", name, task["expected"], "z3 cvc5")
    return checks


def audit(checks):
    source = (OUT / "Generated.lean").read_text()
    names = ["Hyperliquid.Semantics." + n for n in re.findall(
        r"^theorem (\w+)", (HERE / "Model.lean").read_text() + source, re.M)]
    require(len(set(names)) == len(names) == 16, "Review proof inventory")
    commands = [source, "open Hyperliquid Hyperliquid.Semantics", *checks]
    commands.extend(f"#print axioms {n}" for n in names)
    (OUT / "Audit.lean").write_text("\n".join(commands) + "\n")
    process = subprocess.run([*LEAN, OUT / "Audit.lean"], cwd=ROOT, text=True, stdout=subprocess.PIPE)
    (OUT / "audit.log").write_text(process.stdout)
    print(process.stdout, end="")
    process.check_returncode()
    rows = re.findall(r"^'([\w.]+)' (?:does not depend on any axioms|"
                      r"depends on axioms: \[([^\]]*)\])$", process.stdout, re.M)
    require([n for n, _ in rows] == names, "Incomplete axiom report")
    for name, deps in rows:
        require({a.strip() for a in deps.split(",") if a.strip()} <= ALLOWED,
                f"Unapproved dependency for {name}")
    print(f"PASS {len(rows)} theorem audits and {len(checks)} witness replays")


def encode(n):
    return [n < 0, list(map(int, reversed(str(abs(n))))) if n else []]


def dump_states(text):
    for item in re.split(r"^State \d+:\s*\n", text, flags=re.M)[1:]:
        state = {}
        for field in re.split(r"^/\\ ", item, flags=re.M)[1:]:
            key, value = field.split(" = ", 1)
            require(key not in state, "Duplicate TLC field")
            state[key] = json.loads(value.lower().replace("<<", "[").replace(">>", "]"))
        yield state


def tlc(rows, fault):
    mode = "mutant" if fault else "normal"
    # Isolate TLC's generated states and require a fresh dump or counterexample.
    with TemporaryDirectory(dir=OUT) as tmp:
        work = Path(tmp)
        for name in ("Funding.tla", f"{mode}.cfg"):
            (work / name).write_bytes((OUT / name).read_bytes())
        proc = subprocess.run(["java", "-Xmx512m", "-XX:+UseParallelGC", "-jar", str(jar()),
                               "-workers", "1", "-noGenerateSpecTE", "-dump", "all",
                               "-dumpTrace", "json", "trace.json", "-config", f"{mode}.cfg",
                               "Funding.tla"], cwd=work, text=True, capture_output=True, timeout=60)
        log = proc.stdout + proc.stderr
        (OUT / f"{mode}.log").write_text(log)
        if fault:
            require(proc.returncode == 12 and "Invariant Consistent is violated" in log, log)
            trace = json.loads((work / "trace.json").read_text())["counterexample"]["state"]
            count = next(i for i, (_, p) in enumerate(rows, 1) if p)
            require([i for i, _ in trace] == list(range(1, count+1)), "Incorrect fault boundary")
            states = [s for _, s in trace]
        else:
            require(proc.returncode == 0 and "Model checking completed. No error" in log, log)
            states = list(dump_states((work / "all.dump").read_text()))
            count = len(rows)
        expected = [dict(idx=i, amount=encode(g), paid=encode(-p if fault else p))
                    for i, (g, p) in enumerate(rows[:count], 1)]
        # Preserve the distinction between Boolean signs and numeric digits.
        require(json.dumps(states, sort_keys=True) == json.dumps(expected, sort_keys=True),
                f"Unexpected {mode} TLC input or payment")
        (OUT / f"{mode}.json").write_text(json.dumps(states, indent=2) + "\n")
        print("PASS TLC", mode, count, "states")
        if fault:
            g, p = rows[count - 1]
            return [f"example : generated ({g}) = ({p}) ∧ generated ({g}) ≠ ({-p}) := by decide +kernel"]
        return []


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=OUT) as tmp:
        subprocess.run([*LEAN, "--run", HERE / "Emit.lean", tmp], cwd=ROOT, check=True)
        files = {"Generated.lean", "Funding.tla", "normal.cfg", "mutant.cfg", "samples.tsv",
                 "denominator", "symbolic.smt2", "samples.smt2", "floor.smt2", "direction.smt2"}
        require({p.name for p in Path(tmp).iterdir()} == files, "Incomplete generation")
        for name in files:
            (Path(tmp) / name).replace(OUT / name)
    d = int((OUT / "denominator").read_text())
    rows = samples(d)
    checks = solve(d)
    tlc(rows, False)
    audit(checks + tlc(rows, True))


if __name__ == "__main__":
    main()
