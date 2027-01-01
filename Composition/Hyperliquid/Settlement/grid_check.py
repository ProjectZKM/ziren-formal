"""Compare each projected sequence of gross close values with kernel reduction."""
from pathlib import Path
import os
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from grid import HERE, MICRO, Q, load, predict, require, sample, units, validate

ROOT = HERE.parents[2]


def claim(case):
    legs = case["trades"]
    opens = [x for x in legs if x[2] == "open"]
    qty = sum(units(x[4], 100000) for x in opens)
    cost = sum(units(Q(x[4]) * Q(x[5]), MICRO) for x in opens)
    closes = [(units(x[4], 100000), units(Q(x[4]) * Q(x[5]), MICRO))
              for x in legs if x[2] != "open"]
    long = "true" if case["side"] == "Long" else "false"
    expected = predict(legs, case["side"])
    return (f"example : close {long} ⟨{qty}, {cost}⟩ {closes} = some {expected} "
            ":= by decide +kernel")


def audit(positions):
    name = "Composition.Hyperliquid.Settlement.Grid"
    decls = {"Hyperliquid.Grid." + x for x in ("price_bounds", "allocated", "final_close")}
    lines = ["import " + name, "open Hyperliquid.Grid", "set_option maxRecDepth 8192",
             "example : close true ⟨1, 1⟩ [(2, 3)] = none := by decide +kernel",
             "example : close false ⟨1, 1⟩ [(0, 1)] = none := by decide +kernel",
             "example : close false ⟨2, 1⟩ [(1, 1)] = none := by decide +kernel"]
    lines.extend(map(claim, positions))
    lines.extend("#print axioms " + n for n in sorted(decls))
    with TemporaryDirectory() as d:
        out = Path(d, *name.split(".")).with_suffix(".olean")
        out.parent.mkdir(parents=True)
        env = dict(os.environ, LEAN_PATH=d)
        lean = ["lean", "-DwarningAsError=true"]
        subprocess.run(lean + ["-o", out, HERE / "Grid.lean"], env=env, cwd=ROOT, check=True)
        src = Path(d) / "GridReplay.lean"
        src.write_text("\n".join(lines) + "\n")
        proc = subprocess.run(lean + [src], env=env, cwd=ROOT, stdout=subprocess.PIPE, text=True)
        print(proc.stdout, end="", file=sys.stderr)
        proc.check_returncode()
    reports = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
                         proc.stdout, re.M)
    require(len(reports) == len(decls) and {k for k, _ in reports} == decls, "axiom inventory")
    for k, deps in reports:
        require(set(deps.split(", ")) <= {"", "propext", "Quot.sound", "Classical.choice"}, k)
    print("PASS", len(positions), "position projections, three rejection checks and three theorems", file=sys.stderr)


def check():
    prior = load()["positions"]
    fresh = sample()
    validate(fresh, {x["accountDigest"] for x in prior})
    audit(prior + fresh["positions"])


if __name__ == "__main__":
    check()
