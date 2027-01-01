"""Kernel reconstruction of UNSAT obligations and optional SAT replay on solver output."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from render import CASES, HERE, ROOT, cases, render, require, statement

ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def audit(log, names):
    records = re.findall(r"^'([\w.]+)' (?:does not depend on any axioms|"
                         r"depends on axioms: \[([^\]]*)\])$", log, re.M)
    require([name for name, _ in records] == names, "incomplete axiom audit")
    for name, axioms in records:
        extra = {a.strip() for a in axioms.split(",") if a.strip()} - ALLOWED
        require(not extra, f"{name} depends on {extra}")

    return {name: [a.strip() for a in axioms.split(",") if a.strip()] for name, axioms in records}


def compile_lean(directory, name):
    result = subprocess.run(["lean", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"],
                            text=True, capture_output=True, cwd=directory, timeout=120,
                            env={**os.environ, "LEAN_PATH": str(directory)})
    print(result.stdout, result.stderr, sep="", end="")
    result.check_returncode()
    return result.stdout


def check_evidence(rows):
    tasks = cases()
    lookup = {(r["id"], r["backend"]): r for r in rows}
    pairs = {(q["id"], b) for q in tasks for b in ("z3", "cvc5")}
    require(len(rows) == len(pairs) and set(lookup) == pairs, "missing or duplicate solver evidence")
    names, source = [], ["import Std", "namespace Witness"]
    for q in tasks:
        digest = hashlib.sha256(q["body"].encode()).hexdigest()
        prop = q["id"].replace("-", "_")
        if q["expected"] == "sat":
            source.append(statement(q))
        for backend in ("z3", "cvc5"):
            row = lookup[(q["id"], backend)]
            require(row["input_sha256"] == digest and row["status"] == q["expected"]
                    and row["ok"] is True, f"{prop} evidence mismatch")
            model = row["witness"]
            if q["expected"] == "unsat":
                require(model is None, "unexpected witness")
                continue
            require(row["replayed"] is True and set(model) == set(q["variables"]) and
                    all(type(v) is int for v in model.values()), "invalid assignment")
            args = " ".join(f"({model[v]})" for v in q["variables"])
            name = f"{prop}_{backend}"
            names.append("Witness." + name)
            source.append(f"""theorem {name} : ¬ {prop} := by
  intro h
  apply h {args} <;> decide +kernel
#print axioms {name}""")
    require(len(names) == 34, "witness inventory")
    return "\n\n".join(source) + "\nend Witness\n", names


def verify(directory, evidence):
    generated = render()
    require(generated.encode() == (HERE/"Queries.lean").read_bytes(), "review regenerated queries")
    (directory/"Queries.lean").write_text(generated)
    proofs = (HERE/"Proofs.lean").read_text()
    require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|opaque)\b", proofs), "proof construct")
    # Independently require the exact types. A weakened theorem cannot satisfy this assignment.
    proofs += "\n".join(f"example : Obligations.{c} := Obligations.{c}_unsat" for c in CASES)
    (directory/"Proofs.lean").write_text(proofs + "\n")
    compile_lean(directory, "Queries")
    audit(compile_lean(directory, "Proofs"), [f"Obligations.{c}_unsat" for c in CASES])
    print("PASS five kernel proofs of disagreement query unsatisfiability")
    if evidence:
        source, names = check_evidence(json.loads(evidence.read_bytes()))
        (directory/"Witness.lean").write_text(source)
        audit(compile_lean(directory, "Witness"), names)
        print(f"PASS {len(names)} solver assignments discharged by kernel reduction")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, help="compare a complete solver linear.json")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="kernel-") as path:
        verify(Path(path), args.evidence)
