"""Prove the exact opening and step disagreement queries emitted for the two bridges."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "tools/solvers/kernel"))
from audit import audit, compile_lean
from render import read, require, statement

INPUTS = ROOT / ".work/transition-semantics"
# Changing an input, including a variable order, requires reviewing the translation
# and replaying the two proofs against the newly emitted formulas.
QUERIES = {
    "Goat": (29, "40ec850f143fe233a313dcda195e755157d7e0dad3f6447b74411f31343b7c41"),
    "Metis": (25, "fcbf7873995009f5300120d121aefae60c3633dfd546b2bd6403b3e140c147eb"),
}


def decode(name, raw):
    arity, digest = QUERIES[name]
    require(sha256(raw).hexdigest() == digest, f"{name}: equivalence query bytes changed")
    text = raw.decode("ascii")
    commands = read(text)
    variables = [c[1] for c in commands if c[0] == "declare-const"]
    require(len(variables) == arity, f"{name}: input inventory")
    return statement(dict(id=name.lower() + "-equivalence", body=text, variables=variables))


def verify(inputs):
    source = ["import Std", "namespace Kernel"]
    checks, theorems = ["import Proofs"], []
    for name in QUERIES:
        path = inputs / name / "equivalence/query.smt2"
        source.append(decode(name, path.read_bytes()))
        theorem = f"Kernel.{name.lower()}_unsat"
        theorems.append(theorem)
        checks.extend([f"example : Kernel.{name.lower()}_equivalence := {theorem}",
                       f"#print axioms {theorem}"])
        print(f"{name} sha256 {QUERIES[name][1]}")
    source.append("end Kernel")
    proofs = (HERE / "Proofs.lean").read_text()
    require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|opaque)\b", proofs), "proof construct")
    with TemporaryDirectory(prefix="bridge-kernel-") as tmp:
        folder = Path(tmp)
        (folder / "Queries.lean").write_text("\n\n".join(source) + "\n")
        (folder / "Proofs.lean").write_text(proofs)
        (folder / "Audit.lean").write_text("\n".join(checks) + "\n")
        compile_lean(folder, "Queries")
        compile_lean(folder, "Proofs")
        audit(compile_lean(folder, "Audit"), theorems)
    print("PASS both emitted bridge XOR queries are unsatisfiable in the Lean translation")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", type=Path, default=INPUTS, help="transition-semantics output directory")
    verify(parser.parse_args().inputs)
