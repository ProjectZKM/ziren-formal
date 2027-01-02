"""Require one Lean dependency report per principal theorem and regression group."""
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FILES = [
    (HERE / "Proofs.lean", "Metis.ERC20.Principal", 11),
    (HERE / "Tests.lean", "Metis.ERC20.Principal.Tests", 9),
    (ROOT / "Claims/MetisPrincipal.lean", "Formal", 2),
]

STRICT = {"Metis.ERC20.Principal.bound_identity"}


def audit():
    names = []
    for path, ns, count in FILES:
        declarations = re.findall(r"^theorem (\w+) ", path.read_text(), re.M)
        if len(set(declarations)) != count:
            raise SystemExit(f"Review theorem inventory for {path}")
        names.extend(f"{ns}.{name}" for name in declarations)
    program = "import Claims.MetisPrincipal\nimport Composition.Metis.Principal.Tests\n"
    program += "".join(f"#print axioms {name}\n" for name in names)
    output = subprocess.check_output(["lean", "-DwarningAsError=true", "--stdin"],
                                     input=program, cwd=ROOT, text=True)
    print(output, end="")
    rows = re.findall(r"^'([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
                      output, re.M)
    if len(rows) != len(names) or set(dict(rows)) != set(names):
        raise SystemExit("Incomplete principal audit")
    if not STRICT <= set(names):
        raise SystemExit("Review the strict principal theorems")
    for name, deps in rows:
        extra = set(filter(None, deps.split(", "))) - {"propext", "Quot.sound"}
        # Lean v4.37.0 defines `WellFounded.fixF` with `Classical.choice` (leanprover/lean4#14892).
        # `Nat.lor` is defined through it, and the model's retired word is `(cutoff <<< 8) ||| 3`.
        # The statements in STRICT do not mention the word, so their proofs must avoid the axiom.
        if name not in STRICT:
            extra -= {"Classical.choice"}
        if extra:
            raise SystemExit(f"Unexpected axioms for {name} {sorted(extra)}")
    print(f"PASS {len(names)} principal declarations including 9 kernel regression groups")


if __name__ == "__main__":
    audit()
