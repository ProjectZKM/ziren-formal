"""Audit the isolated margin theorems and the exact boundary evaluations."""
from pathlib import Path
import re
import subprocess
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FILES = [
    (HERE / "Proofs.lean", "Hyperliquid.Liquidation", 11),
    (HERE / "Boundary.lean", "Hyperliquid.Liquidation.Boundary", 9),
    (ROOT / "Claims/HyperliquidLiquidation.lean", "Formal", 2),
]


def audit():
    names = []
    for path, namespace, count in FILES:
        declarations = re.findall(r"^theorem (\w+) ", path.read_text(), re.M)
        if len(set(declarations)) != count:
            raise SystemExit(f"Review theorem inventory for {path}")
        names.extend(f"{namespace}.{name}" for name in declarations)

    program = "import Claims.HyperliquidLiquidation\nimport Projects.Hyperliquid.Liquidation.Boundary\n"
    program += "".join(f"#print axioms {name}\n" for name in names)
    output = subprocess.check_output(["lean", "-DwarningAsError=true", "--stdin"],
                                     input=program, cwd=ROOT, text=True)
    print(output, end="")
    rows = re.findall(r"^'([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
                      output, re.M)
    if len(rows) != len(names) or set(dict(rows)) != set(names):
        raise SystemExit("Incomplete liquidation audit")
    allowed = set(tomllib.loads((ROOT / "claims.toml").read_text())["allowed_axioms"])
    for name, deps in rows:
        extra = set(filter(None, deps.split(", "))) - allowed
        if extra:
            raise SystemExit(f"Unexpected axioms for {name} {sorted(extra)}")
    print(f"PASS {len(names)} isolated liquidation declarations including 9 kernel boundary tests")


if __name__ == "__main__":
    audit()
