"""Require a complete kernel axiom report for the shared bridge library."""
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def audit():
    source = (ROOT / "Lib/Bridge.lean").read_text()
    names = re.findall(r"^theorem ([\w.]+)", source, re.M)
    expected = {"Lib.Bridge." + name for name in names}
    result = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "tests/BridgeCore.lean"], text=True, cwd=ROOT)
    print(result, end="")
    reports = re.findall(r"^'([\w.]+)' (?:does not depend on any axioms|"
                         r"depends on axioms: \[([^\]]*)\])$", result, re.M)
    if not names or len(reports) != len(names) or {k for k, _ in reports} != expected:
        raise SystemExit("Incomplete bridge axiom report")
    for name, axioms in reports:
        extra = {a.strip() for a in axioms.split(",") if a.strip()} - {"propext", "Quot.sound"}
        if extra:
            raise SystemExit(f"Unexpected axioms in {name} {extra}")
    print(f"PASS {len(reports)} shared bridge theorems and kernel examples")


if __name__ == "__main__":
    audit()
