"""Require complete declaration coverage and keep the main conformance proof axiom-free."""
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
names = re.findall(r"^theorem ([\w.]+)", (ROOT/"Lib/Conformance.lean").read_text(), re.M)
expected = {"Lib.Conformance." + name for name in names}
output = subprocess.check_output(["lean", "-DwarningAsError=true", "tests/Conformance.lean"],
                                 cwd=ROOT, text=True)
print(output, end="")
reports = re.findall(r"^'([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
                     output, re.M)
if "Lib.Conformance.checked_run" not in expected or len(reports) != len(expected) or set(dict(reports)) != expected:
    raise SystemExit("Incomplete conformance audit")
for name, deps in reports:
    if deps and (name, deps) != ("Lib.Conformance.rejected", "propext"):
        raise SystemExit(f"Unexpected dependencies for {name} {deps}")
print(f"PASS {len(reports)} conformance theorems and kernel examples")
