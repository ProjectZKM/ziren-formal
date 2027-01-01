"""Audit the generic finite replay laws and run the kernel examples."""
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "Lib/Simulation.lean"
TEST = ROOT / "tests/SimulationCore.lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def audit():
    for path in (LIB, TEST):
        body = re.sub(r"/-.*?-/|--[^\n]*", "", path.read_text(), flags=re.S)
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|opaque)\b", body):
            raise SystemExit(f"Unsupported proof construct in {path.name}")
    names = ["Lib.Simulation." + n for n in re.findall(r"^theorem (\w+)", LIB.read_text(), re.M)]
    examples = len(re.findall(r"^example :", TEST.read_text(), re.M))
    if len(names) != 17 or len(set(names)) != len(names) or examples != 14:
        raise SystemExit("Review the simulation theorem and example inventory")
    result = subprocess.run(["lean", "-DwarningAsError=true", str(TEST.relative_to(ROOT))],
                            cwd=ROOT, text=True, stdout=subprocess.PIPE)
    print(result.stdout, end="")
    result.check_returncode()
    rows = re.findall(r"^'([\w.]+)' (?:does not depend on any axioms|"
                      r"depends on axioms: \[([^\]]*)\])$", result.stdout, re.M)
    if [name for name, _ in rows] != names:
        raise SystemExit("Incomplete simulation axiom report")
    for name, used in rows:
        extra = {item.strip() for item in used.split(",") if item.strip()} - ALLOWED
        if extra:
            raise SystemExit(f"Unexpected axioms for {name} {extra}")
    print(f"PASS {len(names)} simulation theorems and {examples} kernel examples")


if __name__ == "__main__":
    audit()
