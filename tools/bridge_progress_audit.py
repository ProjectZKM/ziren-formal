"""Compile the progress examples and audit each named theorem in this suite."""
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
TEST = "tests/BridgeProgress.lean"
SOURCES = {
    "Lib/BridgeProgress.lean": ("Lib.BridgeProgress", 6),
    "Composition/Metis/ERC20/Progress.lean": ("Metis.ERC20.Progress", 7),
    "Composition/BitVM/Progress.lean": ("Composition.BitVM.Progress", 6),
    "Claims/BridgeProgress.lean": ("Formal", 2),
    TEST: ("BridgeProgressTests", 2),
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def audit():
    names = []
    for source, (namespace, expected) in SOURCES.items():
        body = re.sub(r"/-.*?-/|--[^\n]*", "", (ROOT / source).read_text(), flags=re.S)
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|opaque)\b", body):
            raise SystemExit(f"Unsupported proof construct in {source}")
        theorems = re.findall(r"^theorem ([\w.]+)", body, re.M)
        if len(theorems) != expected or len(set(theorems)) != expected:
            raise SystemExit(f"Review theorem inventory in {source}")
        names.extend(f"{namespace}.{name}" for name in theorems)
    checks = (ROOT / TEST).read_text()
    examples = len(re.findall("^example :", checks, re.M))
    if examples != 19:
        raise SystemExit("Review bridge progress examples")
    report = "\n".join(f"#print axioms {name}" for name in names)
    run = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], cwd=ROOT, text=True,
                         input=f"{checks}\n{report}\n", stdout=subprocess.PIPE)
    print(run.stdout, end="")
    run.check_returncode()
    records = re.findall(r"^'([\w.]+)' (?:does not depend on any axioms|"
                         r"depends on axioms: \[([^\]]*)\])$", run.stdout, re.M)
    if [name for name, _ in records] != names:
        raise SystemExit("Incomplete bridge progress axiom report")
    for name, axioms in records:
        extra = {a.strip() for a in axioms.split(",") if a.strip()} - ALLOWED
        if extra:
            raise SystemExit(f"Unexpected axioms in {name} {extra}")
    print(f"PASS {len(records)} bridge progress theorems and {examples} kernel checks")


if __name__ == "__main__":
    audit()
