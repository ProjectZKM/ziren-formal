"""Recheck each cataloged theorem and record the axioms of its actual Lean term."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tools.reports import properties


def modules(catalog):
    return sorted({p["declaration"].removesuffix(".lean").replace("/", ".") for p in catalog.values()})


def verify(catalog, audit):
    imports = [f"import {m}" for m in modules(catalog)]
    names = sorted({name for p in catalog.values() for name in p["claims"]})
    code = "\n".join(imports + [f"#print axioms {name}" for name in names])+"\n"
    proc = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], cwd=ROOT, text=True,
                          input=code, stdout=subprocess.PIPE, timeout=180)
    print(proc.stdout, end="")
    proc.check_returncode()
    checked = audit(proc.stdout, names)
    return {k: {name: checked[name] for name in p["claims"]} for k,p in catalog.items()}


if __name__ == "__main__":
    subprocess.run(["lake", "build", *("+"+m for m in modules(properties.load(ROOT)))], cwd=ROOT, check=True)
