"""Shared import checks and theorem audits for Ziren machine components."""
from pathlib import Path
import re
import subprocess
import sys
import tomllib

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "scripts"))
from sources import ROOT, require


def imports(path, before, after):
    """Restrict dependency closure while preserving every declaration and proof."""
    lines = path.read_text().splitlines(keepends=True)
    declared = [line for line in lines if line.startswith("import ")]
    require(declared == [f"import {mod}\n" for mod in before], f"Unexpected imports in {path}")
    start = lines.index(declared[0])
    require(lines[start:start + len(declared)] == declared, f"Noncontiguous imports in {path}")
    lines[start:start + len(declared)] = [f"import {mod}\n" for mod in after]
    path.write_text("".join(lines))


def audit(stage, env, path, expected, negative=False):
    result = subprocess.run(["lean", path], cwd=stage, env=env, text=True, stdout=subprocess.PIPE)
    output = result.stdout
    if not negative or result.returncode:
        print(output, end="")
    result.check_returncode()
    allowed = set(tomllib.loads((ROOT / "claims.toml").read_text())["allowed_axioms"])
    entries = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", output, re.MULTILINE)
    require(len(entries) == len(expected) and set(dict(entries)) == expected,
            "Incomplete VM audit")
    for name, axioms in entries:
        extra = {a.strip() for a in axioms.split(",")} - allowed
        if negative:
            require(extra == {"sorryAx"}, f"Review the upstream proof of {name}")
            print(f"PASS rejected upstream {name} with sorryAx")
        else:
            require(not extra, f"Unexpected axioms in {name} {sorted(extra)}")
