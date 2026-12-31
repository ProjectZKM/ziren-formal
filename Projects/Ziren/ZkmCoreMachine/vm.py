"""Shared import checks and theorem audits for Ziren machine components."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tomllib

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "tools"))
from sources import ROOT, require

# The hand-written half of Ziren's crates/fv, kept in this repository.
ZIRENDET = Path(__file__).resolve().parent / "ZirenDet"
UPSTREAM = "crates/fv/lean4"


def record(data, executable):
    """Git file mode, size and digest. The mode keeps the tree identical to upstream."""
    return {"mode": "100755" if executable else "100644", "bytes": len(data),
            "sha256": sha256(data).hexdigest()}


def tree(root):
    """Record of every file below root, by POSIX path. Python caches are not sources."""
    return {path.relative_to(root).as_posix(): record(path.read_bytes(), os.access(path, os.X_OK))
            for path in sorted(root.rglob("*"))
            if path.is_file() and "__pycache__" not in path.parts}


def zirendet(root=ZIRENDET):
    """Return the vendored crates/fv/lean4 tree once every file matches the manifest."""
    manifest = json.loads((root / "MANIFEST.json").read_text())
    recorded = manifest["files"] | manifest["licenses"]
    actual = {f"{UPSTREAM}/{path}": row for path, row in tree(root / "lean4").items()}
    actual.update({name: record((root / name).read_bytes(), False)
                   for name in manifest["licenses"]})
    changed = sorted(k for k in recorded.keys() | actual.keys() if recorded.get(k) != actual.get(k))
    require(not changed, f"Vendored ZirenDet differs from {root / 'MANIFEST.json'} {changed}")
    return root / "lean4"


def detach(repo):
    """Delete the staged upstream Lean tree. The extractor has to run without it."""
    shutil.rmtree(repo / UPSTREAM, ignore_errors=True)
    require(not (repo / UPSTREAM).exists(), f"Cannot remove {repo / UPSTREAM}")
    return repo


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
    entries += [(name, "") for name in
                re.findall(r"^'([^']+)' does not depend on any axioms$", output, re.MULTILINE)]
    require(len(entries) == len(expected) and set(dict(entries)) == expected,
            "Incomplete VM audit")
    for name, axioms in entries:
        extra = {a.strip() for a in axioms.split(",") if axioms} - allowed
        if negative:
            require(extra == {"sorryAx"}, f"Review the upstream proof of {name}")
            print(f"PASS rejected upstream {name} with sorryAx")
        else:
            require(not extra, f"Unexpected axioms in {name} {sorted(extra)}")
