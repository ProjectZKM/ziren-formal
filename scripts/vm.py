"""Regenerate the AddSub AIR and audit the local VM theorems with the pinned Lean toolchain."""
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tempfile
import tomllib

from sources import PINS, ROOT, SOURCES, WORK, download, require

CHIP = Path("ZirenDet/Chips/AddSub.lean")
CHIP_SHA256 = "19f53ead12e4b824c842e38a2478d124fc17e380dfb0574a9d189ecbc2913ace"
PROOFS = Path("VM/Ziren/ZkmCoreMachine")
BRIDGE = {"ZirenDet.Bridge.AddSub.add_computes_alu", "ZirenDet.Bridge.AddSub.sub_computes_alu"}
EXPECTED = BRIDGE | {
    "ZirenDet.Chips.AddSub.AddSub_is_add.deterministic",
    "ZirenDet.Chips.AddSub.AddSub_is_sub.deterministic",
    "ZirenDet.Chips.AddSub.top.postconditions",
    "ZirenDet.Bridge.AddSub.add_zero_write",
    "ZirenDet.Bridge.AddSub.sub_zero_write",
    "ZirenDet.Bridge.AddSub.add_zero_exists",
    "ZirenDet.Bridge.AddSub.sub_zero_exists",
    "ZirenDet.Bridge.AddSub.add_exists",
    "ZirenDet.Bridge.AddSub.sub_exists",
}


def extract(stage):
    pin = PINS["ProjectZKM/Ziren"]
    rev = pin["rev"]
    archive = SOURCES / f"{rev}.tgz"
    download(f"https://codeload.github.com/ProjectZKM/Ziren/tar.gz/{rev}",
             archive, pin["archive_sha256"])
    with tarfile.open(archive) as tar:
        tar.extractall(stage, filter="data")
    repo = stage / f"Ziren-{rev}"
    snippets = stage / "empty"
    snippets.mkdir()
    env = dict(os.environ, CARGO_TARGET_DIR=str(WORK / "vm-target"),
               CARGO_PROFILE_DEV_DEBUG="0", PICUS_SNIPPET_DIR=str(snippets))
    subprocess.run(["cargo", "run", "--locked", "-p", "zkm-picus", "--", "--chip", "AddSub",
                    "--format", "lean", "--lean-out-dir", stage], cwd=repo, env=env, check=True)
    chip = stage / CHIP
    digest = sha256(chip.read_bytes()).hexdigest()
    require(digest == CHIP_SHA256, f"Review the new AddSub output, SHA256 {digest}")
    shutil.copyfile(chip, WORK / "AddSub.lean")
    return repo / "crates/fv/lean4/ZirenDet"


def imports(path, before, after):
    """Restrict dependency closure while preserving every declaration and proof."""
    lines = path.read_text().splitlines(keepends=True)
    declared = [line for line in lines if line.startswith("import ")]
    require(declared == [f"import {mod}\n" for mod in before], f"Unexpected imports in {path}")
    start = lines.index(declared[0])
    require(lines[start:start + len(declared)] == declared, f"Noncontiguous imports in {path}")
    lines[start:start + len(declared)] = [f"import {mod}\n" for mod in after]
    path.write_text("".join(lines))


def build(stage, upstream):
    for rel in ("Spec/Isa", "Spec/Field", "Tactic/Lib", "Tactic/Safe"):
        src = upstream / f"{rel}.lean"
        dest = stage / "ZirenDet" / f"{rel}.lean"
        dest.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(src, dest)
    imports(stage / "ZirenDet/Spec/Field.lean", ["Mathlib"], [
        "Mathlib.Algebra.Field.ZMod", "Mathlib.Tactic.NormNum.Prime", "Mathlib.Tactic.Positivity",
        "Mathlib.Tactic.CasesM", "Mathlib.Tactic.Ring", "Mathlib.Tactic.Linarith",
        "Mathlib.Tactic.LinearCombination",
    ])
    imports(stage / CHIP, ["ZirenDet.Basic", "ZirenDet.Tactic.Replay", "ZirenDet.Proof.GadgetProofs"],
            ["ZirenDet.Basic", "ZirenDet.Tactic.Safe"])
    shutil.copytree(ROOT / "VM", stage / "VM", ignore=shutil.ignore_patterns("*.olean*"))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(stage), os.environ["LEAN_PATH"])))
    modules = ["ZirenDet/Spec/Isa", "ZirenDet/Spec/Field", "ZirenDet/Tactic/Lib",
               "ZirenDet/Tactic/Safe", "ZirenDet/Basic", CHIP.with_suffix(""),
               PROOFS / "Carry", PROOFS / "AddSub", PROOFS / "Existence", PROOFS / "Zero"]
    for mod in modules:
        print(f"Building {mod}", flush=True)
        subprocess.run(["lean", "-o", f"{mod}.olean", f"{mod}.lean"],
                       cwd=stage, env=env, check=True)
    return env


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


def check_upstream(stage, env, upstream):
    # Compile the original unfinished bridge separately as a negative control.
    path = stage / "Upstream.lean"
    commands = "".join(f"#print axioms {name}\n" for name in sorted(BRIDGE))
    path.write_text((upstream / "Bridge/AddSub.lean").read_text() + "\n" + commands)
    audit(stage, env, path.name, BRIDGE, negative=True)


def main():
    WORK.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        stage = Path(tmp)
        upstream = extract(stage)
        env = build(stage, upstream)
        audit(stage, env, "VM/Audit.lean", EXPECTED)
        check_upstream(stage, env, upstream)
    print("PASS AddSub determinism, selector shape, ISA agreement and local operand existence")


if __name__ == "__main__":
    main()
