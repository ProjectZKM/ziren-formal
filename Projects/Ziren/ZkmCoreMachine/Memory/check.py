"""Regenerate the memory relations and check the independent bridge theorems."""
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "tools"))
sys.path.insert(0, str(HERE.parent))
from sources import PINS, ROOT, SOURCES, WORK, download, require
from vm import audit, detach, imports, zirendet

PROOFS = HERE.relative_to(ROOT)
CHIPS = {
    "MemoryBump": "0be7d458c420688e6a7a9294de55ffb851625e1e44948d1668bef31f5b24e0c3",
    "MemoryGlobalInit": "19823a449bb9ed19e60a5e9a5a7e845ec8de6a57914b5b6512aeda527fc65d21",
    "MemoryGlobalFinalize": "1c51282d0236261e9bc07919f0cc3d230ce138400f0579bd7296d53581c03405",
    "MemoryLocal": "1b87225fa44846270292f40173cf11967f7131adb44c861dc01c8ed815277f08",
    "LoadWord": "68778934c393970ebe639f0b055e789e736c8f4848f850f9c711e7f5ba50981a",
    "StoreWord": "c1bd72b79160dc63685f93aba7c5f8d7226624d2572c81180a3f440dfa2a7685",
}

# The lines that build the Memory tuples modelled by hand in Bus.lean, below
# crates/core/machine/src, with the SHA-256 digest of each range.
REVIEWED = {
    ("air/memory.rs", 87, 109): "859582b10d54de332a79e51276959d055aba0df86a44aff204cd7929307acb28",
    ("air/memory.rs", 150, 170): "615c1ad6ddad5fbd1444004296815c73035944c18096b52645e2ba06f2d6e2c8",
    ("memory/local.rs", 234, 256): "68557622b0b5f8890ef3a2c326b8c2769bc2008b3d0187f52fb87694546764c4",
    ("memory/global.rs", 421, 434): "acc6c78331a5aa8e6b6b1f8bffcff756673af72016432deae6d740ca167e9296",
    ("memory/image.rs", 133, 138): "1668ccda9688bb4d29c31661ec2e9432cdb862b4310320ef31c6dfb1211aa3cc",
}


def reviewed(machine, table=REVIEWED):
    """Require the reviewed line ranges of the pinned source."""
    for (name, first, last), digest in table.items():
        lines = (machine / name).read_text().splitlines()[first - 1:last]
        require(sha256("\n".join(lines).encode()).hexdigest() == digest,
                f"Review the Memory tuples of {name} lines {first} to {last}")


def declarations(stage):
    """Keep the exact generated declarations. Exclude tactic proofs and their setup."""
    path = stage / "ZirenDet/Chips"
    blocks = ["import ZirenDet.Basic\nset_option maxRecDepth 8192\nset_option linter.dupNamespace false\n"]
    for name, digest in CHIPS.items():
        source = path / f"{name}.lean"
        require(sha256(source.read_bytes()).hexdigest() == digest, f"Review new {name} output")
        text = source.read_text()
        start = text.index("namespace ZirenDet.Chips.")
        end = text.rindex('#print "PICUS_FILE_DONE"')
        body, count = re.subn(r"^/-- [^\n]* -/\ntheorem .*?\n\n(?=end )", "",
                              text[start:end], flags=re.MULTILINE | re.DOTALL)
        require(count == (3 if name in {"LoadWord", "StoreWord"} else 1), name)
        require("theorem " not in body and "picus_safe" not in body, name)
        blocks.append(body)
    (path / "MemoryAIR.lean").write_text("\n".join(blocks))


CLAIMS = {
    "clock", "ordered", "bump", "address", "increasing",
    "init_layout", "init_first", "init_value", "init_step", "init_deterministic",
    "final_layout", "final_step", "final_deterministic", "local_bus",
    "lw_value", "lw_order", "sw_value", "sw_order", "sw_lw",
    "init_above", "final_above", "smallSum", "init_exists", "init_image_window", "bump_exists",
    "local_deterministic", "sw_time", "sw_lw_edge", "init_nonzero", "init_guard", "final_guard",
    "later_iff", "stamp_inj", "cell_inj", "consistent", "last_write", "first_read", "local_sum",
    "global_checked", "final_increasing", "final_distinct", "bump_touch", "lw_time", "lw_touch", "sw_touch", "sw_lw_last",
}


def extract(stage):
    pin = PINS["ProjectZKM/Ziren"]
    rev = pin["rev"]
    archive = SOURCES / f"{rev}.tgz"
    download(f"https://codeload.github.com/ProjectZKM/Ziren/tar.gz/{rev}",
             archive, pin["archive_sha256"])
    with tarfile.open(archive) as tar:
        tar.extractall(stage, filter="data")
    repo = detach(stage / f"Ziren-{rev}")
    reviewed(repo / "crates/core/machine/src")
    snippets = stage / "empty"
    snippets.mkdir()
    env = dict(os.environ, CARGO_TARGET_DIR=str(WORK / "vm-target"),
               CARGO_PROFILE_DEV_DEBUG="0", PICUS_SNIPPET_DIR=str(snippets))
    args = [a for name in CHIPS for a in ("--chip", name)]
    subprocess.run(["cargo", "run", "--locked", "-p", "zkm-picus", "--",
                    *args, "--format", "lean", "--lean-out-dir", stage],
                   cwd=repo, env=env, check=True)
    declarations(stage)
    return zirendet() / "ZirenDet"


def check(stage):
    upstream = extract(stage)
    for mod in ("Spec/Field", "Tactic/Lib"):
        dest = stage / "ZirenDet" / f"{mod}.lean"
        dest.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(upstream / f"{mod}.lean", dest)
    imports(stage / "ZirenDet/Spec/Field.lean", ["Mathlib"], [
        "Mathlib.Algebra.Field.ZMod", "Mathlib.Tactic.NormNum.Prime", "Mathlib.Tactic.Positivity",
        "Mathlib.Tactic.CasesM", "Mathlib.Tactic.Ring", "Mathlib.Tactic.Linarith",
        "Mathlib.Tactic.LinearCombination",
    ])
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(stage), os.environ["LEAN_PATH"])))
    (stage / PROOFS).mkdir(parents=True)
    modules = ["ZirenDet/Spec/Field", "ZirenDet/Tactic/Lib", "ZirenDet/Basic",
               "ZirenDet/Chips/MemoryAIR"]
    proofs = ["Order", "Global", "Local", "Word", "Composition", "Bus"]
    for proof in proofs:
        shutil.copyfile(HERE / f"{proof}.lean", stage / PROOFS / f"{proof}.lean")
        modules.append(str(PROOFS / proof))
    for mod in modules:
        print(f"Building {mod}", flush=True)
        subprocess.run(["lean", "-o", f"{mod}.olean", f"{mod}.lean"],
                       cwd=stage, env=env, check=True)
    expected = {"ZirenDet.Bridge.Memory." + name for name in CLAIMS}
    path = stage / "Audit.lean"
    path.write_text("".join(f"import {'.'.join(PROOFS.parts)}.{name}\n" for name in proofs) +
                    "".join(f"#print axioms {name}\n" for name in sorted(expected)))
    audit(stage, env, path.name, expected)
    print(f"PASS memory AIR, {len(CHIPS)} chips and {len(expected)} theorems")


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        check(Path(directory))
