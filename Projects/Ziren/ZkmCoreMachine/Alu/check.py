"""Regenerate the ALU relations and audit their agreement with the MIPS semantics."""
import argparse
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

MACHINE = HERE.parent.relative_to(ROOT)
PROOFS = HERE.relative_to(ROOT)
AIR = Path("ZirenDet/Chips/AluAIR.lean")
# Each generated file, with its number of determinism and selector proofs.
CHIPS = {
    "Bitwise": ("0c963562b9cfc533f94822d09185f04e8058041f84b643aa09267fb3b00fbc30", 5),
    "Lt": ("825c0538c6fd1bce936f05d09d665509c5eb2889fb559af8f8b8c5c49c98683f", 3),
    "ShiftLeft": ("df205b7b6cf21ccacda30f03bd63873c52bc7b8240f0fc7df0cca7507b32157a", 1),
}
INSTRUCTIONS = ("slt", "sltu", "and", "or", "xor", "nor", "sll")
OPAQUE = """/-- Abstract helper: 2 input(s), 1 output(s).  Its relation is left opaque; every
caller takes its determinism as a hypothesis. -/
opaque rel : List F → List F → Prop
"""
TABLE = """/-- Membership of the lookup `(operation, a, 0, b, c)` in the extracted Byte table. -/
def rel : List F → List F → Prop
  | [b, c], [a] => Ziren.Lookup.InTable (Ziren.Lookup.bitwise a.val b.val c.val .is_{op})
  | _, _ => False
"""
SUPPORT = ["ZirenDet/Spec/Field", "ZirenDet/Spec/Isa", "ZirenDet/Tactic/Lib", "ZirenDet/Basic"]
IMPORTED = [MACHINE / name for name in ("Lookup/Domain", "Lookup/Extraction", "Lookup/Proofs",
                                        "AddSub/Carry")]
MODULES = ["Word", "Tables", "Lt", "Bitwise", "ShiftLeft", "Existence", "Extraction", "Source"]


def unpack(stage):
    pin = PINS["ProjectZKM/Ziren"]
    rev = pin["rev"]
    archive = SOURCES / f"{rev}.tgz"
    download(f"https://codeload.github.com/ProjectZKM/Ziren/tar.gz/{rev}",
             archive, pin["archive_sha256"])
    with tarfile.open(archive) as tar:
        tar.extractall(stage, filter="data")
    return detach(stage / f"Ziren-{rev}")


def generate(stage, repo):
    """Run the pinned Picus extractor and return the source of each chip."""
    snippets = stage / "empty"
    snippets.mkdir()
    env = dict(os.environ, CARGO_TARGET_DIR=str(WORK / "vm-target"),
               CARGO_PROFILE_DEV_DEBUG="0", PICUS_SNIPPET_DIR=str(snippets))
    chips = [arg for name in CHIPS for arg in ("--chip", name)]
    subprocess.run(["cargo", "run", "--locked", "-p", "zkm-picus", "--", *chips,
                    "--format", "lean", "--lean-out-dir", stage], cwd=repo, env=env, check=True)
    return {name: (stage / f"ZirenDet/Chips/{name}.lean").read_text() for name in CHIPS}


def relations(sources):
    """Keep the generated declarations and give the opaque byte helpers their table meaning."""
    blocks = ["import ZirenDet.Basic", f"import {'.'.join(MACHINE.parts)}.Lookup.Proofs",
              "set_option maxRecDepth 8192", "set_option linter.dupNamespace false"]
    for name, (_, proofs) in CHIPS.items():
        text = sources[name]
        start = text.index("namespace ZirenDet.Chips.")
        end = text.rindex('#print "PICUS_FILE_DONE"')
        body, count = re.subn(r"^/-- [^\n]* -/\ntheorem .*?\n\n(?=end )", "",
                              text[start:end], flags=re.MULTILINE | re.DOTALL)
        require(count == proofs, f"Unexpected theorems in {name}")
        body = re.sub(r"(?<=^namespace byte_)(and|or|xor|nor)\n\n" + re.escape(OPAQUE),
                      lambda m: f"{m[1]}\n\n" + TABLE.format(op=m[1]), body, flags=re.MULTILINE)
        require(not re.search(r"\b(theorem|opaque|axiom|sorry|picus_\w+)\b", body),
                f"Unexpected declaration in {name}")
        blocks.append(body)
    return "\n".join(blocks)


def project(manifest, target, *args):
    return subprocess.check_output(
        ["cargo", "run", "--locked", "--quiet", "--manifest-path", manifest / "Cargo.toml",
         "--", *args], cwd=manifest, text=True,
        env=dict(os.environ, CARGO_TARGET_DIR=str(WORK / target)))


def prepare(stage, air):
    """Stage the relations, the vendored specification and the local proofs."""
    upstream = zirendet()
    for mod in SUPPORT[:-1]:
        dest = stage / f"{mod}.lean"
        dest.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(upstream / f"{mod}.lean", dest)
    imports(stage / "ZirenDet/Spec/Field.lean", ["Mathlib"], [
        "Mathlib.Algebra.Field.ZMod", "Mathlib.Tactic.NormNum.Prime", "Mathlib.Tactic.Positivity",
        "Mathlib.Tactic.CasesM", "Mathlib.Tactic.Ring", "Mathlib.Tactic.Linarith",
        "Mathlib.Tactic.LinearCombination",
    ])
    (stage / AIR).write_text(air)
    for path in [f"{mod}.lean" for mod in IMPORTED] + \
            [PROOFS / f"{name}.lean" for name in [*MODULES, "Audit"]]:
        (stage / path).parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(ROOT / path, stage / path)
    return dict(os.environ, LEAN_PATH=os.pathsep.join((str(stage), os.environ["LEAN_PATH"])))


def compile(stage, env, modules):
    for mod in modules:
        print(f"Building {mod}", flush=True)
        subprocess.run(["lean", "-o", f"{mod}.olean", f"{mod}.lean"],
                       cwd=stage, env=env, check=True)


BASE = [*SUPPORT, *IMPORTED, AIR.with_suffix("")]


def claims():
    """Every public theorem of the component is audited."""
    names = set()
    for name in MODULES:
        names.update(re.findall(r"^theorem (\w+)", (HERE / f"{name}.lean").read_text(), re.M))
    missing = {f"{op}_{kind}" for op in INSTRUCTIONS for kind in ("computes_alu", "exists")} - names
    require(not missing, f"Missing instruction theorems {sorted(missing)}")
    return {f"ZirenDet.Bridge.Alu.{name}" for name in names}


def check(stage, write):
    repo = unpack(stage)
    sources = generate(stage, repo)
    for name, (digest, _) in CHIPS.items():
        actual = sha256(sources[name].encode()).hexdigest()
        require(actual == digest, f"Review the new {name} output, SHA256 {actual}")
    air = relations(sources)
    require(air.count("Ziren.Lookup.InTable") == 4, "Review the byte helpers")
    table = project(HERE.parent / "Lookup", "lookup", repo)
    require(table == (HERE.parent / "Lookup/Extraction.lean").read_text(),
            "Unexpected lookup projection. Review it with Lookup/check.py --write.")
    (stage / AIR).write_text(air)
    source = project(HERE, "alu", repo, stage / AIR)
    if write:
        (HERE / "Extraction.lean").write_text(source)
    require(source == (HERE / "Extraction.lean").read_text(),
            "Unexpected ALU projection. Review it with --write.")
    print("PASS AIR digests, byte tables, opcodes, byte sends and limb weights", flush=True)
    env = prepare(stage, air)
    compile(stage, env, [*BASE, *(PROOFS / name for name in MODULES)])
    expected = claims()
    audit(stage, env, PROOFS / "Audit.lean", expected)
    print(f"PASS {len(INSTRUCTIONS)} ALU instructions, results and operand existence, "
          f"{len(expected)} theorems")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh the source projection")
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        check(Path(directory), args.write)
