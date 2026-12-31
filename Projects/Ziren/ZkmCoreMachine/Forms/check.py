"""Regenerate the readable chip constraints and check their links to the raw extraction."""
import argparse
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
import tomllib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "tools"))
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))
from sources import ROOT, WORK, require
from vm import audit, imports, zirendet
import generate
from layout import Source


def sibling(name):
    spec = importlib.util.spec_from_file_location(f"{name.lower()}_check",
                                                  HERE.parent / name / "check.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


ALU, ADDSUB = sibling("Alu"), sibling("AddSub")
FORMS = HERE.relative_to(ROOT)
# Chips with hand proofs. Their raw digests are also pinned by the sibling checks.
HAND = {"AddSub": ADDSUB.CHIP_SHA256, **{name: pin[0] for name, pin in ALU.CHIPS.items()}}
THEOREMS = ["Word", "AddSub", "Alu", "Sltu"]
LINES = ['profile.dev.package.zkm-picus.debug="line-tables-only"',
         'profile.dev.package.zkm-core-machine.debug="line-tables-only"',
         'profile.dev.package.zkm-pcs.debug="line-tables-only"']
FIELD = ["Mathlib.Algebra.Field.ZMod", "Mathlib.Tactic.NormNum.Prime", "Mathlib.Tactic.Positivity",
         "Mathlib.Tactic.CasesM", "Mathlib.Tactic.Ring", "Mathlib.Tactic.Linarith",
         "Mathlib.Tactic.LinearCombination"]


def extract(stage, patched):
    """Run the pinned extractor on every chip, with or without the provenance patch."""
    stage.mkdir()
    repo = ALU.unpack(stage)
    out, snippets = stage / "out", stage / "empty"
    snippets.mkdir()
    env = dict(os.environ, CARGO_TARGET_DIR=str(WORK / "vm-target"),
               CARGO_PROFILE_DEV_DEBUG="0", PICUS_SNIPPET_DIR=str(snippets))
    config = []
    if patched:
        subprocess.run(["patch", "-p1", "-s", "-i", HERE / "picus.patch"], cwd=repo, check=True)
        env["PICUS_FORMS"] = "1"
        config = [arg for line in LINES for arg in ("--config", line)]
    subprocess.run(["cargo", "run", "--locked", "-p", "zkm-picus", *config, "--", "--all",
                    "--format", "lean", "--lean-out-dir", out],
                   cwd=repo, env=env, check=True, stdout=subprocess.DEVNULL)
    digests = {p.stem: sha256(p.read_bytes()).hexdigest()
               for p in sorted((out / "ZirenDet/Chips").glob("*.lean"))}
    return repo, out, digests


def regenerate(repo, out, digests, write):
    """Generate both forms of every chip and compare them with the committed files."""
    source = Source(repo)
    inventory, raw = {}, {}
    for chip, digest in digests.items():
        constraints, link, raw[chip], stats = generate.generate(repo, source, out, chip)
        inventory[chip] = {"sha256": digest, **stats}
        for directory, text in (("Constraints", constraints), ("Link", link)):
            path = HERE / directory / f"{chip}.lean"
            if write:
                path.parent.mkdir(exist_ok=True)
                path.write_text(text)
            require(path.is_file() and path.read_text() == text,
                    f"Unexpected {directory} form of {chip}. Review it with --write.")
    text = json.dumps(inventory, indent=1) + "\n"
    if write:
        (HERE / "inventory.json").write_text(text)
    require((HERE / "inventory.json").read_text() == text,
            "Unexpected inventory. Review it with --write.")
    for directory in ("Constraints", "Link"):
        require({p.stem for p in (HERE / directory).glob("*.lean")} == set(digests),
                f"Unexpected files in {directory}")
    return inventory, raw


def lean(stage, env, module, limit=None):
    """Compile one module and return its wall time and peak memory."""
    start = time.monotonic()
    process = subprocess.Popen(["lean", *(["-M", str(limit)] if limit else []),
                                "-o", f"{module}.olean", f"{module}.lean"], cwd=stage, env=env)
    _, status, usage = os.wait4(process.pid, 0)
    process.returncode = os.waitstatus_to_exitcode(status)
    return process.returncode, time.monotonic() - start, usage.ru_maxrss // 1024


def axioms(stage, env, path, expected):
    """The shared audit, without printing one line for each generated theorem."""
    output = subprocess.run(["lean", path], cwd=stage, env=env, text=True, check=True,
                            stdout=subprocess.PIPE).stdout
    allowed = set(tomllib.loads((ROOT / "claims.toml").read_text())["allowed_axioms"])
    entries = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any "
                         r"axioms)$", output, re.MULTILINE)
    require(len(entries) == len(expected) and set(dict(entries)) == expected,
            "Incomplete link audit")
    for name, used in entries:
        extra = {a.strip() for a in used.split(",") if a.strip()} - allowed
        require(not extra, f"Unexpected axioms in {name} {sorted(extra)}")


def links(stage, repo, inventory, raw, chips, limit):
    """Compile the raw declarations, the readable form and the link of each chip."""
    stage.mkdir()
    field = stage / "ZirenDet/Spec/Field.lean"
    field.parent.mkdir(parents=True)
    shutil.copyfile(zirendet() / "ZirenDet/Spec/Field.lean", field)
    imports(field, ["Mathlib"], FIELD)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(stage), os.environ["LEAN_PATH"])))
    require(lean(stage, env, "ZirenDet/Spec/Field")[0] == 0, "Field does not compile")
    (stage / "ZirenDet/Chips").mkdir()
    expected, failed, measured = set(), [], {}
    for chip in chips:
        (stage / f"ZirenDet/Chips/{chip}.lean").write_text(raw[chip])
        modules = [f"ZirenDet/Chips/{chip}"]
        for directory in ("Constraints", "Link"):
            path = FORMS / directory / f"{chip}.lean"
            (stage / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / path, stage / path)
            modules.append(str(path.with_suffix("")))
        for module in modules:
            code, seconds, memory = lean(stage, env, module, limit)
            if code:
                failed.append(module)
                break
        else:
            measured[chip] = (round(seconds, 1), memory)
            for m in inventory[chip]["modules"]:
                name = f"ZirenDet.Forms.{chip}.{m['ident']}"
                expected.add(f"{name}.link")
                if m["surjective"]:
                    expected.add(f"{name}.toRaw_surjective")
    require(not failed, f"Lean rejects {failed}")
    path = stage / "Links.lean"
    path.write_text("".join(f"import {'.'.join(FORMS.parts)}.Link.{chip}\n" for chip in chips)
                    + "".join(f"#print axioms {name}\n" for name in sorted(expected)))
    axioms(stage, env, path.name, expected)
    return expected, measured


def theorems(stage, repo, out, raw):
    """Check the theorems on the readable form against the staged hand proofs."""
    air = ALU.relations({name: (out / f"ZirenDet/Chips/{name}.lean").read_text()
                         for name in ALU.CHIPS})
    (stage / "ZirenDet/Chips").mkdir(parents=True)
    env = ALU.prepare(stage, air)
    shutil.copyfile(out / "ZirenDet/Basic.lean", stage / "ZirenDet/Basic.lean")
    for name in ALU.CHIPS:
        (stage / f"ZirenDet/Chips/{name}.lean").write_text("import ZirenDet.Chips.AluAIR\n")
    (stage / "ZirenDet/Chips/AddSub.lean").write_text(raw["AddSub"])
    addsub = ADDSUB.PROOFS
    copied = [addsub / "AddSub", addsub / "Existence", addsub / "Zero"]
    copied += [FORMS / directory / chip for chip in sorted(HAND)
               for directory in ("Constraints", "Link")]
    copied += [FORMS / name for name in THEOREMS]
    for path in [*copied, FORMS / "Audit"]:
        (stage / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / f"{path}.lean", stage / f"{path}.lean")
    ALU.compile(stage, env, [*ALU.BASE, *(ALU.PROOFS / name for name in ALU.MODULES),
                             "ZirenDet/Chips/AddSub", *(f"ZirenDet/Chips/{n}" for n in ALU.CHIPS),
                             *copied])
    expected = set()
    for name in THEOREMS:
        text = (HERE / f"{name}.lean").read_text()
        require(not re.search(r"\b(sorry|admit|axiom|opaque|native_decide)\b", text),
                f"Unexpected declaration in {name}")
        expected.update(f"ZirenDet.Forms.{t}" for t in re.findall(r"^theorem ([\w.]+)", text, re.M))
    audit(stage, env, FORMS / "Audit.lean", expected)
    return expected


def check(stage, args):
    repo, out, digests = extract(stage / "patched", True)
    for chip, digest in HAND.items():
        require(digests.get(chip) == digest, f"Review the new {chip} output")
    if args.pristine:
        require(extract(stage / "pristine", False)[2] == digests,
                "The provenance patch changes the extracted constraints")
        print(f"PASS the patch leaves all {len(digests)} extracted files unchanged", flush=True)
    inventory, raw = regenerate(repo, out, digests, args.write)
    require({c: v["sha256"] for c, v in inventory.items()} == digests, "Unexpected raw digests")
    linked = sum(len(v["modules"]) for v in inventory.values())
    skipped = sum(len(v["skipped"]) for v in inventory.values())
    print(f"PASS {len(digests)} raw digests and both generated forms, {linked} modules "
          f"with a link and {skipped} above the Lean constructor limit", flush=True)
    chips = sorted(digests) if args.all else sorted(HAND)
    expected, measured = links(stage / "links", repo, inventory, raw, chips, args.memory)
    print(f"PASS {len(expected)} link and surjectivity theorems of {len(chips)} chips", flush=True)
    if args.all:
        (WORK / "forms-links.json").write_text(json.dumps(measured, indent=1) + "\n")
        slow = sorted(measured.items(), key=lambda kv: -kv[1][0])[:5]
        print("Slowest links (seconds, MiB) " + ", ".join(f"{c} {t} {m}" for c, (t, m) in slow))
    names = theorems(stage / "hand", repo, out, raw)
    print(f"PASS {len(names)} theorems on the readable form of {len(HAND)} chips")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh the generated files")
    parser.add_argument("--all", action="store_true", help="compile the link of every chip")
    parser.add_argument("--pristine", action="store_true",
                        help="also run the extractor without the patch and compare its output")
    parser.add_argument("--memory", type=int, default=14000, help="Lean memory limit in MiB")
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        check(Path(directory), args)
