"""Extract both exports of the core chips, stage them and compile the theorems that connect them."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import importlib.util
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
# The folder check comes first, since it imports the check.py beside it.
sys.path[:0] = [str(HERE.parents[1] / "ZkmRecursionCore"), str(HERE.parents[3] / "tools"),
                str(HERE.parent)]
import folders
from sources import ROOT, WORK, require
import quiet
import reasons
import terms
import writer
from vm import imports, zirendet


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


integer = load("integer_check", HERE.parent / "Integer/check.py")
precompile = load("precompile_check", HERE.parent / "Precompile/check.py")
alu = integer.alu

MACHINE = HERE.parent.relative_to(ROOT)
PROOFS = HERE.relative_to(ROOT)
CHIPS = Path("ZirenDet/Chips")
PINS = HERE / "pins.json"
# Tables that the other chips look up. They have no constraints.
TABLES = {"Byte", "Program", "Range"}
# The CLO half of CloClz, which the Integer driver lowers with is_clz zero.
CLO = "CloClzClo"
# The modules that other drivers write, with the chip, the values of its columns and the digest.
# The base field chips do not mark their subtraction column 4 as a selector.
EXTRA = {CLO: ("CloClz", {64: 0, 65: 1}, integer.CHIPS[CLO][0]),
         **{f"{name}Sub": (name, {0: 1, 3: 0, 4: 1, 5: 0}, digest)
            for name, digest in precompile.TOWER_SUBTRACTION.items()}}
# Chips of the default run.
LIGHT = ["AddSub", "AddSubImm", "Bitwise", "BitwiseImm", "Lt", "LtImm", "ShiftLeft", "ShiftLeftImm",
         "ShiftRight", "ShiftRightImm", "Branch", "Jump", "LoadWord", "LoadNarrow", "StoreWord",
         "StoreNarrow", "MemoryUnaligned", "Mul", "DivRem", "MovCond", "CloClz", CLO, "MiscInstrs",
         "SyscallInstrs", "SyscallCore", "SyscallPrecompile", "SysLinux", "MemoryLocal", "MemoryBump",
         "MemoryGlobalInit", "MemoryGlobalFinalize", "MemoryImage", "MemoryProgram"]
# Files with the messages that the row theorems read.
MESSAGES = ["Step/Extraction", "Syscall/Extraction", "Receivers/Extraction"]
PRECOMPILES = [f"Precompile/{name}" for name in (
    "Extraction", "UintMessages", "EdwardsMessages", "WeierstrassMessages", "TowerMessages",
    "ShiftMessages")]
SHARED = ["Lookup/Domain", "Lookup/Extraction", "Lookup/Bytes", "Lookup/Proofs", "Lookup/Interactions",
          "Agreement/Table", "Agreement/Reify"]
# One row theorem carried over to the exported chip.
ADDITION = ["AddSub/Carry", "AddSub/AddSub", "Agreement/Addition"]
# The quiet rows of CloClz need an argument about the range of a sum.
COUNTING = "Agreement/CloClz"
OPAQUE = re.compile(r"(?<=^namespace byte_)(\w+)\n\n/-- Abstract helper: 2 input\(s\), \d output\(s\)\.[^/]*-/\n"
                    r"opaque rel : List F → List F → Prop\n", re.M)
# A premise of the determinism statements of KeccakSponge, which is not one of its constraints.
LAYERS = re.compile(r"^/-- Assumed on both rows: [^\n]* -/\ndef layerRel \(w : W\) : Prop :=\n[^\n]*\n\n",
                    re.M)


def relation(name, text):
    """The declarations of an extracted file without its generated proofs. The opaque byte
    helpers receive their table meaning as in the Alu and Integer checks."""
    start, end = text.index("namespace ZirenDet.Chips."), text.rindex('#print "PICUS_FILE_DONE"')
    body = re.sub(r"^/-- [^\n]* -/\ntheorem .*?\n\n(?=end )", "", text[start:end], flags=re.M | re.S)
    body = OPAQUE.sub(lambda m: f"{m[1]}\n\n" + (integer.SHIFT if m[1] == "shr_carry" else
                                                 alu.TABLE.format(op=m[1])), body)
    body = LAYERS.sub("", body)
    require(not re.search(r"\b(theorem|opaque|axiom|sorry|picus_\w+)\b", body),
            f"Unexpected declaration in {name}")
    return "\n".join(["import ZirenDet.Basic", f"import {'.'.join(MACHINE.parts)}.Lookup.Proofs",
                      "set_option maxRecDepth 8192", "set_option linter.dupNamespace false",
                      integer.narrow(body)])


def extract(stage, repo):
    """The extracted files, the lookups and the constraint tables of every chip."""
    snippets = stage / "empty"
    snippets.mkdir()
    env = dict(os.environ, CARGO_TARGET_DIR=str(WORK / "vm-target"), CARGO_PROFILE_DEV_DEBUG="0",
               PICUS_SNIPPET_DIR=str(snippets))
    examples = repo / "crates/fv/picus/examples"
    examples.mkdir(exist_ok=True)
    shutil.copyfile(HERE / "src/lookups.rs", examples / "agreement.rs")
    shutil.copyfile(HERE.parent / "Integer/src/driver.rs", examples / "integer.rs")
    shutil.copyfile(HERE.parent / "Precompile/src/subtraction.rs", examples / "subtraction.rs")
    run = ["cargo", "run", "--locked", "--quiet", "-p", "zkm-picus"]
    raw, log = stage / "raw", WORK / "agreement.log"
    with log.open("w") as stream:
        def cargo(*args):
            result = subprocess.run([*run, *args], cwd=repo, env=env, text=True, stderr=stream,
                                    stdout=subprocess.PIPE)
            require(result.returncode == 0, f"The Ziren extraction failed. See {log}")
            return result.stdout

        cargo("--", "--all", "--format", "lean", "--lean-out-dir", raw)
        cargo("--example", "integer", "--", raw, "CloClz")
        cargo("--example", "subtraction", "--", stage / "subtraction", *precompile.TOWER_SUBTRACTION)
        lookups = cargo("--example", "agreement")
    sources = {path.stem: path.read_text() for path in sorted((raw / CHIPS).glob("*.lean"))}
    sources |= {f"{path.stem}Sub": path.read_text()
                for path in (stage / "subtraction" / CHIPS).glob("*.lean")}
    core, _ = folders.sections(folders.probe(repo, folders.DRIVER))
    return sources, lookups, core


def digest(text):
    return sha256(text.encode()).hexdigest()


def compare(stored, found, what):
    changed = sorted(n for n in stored.keys() | found.keys() if stored.get(n) != found.get(n))
    require(not changed, f"Review the {what} of {', '.join(changed)}")


def plan(sources, lookups, core):
    """The reasons for every conjunct of every module."""
    chips = terms.chips(lookups)
    require(chips.keys() == core.keys() == sources.keys() - EXTRA.keys(), "The exports name different chips")
    found = {}
    for source in sorted(sources.keys() - TABLES):
        target, env, _ = EXTRA.get(source, (source, None, None))
        chip, folder = chips[target], terms.Folder(core[target])
        require((chip.preprocessed, chip.main) == (folder.preprocessed, folder.main),
                f"The exports of {target} have different widths")
        rows = []
        for x in terms.modules(relation(source, sources[source])):
            x.chip, x.file = re.search(r"^namespace ZirenDet\.Chips\.(\w+)$", sources[source], re.M)[1], source
            p = reasons.Search(folder, chip, x, env).plan()
            require(not p.missing, f"No reason for {len(p.missing)} conjuncts of {x.name}, such as "
                    f"{[x.conjuncts[i] for i in p.missing[:1]]}"[:2000])
            rows.append((x, p))
        found[source] = target, chip, folder, rows
    return chips, found


def summary(chips, found):
    """The digest of the lookups of each chip, and the conjuncts of each module by reason."""
    out = {name: {"lookups": digest(chip.text)} for name, chip in chips.items()}
    for source, (_, _, _, rows) in found.items():
        entry = out.setdefault(source, {})
        entry["modules"] = {}
        for x, p in rows:
            kinds = [r[0] for r in p.reasons]
            entry["modules"][x.name] = {k: kinds.count(k) for k in sorted(set(kinds))}
    return out


def lean(stage, env, module, limit):
    result = subprocess.run(["lean", "-M", str(limit), "-o", f"{module}.olean", f"{module}.lean"],
                            cwd=stage, env=env, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    require(result.returncode == 0, f"{module} fails\n{result.stdout[:4000]}")
    return result.stdout


def prepare(stage):
    """Stage the shared modules. The stage hides the objects that lake built below the same
    directories, so they are linked into it."""
    built = ROOT / ".lake/build/lib/lean/Projects"
    require((built / "Ziren/ZkmCoreMachine/Agreement/Checker/Cases.olean").is_file(),
            "Run lake build before this check")
    (stage / PROOFS).mkdir(parents=True)
    for source, target in ((built, stage / "Projects"), (built / "Ziren", stage / "Projects/Ziren")):
        for path in source.iterdir():
            if path.is_dir() and not (target / path.name).exists():
                (target / path.name).symlink_to(path, target_is_directory=True)
    (stage / PROOFS / "Checker").symlink_to(built / "Ziren/ZkmCoreMachine/Agreement/Checker",
                                            target_is_directory=True)
    field = stage / "ZirenDet/Spec/Field.lean"
    for name in ("Spec/Field", "Spec/Isa", "Tactic/Lib"):
        path = stage / f"ZirenDet/{name}.lean"
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(zirendet() / f"ZirenDet/{name}.lean", path)
    imports(field, ["Mathlib"], [
        "Mathlib.Algebra.Field.ZMod", "Mathlib.Tactic.NormNum.Prime", "Mathlib.Tactic.Positivity",
        "Mathlib.Tactic.CasesM", "Mathlib.Tactic.Ring", "Mathlib.Tactic.Linarith",
        "Mathlib.Tactic.LinearCombination"])
    (stage / "ZirenDet/Basic.lean").write_text("import ZirenDet.Spec.Field\n")
    for name in [*SHARED, *ADDITION, COUNTING]:
        path = stage / MACHINE / f"{name}.lean"
        path.parent.mkdir(exist_ok=True)
        shutil.copyfile(HERE.parent / f"{name}.lean", path)
    for name in ("ZirenDet/Chips", "Exported", "Agreement"):
        (stage / name).mkdir(exist_ok=True)
    # The Alu check puts the relations of its three chips into one file.
    (stage / alu.AIR).write_text("".join(f"import ZirenDet.Chips.{x}\n" for x in alu.CHIPS))
    return dict(os.environ, LEAN_NUM_THREADS="1",
                LEAN_PATH=os.pathsep.join((str(stage), os.environ["LEAN_PATH"])))


def audit(output, names):
    """Every theorem is printed with no axiom outside the allowed ones."""
    rows = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
                      output, re.M)
    require([n for n, _ in rows] == names, f"Incomplete audit of {names[:1]}")
    for name, used in rows:
        extra = {x.strip() for x in used.split(",") if x.strip()} - folders.AXIOMS
        require(not extra, f"Unexpected axioms in {name} {sorted(extra)}")


def agreement_text(source, found):
    """The theorems of one extracted file, with those on all rows of the chip."""
    target, chip, folder, rows = found[source]
    zeros = quiet.quiet(folder, chip, target) if source == target else None
    hints, others = None, []
    if zeros and target not in quiet.DERIVED:
        others = [env for name, env, _ in EXTRA.values() if name == target]
        envs = [p.env for x, p in rows if x.name != "top"] + others
        hints = quiet.Cases(folder, chip, target, zeros, envs)
    return writer.agreement(source, target, chip, folder, rows, zeros, hints, others)


def build(stage, env, sources, chips, found, selected, messages, args):
    """Compile the theorems of the selected chips. Returns their number."""
    for name in ("ZirenDet/Spec/Field", "ZirenDet/Basic", *(MACHINE / x for x in SHARED)):
        lean(stage, env, name, args.memory)

    def chip(source):
        target, chip, folder, rows = found[source]
        (stage / CHIPS / f"{source}.lean").write_text(relation(source, sources[source]))
        lean(stage, env, CHIPS / source, args.memory)
        if source == target:
            (stage / f"Exported/{target}.lean").write_text(writer.exported(target, folder, chip))
            lean(stage, env, f"Exported/{target}", args.memory)

    def agreement(source):
        target, chip, folder, rows = found[source]
        text, names = agreement_text(source, found)
        (stage / f"Agreement/{source}.lean").write_text(text)
        audit(lean(stage, env, f"Agreement/{source}", args.memory), names)
        return len(rows), len(names)

    # Large relations first.
    order = sorted(selected, key=lambda s: -len(sources[s]))
    with ThreadPoolExecutor(args.workers) as pool:
        list(pool.map(chip, order))
        counts = list(pool.map(agreement, order))
    for name in ("ZirenDet/Spec/Isa", "ZirenDet/Tactic/Lib", *(MACHINE / x for x in ADDITION)):
        output = lean(stage, env, name, args.memory)
    audit(output, ["Ziren.Agreement.AddSub.AddSub_is_add.add_row"])
    if "CloClz" in selected:
        audit(lean(stage, env, MACHINE / COUNTING, args.memory), ["Ziren.Agreement.CloClz.quiet"])
    plans = {(x.chip, x.name): (found[source][0], source, p)
             for source in selected for x, p in found[source][3]}
    total = 0
    if messages:
        lean(stage, env, alu.AIR.with_suffix(""), args.memory)
    for name in messages:
        path = MACHINE / name
        (stage / path).parent.mkdir(exist_ok=True)
        shutil.copyfile(ROOT / f"{path}.lean", stage / f"{path}.lean")
        lean(stage, env, path, args.memory)
        text, names = writer.messages(".".join(path.parts), (ROOT / f"{path}.lean").read_text(), plans, chips)
        target = f"Agreement/{name.replace('/', '')}"
        (stage / f"{target}.lean").write_text(text)
        audit(lean(stage, env, target, args.memory), names)
        total += len(names)
    return sum(a for a, _ in counts), sum(b for _, b in counts), total
