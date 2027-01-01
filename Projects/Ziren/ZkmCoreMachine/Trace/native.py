"""Test the Picus extraction on real and perturbed rows. This is evidence on the tested rows, not a proof."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "tools"))
sys.path.insert(0, str(HERE.parent))
from sources import PINS, ROOT, SOURCES, WORK, download, require
from vm import audit, zirendet

sys.path.insert(0, str(HERE))
import compare

MACHINE = HERE.parent.relative_to(ROOT)
# SHA-256 of the sorted name -> SHA-256 map of the 72 chip files that the unmodified extractor
# writes for `--all --format lean`. The patched extractor must write the same files.
CHIPS = "e682f78e07ce1f0cce204738629c273d9cec906e89d78785fa663130bd7ab850"
# Files that other targets pin with the same options.
PINNED = {
    "AddSub": "19f53ead12e4b824c842e38a2478d124fc17e380dfb0574a9d189ecbc2913ace",
    "Bitwise": "0c963562b9cfc533f94822d09185f04e8058041f84b643aa09267fb3b00fbc30",
    "Lt": "825c0538c6fd1bce936f05d09d665509c5eb2889fb559af8f8b8c5c49c98683f",
    "ShiftLeft": "df205b7b6cf21ccacda30f03bd63873c52bc7b8240f0fc7df0cca7507b32157a",
}
SUPPORT = ["ZirenDet/Spec/Field", "ZirenDet/Tactic/Lib", "ZirenDet/Basic"]
LOCAL = [MACHINE / "Lookup/Domain", MACHINE / "Lookup/Extraction", MACHINE / "Lookup/Proofs",
         MACHINE / "Trace/Tables", MACHINE / "Trace/Eval"]
OPAQUE = (r"/-- Abstract helper: [^\n]*\n[^\n]*-/\n"
          r"opaque rel : List F → List F → Prop\n")
TABLE = {"byte_and": "bitwiseRel .is_and", "byte_or": "bitwiseRel .is_or",
         "byte_xor": "bitwiseRel .is_xor", "byte_nor": "bitwiseRel .is_nor",
         "byte_shr_carry": "shrCarryRel"}
# Lean 4.35 has no runtime representation for a structure with more than 255 fields.
# The chip modules are data for the kernel; the evaluators read arrays instead.
# Without the injectivity and size lemmas a structure with 3,500 fields elaborates in under a
# minute. Neither option changes the structure or a definition over it.
CODEGEN = ("run_cmd Lean.compileDeclsRef.set (fun _ _ => pure ())\n"
           "set_option genInjectivity false\nset_option genSizeOfSpec false\n")
THEOREMS = {"Ziren.Trace.bitwise_table", "Ziren.Trace.shr_carry_table"}
CHUNK = 48
# Alterations of the extracted AddSub module that the comparison must notice: a constraint
# that no longer constrains, a byte bound that no longer bounds and a port that names another
# column. The first two hold on every real row and are found by the perturbed rows only.
CONTROLS = [
    ("a dropped constraint",
     "  (w.v2 * ((((w.v22 + w.v27) - w.v17) * ((256 : F)⁻¹)) * "
     "((((w.v22 + w.v27) - w.v17) * ((256 : F)⁻¹)) - (1 : F)))) = 0 ∧\n",
     "  (w.v2 * (0 : F)) = 0 ∧\n", "constraint value", True),
    ("a dropped byte bound", "  (w.v22).val ≤ 255 ∧\n", "  (w.v22).val ≤ 2130706432 ∧\n",
     "interface bound", True),
    ("a misnamed port", "def outputs (w : W) : List F :=\n  [w.v6, w.v315, w.v1,",
     "def outputs (w : W) : List F :=\n  [w.v6, w.v315, w.v0,", "port value", False),
]
# Modules and chips evaluated, modules without a real row, and chips without a Lean module.
EXPECTED = (159, 69, ["AddSubImm.AddSubImm_is_sub"], ["Byte", "Program", "Range"])


def unpack(stage):
    pin = PINS["ProjectZKM/Ziren"]
    rev = pin["rev"]
    archive = SOURCES / f"{rev}.tgz"
    download(f"https://codeload.github.com/ProjectZKM/Ziren/tar.gz/{rev}",
             archive, pin["archive_sha256"])
    with tarfile.open(archive) as tar:
        tar.extractall(stage, filter="data")


def fingerprint(files):
    return sha256(json.dumps(files, sort_keys=True).encode()).hexdigest()


def extract(stage, cap, mutations, seed, chips=(), profile="dev"):
    """Add the row outputs to the pinned extractor, then write the Lean files and the rows."""
    collector = stage / "collect"
    subprocess.run(["rustc", "--edition=2021", HERE / "extractor/collect.rs", "-o", collector],
                   check=True)
    target = "vm-target" if profile == "dev" else f"trace-target-{profile}"
    subprocess.run([collector, stage, PINS["ProjectZKM/Ziren"]["rev"], WORK / target,
                    str(cap), str(mutations), str(seed), *chips], check=True,
                   env=dict(os.environ, ZF_PICUS_PROFILE=profile))
    files = {p.stem: sha256(p.read_bytes()).hexdigest()
             for p in (stage / "lean/ZirenDet/Chips").glob("*.lean")}
    for name, digest in PINNED.items():
        require(files[name] == digest, f"Review the new {name} output, SHA256 {files[name]}")
    require(len(files) == 72 and fingerprint(files) == CHIPS,
            f"The patched extractor changes the Lean output, fingerprint {fingerprint(files)}")
    (stage / "pending").rename(stage / "rows")
    print("PASS the patched extractor writes the 72 pinned chip files", flush=True)
    return zirendet()


def chip_module(text):
    """Keep every generated definition; drop the proofs and give the byte helpers their table."""
    start = text.index("namespace ZirenDet.Chips.")
    end = text.rindex('#print "PICUS_FILE_DONE"')
    body = re.sub(r"^/-- [^\n]* -/\ntheorem .*?\n\n(?=end )", "", text[start:end],
                  flags=re.M | re.S)
    # KeccakSponge names a relation that sumchecks outside the AIR establish.
    body = re.sub(r"^/-- Assumed on both rows[^\n]* -/\ndef \w+ \(w : W\) : Prop :=\n[^\n]*\n\n",
                  "", body, flags=re.M)

    def table(match):
        name = match[1]
        if name not in TABLE:
            # A chip that is a table has no constraints: Picus writes only an opaque relation.
            return f"namespace {name}\n\n"
        return (f"namespace {name}\n\n@[reducible] def rel : List F → List F → Prop :=\n"
                f"  Ziren.Trace.{TABLE[name]}\n")
    body = re.sub(r"namespace (\w+)\n\n" + OPAQUE, table, body)
    require(not re.search(r"\b(theorem|opaque|axiom|sorry|picus_\w+)\b", body),
            "Unexpected declaration in a chip module")
    return ("import ZirenDet.Basic\n"
            f"import {'.'.join(MACHINE.parts)}.Trace.Tables\n{CODEGEN}"
            "set_option maxRecDepth 4000000\nset_option maxHeartbeats 0\n"
            "set_option linter.dupNamespace false\n\n" + body)


def lean(stage, env, module, output=True):
    command = ["lean", "-o", f"{module}.olean", f"{module}.lean"] if output else \
        ["lean", f"{module}.lean"]
    result = subprocess.run(command, cwd=stage, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(result.returncode == 0, f"lean {module} failed\n{result.stdout[-4000:]}")
    return result.stdout


def prepare(stage, upstream):
    for module in SUPPORT:
        (stage / module).parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(upstream / f"{module}.lean", stage / f"{module}.lean")
    field = stage / "ZirenDet/Spec/Field.lean"
    text = field.read_text()
    require(text.count("import Mathlib\n") == 1, "Unexpected imports in the field module")
    field.write_text(text.replace("import Mathlib\n", "".join(f"import {m}\n" for m in [
        "Mathlib.Algebra.Field.ZMod", "Mathlib.Tactic.NormNum.Prime", "Mathlib.Tactic.Positivity",
        "Mathlib.Tactic.CasesM", "Mathlib.Tactic.Ring", "Mathlib.Tactic.Linarith",
        "Mathlib.Tactic.LinearCombination"])))
    for module in LOCAL:
        (stage / module).parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(ROOT / f"{module}.lean", stage / f"{module}.lean")
    env = dict(os.environ, LEAN_NUM_THREADS="1",
               LEAN_PATH=os.pathsep.join((str(stage), os.environ["LEAN_PATH"])))
    for module in [*SUPPORT, *LOCAL]:
        lean(stage, env, module)
    (stage / "ZirenDet/Chips").mkdir()
    (stage / "TablesAudit.lean").write_text(
        f"import {'.'.join(MACHINE.parts)}.Trace.Tables\n"
        + "".join(f"#print axioms {name}\n" for name in sorted(THEOREMS)))
    audit(stage, env, "TablesAudit.lean", THEOREMS)
    return env


def fields(text, chip, module):
    """The field names of `W` in the staged chip file."""
    block = text.split(f"namespace {module}\n", 1)[1].split("structure W where\n", 1)[1]
    block = block.split("\n\n", 1)[0]
    return [int(v) for v in re.findall(r"^  v(\d+) : F$", block, re.M)]


def origins(text, module, name):
    block = text.split(f"namespace {module}\n", 1)[1]
    line = re.search(rf"^def {name} : List String := \[(.*)\]$", block, re.M)
    return re.findall(r'"([^"]*)"', line[1]) if line else None


def evaluate(stage, env, chip, only):
    """Compile one chip module and evaluate its modules on their rows with Lean."""
    info = json.loads((stage / f"columns/{chip}.json").read_text())
    modules = [m for m in info["modules"] if not m["opaque"]
               and (stage / f"rows/{chip}.{m['lean']}.rows").stat().st_size
               and (not only or m["lean"] in only)]
    if not modules:
        return info, []
    text = chip_module((stage / f"lean/ZirenDet/Chips/{chip}.lean").read_text())
    (stage / f"ZirenDet/Chips/{chip}.lean").write_text(text)
    lean(stage, env, f"ZirenDet/Chips/{chip}")
    commands = [f"import {'.'.join(MACHINE.parts)}.Trace.Eval", f"import ZirenDet.Chips.{chip}",
                "set_option maxRecDepth 4000000", "set_option maxHeartbeats 0"]
    for m in modules:
        require(fields(text, chip, m["lean"]) == m["vars"],
                f"The witness of {chip}.{m['lean']} is not the extractor's variable list")
        for port in ("input", "output"):
            listed = origins(text, m["lean"], f"{port}_origins")
            require(listed is None or listed == m[f"{port}_origins"],
                    f"Unexpected {port} origins in {chip}.{m['lean']}")
        total = m["constraints"] + m["calls"]
        counts = [min(CHUNK, total - k) for k in range(0, total, CHUNK)]
        stem = f"rows/{chip}.{m['lean']}"
        commands.append(f"trace_rows ZirenDet.Chips.{chip}.{m['lean']} "
                        f"[{', '.join(map(str, counts))}] \"{stem}.rows\" \"{stem}.lean\"")
    (stage / f"Run{chip}.lean").write_text("\n".join(commands) + "\n")
    lean(stage, env, f"Run{chip}", output=False)
    return info, modules


def controls(stage, env, table):
    """Alter one extracted module and require the comparison to report each alteration."""
    chip, name = "AddSub", "AddSub_is_add"
    info = json.loads((stage / f"columns/{chip}.json").read_text())
    m = next(m for m in info["modules"] if m["lean"] == name)
    source = chip_module((stage / f"lean/ZirenDet/Chips/{chip}.lean").read_text())
    total = m["constraints"] + m["calls"]
    counts = [min(CHUNK, total - k) for k in range(0, total, CHUNK)]
    for number, (label, old, new, finding, perturbed) in enumerate(CONTROLS):
        require(old in source, f"The control for {label} does not match the AddSub module")
        root = stage / f"control{number}"
        # A module name of its own: the altered file must not shadow the staged library.
        root.mkdir()
        (root / "Altered.lean").write_text(source.replace(old, new, 1))
        local = dict(env, LEAN_PATH=os.pathsep.join((str(root), env["LEAN_PATH"])))
        lean(root, local, "Altered")
        rows = stage / f"rows/{chip}.{name}"
        (root / "Run.lean").write_text(
            f"import {'.'.join(MACHINE.parts)}.Trace.Eval\nimport Altered\n"
            f"trace_rows ZirenDet.Chips.{chip}.{name} [{', '.join(map(str, counts))}] "
            f"\"{rows}.rows\" \"{root / 'out'}\"\n")
        lean(root, local, "Run", output=False)
        report = compare.Report("")
        compare.module(report, info, m, table, Path(f"{rows}.rows"), Path(f"{rows}.rust"),
                       root / "out")
        found = [tag for _, _, tag, what in report.failures if what.startswith(finding)]
        require(found, f"The comparison misses {label}")
        require(not perturbed or all(tag.startswith("mutated") for tag in found),
                f"Expected {label} to hold on the real rows")
        print(f"PASS the comparison reports {label} on {len(found)} "
              f"{'perturbed ' if perturbed else ''}rows", flush=True)


def check(stage, args):
    requested = sorted(set(args.chip or []))
    if args.selected_rows:
        require(requested, "--selected-rows requires at least one --chip")
    started = time.time()
    upstream = None
    if not (stage / "rows/summary").exists():
        unpack(stage)
        upstream = extract(stage, args.cap, args.mutations, args.seed,
                           requested if args.selected_rows else (), args.picus_profile)
        print(f"PASS traced the programs in {time.time() - started:.0f} s", flush=True)
    chips = sorted(p.stem for p in (stage / "columns").glob("*.json"))
    if requested:
        require(set(requested) <= set(chips), "Unknown Trace chip")
        chips = requested
    selection = stage / "rows/selected"
    if selection.exists():
        require(set(chips) <= set(selection.read_text().splitlines()),
                "Requested checks exceed retained row selection")

    def project():
        if upstream is None:
            # Retained rows have their own compiled Picus modules.
            env = dict(os.environ, LEAN_NUM_THREADS="1",
                       LEAN_PATH=os.pathsep.join((str(stage), os.environ["LEAN_PATH"])))
        else:
            env = prepare(stage, upstream)
        projections(stage, args, env, chips, started)

    check_rows(stage, chips, args, project)


def projections(stage, args, env, chips, started):
    table = compare.byte_table(stage / "rows/byte_table")
    report = compare.Report((stage / "rows/summary").read_text())

    def work(chip):
        begun = time.time()
        info, modules = evaluate(stage, env, chip, args.module)
        return chip, info, modules, time.time() - begun
    pool = ThreadPoolExecutor(max_workers=args.workers)
    try:
        # The largest files first, so that the workers stay busy to the end.
        order = sorted(chips, key=lambda c: -(stage / f"lean/ZirenDet/Chips/{c}.lean").stat().st_size)
        for chip, info, modules, seconds in pool.map(work, order):
            for m in modules:
                stem = f"rows/{chip}.{m['lean']}"
                compare.module(report, info, m, table, *(stage / f"{stem}.{kind}"
                                                         for kind in ("rows", "rust", "lean")))
            report.chip(info, modules)
            print(f"{report.line(chip)}, {seconds:.0f} s", flush=True)
    finally:
        pool.shutdown(wait=True, cancel_futures=True)
    if not args.chip and not report.failures:
        controls(stage, env, table)
    report.finish(time.time() - started, partial=bool(args.chip or args.module))


def check_rows(stage, chips, args, project):
    """Build full-row support alongside one projection worker, within the two-worker limit."""
    pinned = (args.cap, args.mutations, args.seed) == (192, 256, 20261231)
    sha = "ShaCompress" in chips
    machine = pinned and {"Jump", "MemoryBump"}.issubset(chips)
    if args.module or not (sha or machine):
        project()
        return

    import full
    # The independent module trees have different roots and LEAN_PATHs.
    # Join both tasks before any concrete proof can publish a full-row result.
    with TemporaryDirectory(prefix="full-", dir=stage / "rows") as directory:
        tmp = Path(directory)
        if args.workers == 1 and args.proof_workers == 2:
            with ThreadPoolExecutor(max_workers=1) as pool:
                building = pool.submit(full.build, tmp)
                project()
                support = building.result()
        else:
            project()
            support = full.build(tmp)
        if sha:
            full.check(stage, tmp, support, pinned, args.proof_workers)
        if machine:
            import machine_full
            machine_full.check(stage / "rows", tmp, support, args.proof_workers)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cap", type=int, default=192, help="distinct real rows kept per module")
    parser.add_argument("--mutations", type=int, default=256, help="perturbed rows per module")
    parser.add_argument("--seed", type=int, default=20261231)
    parser.add_argument("--workers", type=int, default=3)
    parser.add_argument("--picus-profile", choices=("dev", "fast", "trace"), default="dev",
                        help="Cargo configuration for fresh Picus captures")
    parser.add_argument("--proof-workers", type=int, choices=(1, 2), default=1,
                        help="parallel Lean audits and support builds (default: one)")
    parser.add_argument("--chip", action="append", help="evaluate only this chip (repeatable)")
    parser.add_argument("--selected-rows", action="store_true",
                        help="collect witness and mutation files only for requested chips")
    parser.add_argument("--module", action="append", help="evaluate only this module")
    parser.add_argument("--stage", type=Path, help="work in this directory and keep it")
    arguments = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    if arguments.stage:
        arguments.stage.mkdir(exist_ok=True, parents=True)
        check(arguments.stage.resolve(), arguments)
    else:
        with TemporaryDirectory(dir=WORK) as directory:
            check(Path(directory), arguments)
