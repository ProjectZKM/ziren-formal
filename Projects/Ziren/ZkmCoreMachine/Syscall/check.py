"""Regenerate the SyscallInstrs interactions and audit the syscall row and shard theorems."""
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

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "tools"))
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))
from interactions import CHIP, render
from sources import ROOT, WORK, require
from vm import audit, imports, zirendet


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


alu = load("alu_check", HERE.parent / "Alu/check.py")
MACHINE = HERE.parent.relative_to(ROOT)
PROOFS = HERE.relative_to(ROOT)
RAW = Path(f"ZirenDet/Chips/{CHIP}.lean")
# Generated determinism proofs, removed before the relation is staged.
THEOREMS = 1
# Rust sources that the hand-written models transcribe. A change needs a new review.
MODEL = {
    # The Program table, as in the Step component.
    ("crates/core/machine/src/instruction.rs",
     r"    pub fn populate\(&mut self, instruction: &Instruction\) \{\n        self\.opcode.*?^    }\n"):
        "bacb2cdd78bac0255d1b12997ab4fef2e9d2239b92d1f92fa70a1183d2fbf942",
    ("crates/core/machine/src/program/mod.rs", r"    fn generate_preprocessed_trace\(.*?^    }\n"):
        "16931a90aa9f97066c1279950ad1f509d4a65cb362933b184e929f3889778d1b",
    ("crates/core/machine/src/program/mod.rs", r"    fn eval\(&self, builder: &mut AB\) \{.*?^    }\n"):
        "63f19cf339658380589a7697203f39fc4bdeac9d242159ca70f2f6315886a295",
    # The decoded form and the opcode of SYSCALL.
    ("crates/core/executor/src/instruction.rs",
     r"^            \(0b000000, 0b001100\) => [^\n]*\n"):
        "965d277fc4523c8916901ebf714dc8736c9af17a1d32e94f2dd4f1bc64b76b09",
    ("crates/core/executor/src/opcode.rs", r"^    SYSCALL = [^\n]*\n"):
        "6c1275bcfcdc02b40fc00aaca39a1e3fc43b3b27d248afea023f972e90d8f3c3",
    # The syscall branch of the executor and the calls with a step theorem.
    ("crates/core/executor/src/executor.rs",
     r"^        \} else if instruction\.opcode == Opcode::SYSCALL \{\n.*?"
     r"(?=^        \} else if instruction\.opcode == Opcode::UNIMPL \{\n)"):
        "c5f8f26b143b88659483ae70420f88e3ebb4c545ccdc2bf4c8c24bbdccf32a95",
    ("crates/core/executor/src/syscalls/context.rs", r"^    pub fn new\(.*?^    }\n"):
        "deb5ee76108d198cae18b22a6cd2b9217803ed5d4c0229efafd08bcf7fa8e974",
    ("crates/core/executor/src/syscalls/code.rs", r"^pub enum SyscallCode \{.*?^}\n"):
        "8df6ded20174ad2108d85db6fa7f597e09f29f9c6b413315f2d61316674090ae",
    ("crates/core/executor/src/syscalls/code.rs", r"^    pub fn from_u32\(.*?^    }\n"):
        "5a5a1dc94de7489390d0be1aa829adf55c5c34d3d209274cb60d20a393c6d7a7",
    ("crates/core/executor/src/syscalls/halt.rs", r"\A.*\Z"):
        "cfab9baf362b8ef461ca846fb88dfffbbc62b2dbbb00fe809f5d5913358b9ab2",
    ("crates/core/executor/src/syscalls/commit.rs", r"\A.*\Z"):
        "18aefba1c2db4441e1cf0139a6efa3f362721e20c8acca60f828b0860a5568ce",
    ("crates/core/executor/src/syscalls/deferred.rs", r"\A.*\Z"):
        "90f1b553bbf4f5ae26b398c78cc30c6521afe8706a1cd3d8314be69eba2219fe",
    ("crates/core/executor/src/syscalls/unconstrained.rs", r"\A.*\Z"):
        "a3e6d5ec9adc8be2ae7388fa4410b69d2be9f73320343e98c67aa5440983afee",
}
SUPPORT = ["ZirenDet/Spec/Field", "ZirenDet/Spec/Isa", "ZirenDet/Tactic/Lib", "ZirenDet/Basic"]
REUSED = [MACHINE / name for name in (
    "Lookup/Domain", "Lookup/Extraction", "Lookup/Proofs", "Lookup/Interactions", "AddSub/Carry",
    "Alu/Word", "Step/Model", "Step/Fetch", "Step/Register")]
MODULES = ["Extraction", "Model", "Row", "Calls", "Shard", "Commit", "Examples"]
GENERATED = "Extraction"
REQUIRED = ["syscall_row", "halt_row", "exit_group_row", "commit_row", "commit_deferred_row",
            "table_row", "dispatch_row", "local_row", "syscall_clock", "exit_code",
            "code_row", "halt_commits", "halt_digests", "shard_boundary", "shard_run", "shard_rows", "syscall_passes", "halt_example",
            "commit_example", "deferred_example", "table_example", "chain_example"]


def model(repo):
    changed = []
    for (path, pattern), digest in MODEL.items():
        found = re.findall(pattern, (repo / path).read_text(), re.M | re.S)
        require(len(found) == 1, f"Ambiguous model source {pattern} in {path}")
        actual = sha256(found[0].encode()).hexdigest()
        if actual != digest:
            changed.append(f"{path} {pattern[:40]!r} SHA256 {actual}")
    require(not changed, "Review the model sources\n" + "\n".join(changed))


def generate(stage, repo):
    """Extract the chip and run the driver."""
    snippets = stage / "empty"
    snippets.mkdir()
    env = dict(os.environ, CARGO_TARGET_DIR=str(WORK / "vm-target"),
               CARGO_PROFILE_DEV_DEBUG="0", PICUS_SNIPPET_DIR=str(snippets))
    driver = repo / "crates/fv/picus/examples/syscall.rs"
    driver.parent.mkdir(exist_ok=True)
    shutil.copyfile(HERE / "src/driver.rs", driver)
    run = ["cargo", "run", "--locked", "--quiet", "-p", "zkm-picus"]
    subprocess.run([*run, "--", "--chip", CHIP, "--format", "lean", "--lean-out-dir", stage],
                   cwd=repo, env=env, check=True, stdout=subprocess.DEVNULL)
    text = (stage / RAW).read_text()
    expected = json.loads((HERE.parent / "Forms/inventory.json").read_text())[CHIP]["sha256"]
    actual = sha256(text.encode()).hexdigest()
    require(actual == expected, f"Review the new {CHIP} output, SHA256 {actual}")
    output = subprocess.check_output([*run, "--example", "syscall"], cwd=repo, env=env, text=True)
    return text, output


def relation(text):
    """The generated declarations without the generated proofs."""
    start = text.index("namespace ZirenDet.Chips.")
    end = text.rindex('#print "PICUS_FILE_DONE"')
    body, count = re.subn(r"^/-- [^\n]* -/\ntheorem .*?\n\n(?=end )", "",
                          text[start:end], flags=re.MULTILINE | re.DOTALL)
    require(count == THEOREMS, f"Unexpected theorems in {CHIP}")
    require(not re.search(r"\b(theorem|opaque|axiom|sorry|picus_\w+)\b", body),
            f"Unexpected declaration in {CHIP}")
    return "\n".join(["import ZirenDet.Basic", "set_option maxRecDepth 8192",
                      "set_option linter.dupNamespace false", body])


def closure(stage, targets):
    """The staged modules that the targets import, dependencies first."""
    order = []

    def visit(module):
        path = stage / f"{module}.lean"
        if module in order or not path.is_file():
            return
        for line in path.read_text().splitlines():
            if line.startswith("import "):
                visit(Path(line.split()[1].replace(".", "/")))
        order.append(module)

    for target in targets:
        visit(Path(target))
    return order


def claims():
    """Every public theorem of the component is audited."""
    names = [n for module in MODULES if module != GENERATED for n in
             re.findall(r"^theorem ([\w.]+)", (HERE / f"{module}.lean").read_text(), re.M)]
    require(len(names) == len(set(names)), "Repeated theorem name")
    missing = [name for name in REQUIRED if name not in names]
    require(not missing, f"Missing theorem {missing}")
    return {f"ZirenDet.Syscall.{name}" for name in names}


def stage_sources(stage, raw):
    """Stage the relation, the vendored specification and the proofs."""
    upstream = zirendet()
    for mod in SUPPORT:
        dest = stage / f"{mod}.lean"
        dest.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(upstream / f"{mod}.lean", dest)
    imports(stage / "ZirenDet/Spec/Field.lean", ["Mathlib"], [
        "Mathlib.Algebra.Field.ZMod", "Mathlib.Tactic.NormNum.Prime", "Mathlib.Tactic.Positivity",
        "Mathlib.Tactic.CasesM", "Mathlib.Tactic.Ring", "Mathlib.Tactic.Linarith",
        "Mathlib.Tactic.LinearCombination",
    ])
    (stage / RAW).write_text(relation(raw))
    for module in [*REUSED, *(PROOFS / name for name in [*MODULES, "Audit"])]:
        target = stage / f"{module}.lean"
        target.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(ROOT / f"{module}.lean", target)
    return dict(os.environ, LEAN_PATH=os.pathsep.join((str(stage), os.environ["LEAN_PATH"])))


def build(stage, write):
    """Regenerate the interactions, stage every module and compile the proofs."""
    repo = alu.unpack(stage)
    model(repo)
    raw, output = generate(stage, repo)
    text = render(output, raw)
    path = HERE / f"{GENERATED}.lean"
    if write:
        path.write_text(text)
    require(text == path.read_text(), f"Unexpected {GENERATED}. Review it with --write.")
    expected = claims()
    print("PASS AIR digest, model sources, row interactions and public endpoints", flush=True)
    env = stage_sources(stage, raw)
    alu.compile(stage, env, closure(stage, [PROOFS / name for name in MODULES]))
    return env, expected


def check(stage, write):
    env, expected = build(stage, write)
    audit(stage, env, PROOFS / "Audit.lean", expected)
    print(f"PASS the syscall row, the shard boundary and five tests, {len(expected)} theorems")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh the generated module")
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        check(Path(directory), args.write)
