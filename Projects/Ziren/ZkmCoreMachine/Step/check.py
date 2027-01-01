"""Regenerate the instruction interactions and audit one machine step against the ISA model."""
import argparse
from hashlib import sha256
import importlib.util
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
from interactions import render
from sources import ROOT, WORK, require
from vm import audit


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


# The row theorems of these components are the ones composed here.
integer = load("integer_check", HERE.parent / "Integer/check.py")
addsub = load("addsub_check", HERE.parent / "AddSub/check.py")
jump = load("jump_check", HERE.parent / "CPU/check.py")
alu = integer.alu

MACHINE = HERE.parent.relative_to(ROOT)
PROOFS = HERE.relative_to(ROOT)
CHIPS_DIR = Path("ZirenDet/Chips")
ADDSUB_THEOREMS = 3
# Chips whose rows have a step theorem, with the Lean module that holds their relations.
CHIPS = {"AddSub": "ZirenDet.Chips.AddSub", "Bitwise": "ZirenDet.Chips.AluAIR",
         "Lt": "ZirenDet.Chips.AluAIR", "ShiftLeft": "ZirenDet.Chips.AluAIR",
         "ShiftRight": "ZirenDet.Chips.ShiftRight", "AddSubImm": "ZirenDet.Chips.AddSubImm",
         "BitwiseImm": "ZirenDet.Chips.BitwiseImm", "LtImm": "ZirenDet.Chips.LtImm",
         "ShiftLeftImm": "ZirenDet.Chips.ShiftLeftImm",
         "ShiftRightImm": "ZirenDet.Chips.ShiftRightImm", "Branch": "ZirenDet.Chips.Branch", "Jump": "ZirenDet.Chips.Jump",
         "LoadWord": "ZirenDet.Chips.LoadWord", "LoadNarrow": "ZirenDet.Chips.LoadNarrow",
         "StoreWord": "ZirenDet.Chips.StoreWord", "StoreNarrow": "ZirenDet.Chips.StoreNarrow",
         "MemoryUnaligned": "ZirenDet.Chips.MemoryUnaligned", "Mul": "ZirenDet.Chips.Mul",
         "DivRem": "ZirenDet.Chips.DivRem", "MovCond": "ZirenDet.Chips.MovCond",
         "CloClz": "ZirenDet.Chips.CloClz", "CloClzClo": "ZirenDet.Chips.CloClzClo",
         "MiscInstrs": "ZirenDet.Chips.MiscInstrs"}
# The driver prints the CLO half of CloClz under the name of the relation that the Integer
# driver writes for it.
DRIVEN = [name for name in CHIPS if name != "CloClzClo"]
# Rust functions that the hand-written table model transcribes. A change needs a new review.
MODEL = {
    ("crates/core/machine/src/instruction.rs",
     r"    pub fn populate\(&mut self, instruction: &Instruction\) \{\n        self\.opcode.*?^    }\n"):
        "bacb2cdd78bac0255d1b12997ab4fef2e9d2239b92d1f92fa70a1183d2fbf942",
    ("crates/core/machine/src/program/mod.rs", r"    fn generate_preprocessed_trace\(.*?^    }\n"):
        "16931a90aa9f97066c1279950ad1f509d4a65cb362933b184e929f3889778d1b",
    ("crates/core/machine/src/program/mod.rs", r"    fn eval\(&self, builder: &mut AB\) \{.*?^    }\n"):
        "63f19cf339658380589a7697203f39fc4bdeac9d242159ca70f2f6315886a295",
}
MODULES = ["Model", "Fetch", "Extraction", "Register", "Immediate", "Rows", "Branch", "Jump",
           "Memory", "MemoryRows", "Alu", "AluRows", "Coverage", "Program"]
# The decoder and the generated Program trace, which `Program` relates to the table premise.
# They are listed in build order, after the modules that the other proofs import.
DECODE = MACHINE / "Decode"
DECODED = [DECODE / name for name in (
    "Generated/Types", "Generated/Assumptions/FunsExternal", "Generated/FunsExternal",
    "Generated/Funs", "Generated", "Fields", "Executor", "Table")]
GENERATED = "Extraction"
ROWS = ["add", "sub", "and", "or", "xor", "nor", "slt", "sltu", "sll", "srl", "sra", "ror",
        *(f"{op}_imm" for op in ("add", "and", "or", "xor", "slt", "sltu", "sll", "srl", "sra",
                                 "ror")),
        "beq", "bne", "bltz", "bgez", "blez", "bgtz", "jump", "jumpi", "jumpdirect",
        "lw", "ll", "lb", "lbu", "lh", "lhu", "lwl", "lwr", "sw", "sc", "sb", "sh", "swl", "swr",
        "mul", "mult", "multu", "div", "divu", "movn", "movz", "wsbh", "clz", "clo", "sext", "ext",
        "ins", "madd", "maddu", "msub", "msubu", "teq"]


def model(repo):
    changed = []
    for (path, pattern), digest in MODEL.items():
        found = re.findall(pattern, (repo / path).read_text(), re.M | re.S)
        require(len(found) == 1, f"Ambiguous model source {pattern} in {path}")
        actual = sha256(found[0].encode()).hexdigest()
        if actual != digest:
            changed.append(f"{path} {pattern[:40]!r} SHA256 {actual}")
    require(not changed, f"Review the table model sources {changed}")


def generate(stage, repo):
    """Extract AddSub and run the driver on every covered chip."""
    env = dict(os.environ, CARGO_TARGET_DIR=str(WORK / "vm-target"),
               CARGO_PROFILE_DEV_DEBUG="0", PICUS_SNIPPET_DIR=str(stage / "empty"))
    driver = repo / "crates/fv/picus/examples/step.rs"
    driver.parent.mkdir(exist_ok=True)
    shutil.copyfile(HERE / "src/driver.rs", driver)
    run = ["cargo", "run", "--locked", "--quiet", "-p", "zkm-picus"]
    subprocess.run([*run, "--", "--chip", "AddSub", "--format", "lean", "--lean-out-dir", stage],
                   cwd=repo, env=env, check=True, stdout=subprocess.DEVNULL)
    text = (stage / addsub.CHIP).read_text()
    actual = sha256(text.encode()).hexdigest()
    require(actual == addsub.CHIP_SHA256, f"Review the new AddSub output, SHA256 {actual}")
    subprocess.run([*run, "--", "--chip", "Jump", "--format", "lean", "--lean-out-dir", stage],
                   cwd=repo, env=env, check=True, stdout=subprocess.DEVNULL)
    jumps = jump.relation((stage / jump.CHIP).read_text())
    output = subprocess.check_output([*run, "--example", "step", "--", *DRIVEN],
                                     cwd=repo, env=env, text=True)
    return text, jumps, output


def relation(text):
    """The generated AddSub declarations without the generated proofs."""
    start = text.index("namespace ZirenDet.Chips.")
    end = text.rindex('#print "PICUS_FILE_DONE"')
    body, count = re.subn(r"^/-- [^\n]* -/\ntheorem .*?\n\n(?=end )", "",
                          text[start:end], flags=re.MULTILINE | re.DOTALL)
    require(count == ADDSUB_THEOREMS, "Unexpected theorems in AddSub")
    require(not re.search(r"\b(theorem|opaque|axiom|sorry|picus_\w+)\b", body),
            "Unexpected declaration in AddSub")
    return "\n".join(["import ZirenDet.Basic", "set_option maxRecDepth 8192",
                      "set_option linter.dupNamespace false", body])


def rows(sources):
    """Every selected row relation of the covered chips."""
    return {name: (chip, sources[chip]) for chip in CHIPS
            for name in re.findall(r"^namespace (\w+)$", sources[chip], re.M)
            if name != "top" and not name.startswith("byte_")}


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
    missing = [op for op in ROWS if f"{op}_step" not in names]
    require(not missing, f"Missing step theorem of {missing}")
    return {f"ZirenDet.Step.{name}" for name in names}


def build(stage, write):
    """Regenerate the interactions, stage every module and compile the proofs."""
    repo = alu.unpack(stage)
    model(repo)
    registers, sources, _ = integer.generate(stage, repo)
    for name, text in [*registers.items(), *sources.items()]:
        digest, _ = {**alu.CHIPS, **integer.CHIPS}[name]
        actual = sha256(text.encode()).hexdigest()
        require(actual == digest, f"Review the new {name} output, SHA256 {actual}")
    add, jumps, output = generate(stage, repo)
    text = render(output, rows({"AddSub": add, "Jump": jumps, **registers, **sources}),
                  list(dict.fromkeys(CHIPS.values())))
    path = HERE / f"{GENERATED}.lean"
    if write:
        path.write_text(text)
    require(text == path.read_text(), f"Unexpected {GENERATED}. Review it with --write.")
    expected = claims()
    print("PASS AIR digests, table model sources and instruction interactions", flush=True)
    env = integer.prepare(stage, repo, registers, sources)
    (stage / addsub.CHIP).write_text(relation(add))
    (stage / jump.CHIP).write_text(jumps)
    staged = [MACHINE / "Lookup/Interactions", *(MACHINE / "AddSub" / n for n in
                                                ("AddSub", "Existence", "Zero")),
              *DECODED, *(PROOFS / name for name in [*MODULES, "Audit"])]
    for module in staged:
        target = stage / f"{module}.lean"
        target.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(ROOT / f"{module}.lean", target)
    last = PROOFS / MODULES[-1]
    order = [m for m in closure(stage, [PROOFS / name for name in MODULES])
             if m not in DECODED and m != last]
    alu.compile(stage, env, [*order, *DECODED, last])
    return env, expected


def check(stage, write):
    env, expected = build(stage, write)
    audit(stage, env, PROOFS / "Audit.lean", expected)
    print(f"PASS {len(ROWS)} instruction rows step with the ISA model, {len(expected)} theorems")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh the generated module")
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        check(Path(directory), args.write)
