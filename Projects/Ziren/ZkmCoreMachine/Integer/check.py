"""Regenerate the integer, memory and jump row relations and audit their MIPS results."""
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
from sends import Module, render
from sources import ROOT, WORK, require
from vm import audit

# The register-form component shares the extractor, the byte tables and several lemmas.
_spec = importlib.util.spec_from_file_location("alu_check", HERE.parent / "Alu/check.py")
alu = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(alu)

MACHINE = HERE.parent.relative_to(ROOT)
PROOFS = HERE.relative_to(ROOT)
CHIPS_DIR = Path("ZirenDet/Chips")
# Each generated file, with its number of determinism and selector proofs. The driver writes
# CloClzClo, the CLO half of CloClz.
CHIPS = {
    "AddSubImm": ("907ef0bbdf22bc88748f0946ae3c710f19796c45f82307d2eee4ec4d60551f82", 3),
    "BitwiseImm": ("c68ffc893a9e9e3eb23ff0aacd951c6da30bc24b534ce601a2240d47bb3c8e44", 4),
    "LtImm": ("b5a3719ad4e2db493e11b5ee3349738353f66c0d8711fb5e4ae18c2ef6154c8e", 3),
    "ShiftLeftImm": ("79b657c7913ec873023b5d273197a580b01697ce89e2d82863f469ff935a1b06", 1),
    "ShiftRight": ("70f2256ba0f5d0be63e7f213ba345cc6826faae6372f6e40802109ddc62386a4", 4),
    "ShiftRightImm": ("deb39c49d98f8b7d63c3b2c1dc67af9d97b03834fbf3203f0beacba68fb43282", 4),
    "CloClz": ("efffdc4d1ee5c9335580b2b316527933cb73dd67199879e63cbb99f929138c8c", 2),
    "CloClzClo": ("8dbf09797f5337cb7c641e7458e25f0097eb7a944870d68b73d0b14a3c1ec2f0", 1),
    "MovCond": ("cee82e2b876a010a5979c295f873d34189384309caf65dfc86ded25c215baa91", 4),
    "Branch": ("10770a405bce30c9df9198809236ef2377f369b9867b23502de9e92457c01509", 7),
    "Mul": ("9fddf04cbc0e46c0acee99041fc2bc156a4ca3a4bc2f1f85fd986b2b1ae79f9f", 4),
    "DivRem": ("7fc558a1f6bef4bc76207d695d90350188a108ccf8192a692f33669580b9c4d1", 5),
    "MiscInstrs": ("9f54d592933069cbb60a6dce33db8fb3d7a62cf2bc8e19ad0a7ea19d551d5a72", 9),
    "LoadWord": ("68778934c393970ebe639f0b055e789e736c8f4848f850f9c711e7f5ba50981a", 3),
    "LoadNarrow": ("0fb151d38dd1db6144bc6e8d8a0db8bb625b046e45b9998d6af282045d1e169d", 5),
    "StoreWord": ("c1bd72b79160dc63685f93aba7c5f8d7226624d2572c81180a3f440dfa2a7685", 3),
    "StoreNarrow": ("5dd36e0876d2fc3e05ab556aad57393bae67be2b0456673e2d2a59885ce7bc89", 3),
    "Jump": ("579be1a9aeb10567331eb2d7a687cda16c08392abe808b1c57dceec42bd6fc3b", 4),
    "MemoryUnaligned": ("72691156cac047503b88f89d2b0dcd673c71b04a4e80133a082d43b5d9e241da", 5),
}
# Executor functions whose meaning the theorems state. A changed function needs a new review.
EXECUTOR = {
    "execute_alu": "ebc9fa93451dc7f63da68571153ed0e1d6e53c3ba68f9ced550067b7631a3d83",
    "alu_rw": "90ac11bdcf9172e040b26fa457a9066807757b3525a9772d34e894bbb8473150",
    "branch_rr": "d577caf3680400240889a9118de843b3a04198328bb0f6e603b46d4bdaf16c8c",
    "execute_branch": "d40b31e695e79bec23ebde8dcde0c1a192ffb9069d4def36ee64489b2713e1fd",
    "execute_condmov": "834535d9eb6306e7fa102283c578a6d58867fc14f065e62d6b220c14a158f007",
    "execute_wsbh": "0f366d71f5da2c76e0f745541f0d9b13c15663e5d6ad103dbcb7438c9db15741",
    "execute_sext": "aafee205555e46bc57edd31ce23689cd7c7b9187772c3213192364db108ba983",
    "execute_ext": "110a4bc2edac7f45adafbbf9885cd837aeeac76589dc4c2739622da4340b8aa9",
    "execute_ins": "54252d12705b44ace7883ce7ebe6ed36060fd4648cdbe3a6044970d914560d7e",
    "execute_teq": "3bd7210556e6cf600df4d6f5e34a2dd5ff12713869681385003ac1121d95c40b",
    "execute_maddu": "1649183485cb7fd49474ac8456a346881da2a43270c87d059a44d936e59a16da",
    "execute_msubu": "d6672dad579c92773bf2f47a05c9225793fe620629532ca832291224d3abc056",
    "execute_madd": "6261b4881500e3ccb3da614c3aaeaa42969dee7dfdaa4d6a83cba4387bb4220e",
    "execute_msub": "32ebeb414265d8052ec593706ea13032efcc3339977d59eb6eb5a576d0cdca7d",
    "execute_load": "fa70fc2865294b9811198f35b2353421760f9ed7d33bb1eefa26933430f5e768",
    "execute_store": "e83fbcec0a1385ebe775239d100c8b8fadd0499832139e122f3992907ea1e99b",
    "execute_jump": "41794ce92f52ed3066cdc98504eb32a6fd2ffb6d69954d78d6c9a6115d9c67da",
    "execute_jumpi": "e6e9ca0a3d13aaa5ef9c09abd054a351e6ca869d00147cee14920c59cb55f6c6",
    "execute_jump_direct": "e113b4b4cc155fd95c3a77cf42a83c99fe56cb6c962f81b8b252344d57b7e460",
}
INSTRUCTIONS = (
    [f"{op}_imm" for op in ("add", "sub", "and", "or", "xor", "slt", "sltu", "sll", "srl", "sra",
                            "ror")]
    + ["srl", "sra", "ror", "clz", "clo", "movn", "movz", "wsbh", "beq", "bne", "bltz", "bgez",
       "blez", "bgtz", "mul", "mult", "multu", "div", "divu", "mod", "modu", "sext", "teq",
       "maddu", "madd", "msubu", "msub", "ext", "ins"])
# Memory and jump rows have a result theorem only. No row is constructed for them.
RESULTS = ["lw", "ll", "lb", "lbu", "lh", "lhu", "sw", "sc", "sb", "sh", "lwl", "lwr", "swl", "swr",
           "jump", "jumpi", "jumpdirect"]
SHIFT = """/-- Membership of the lookup `(ShrCarry, a, r, b, c)` in the extracted Byte table. -/
def rel : List F → List F → Prop
  | [b, c], [a, r] => Ziren.Lookup.InTable ⟨5, a.val, r.val, b.val, c.val⟩
  | _, _ => False
"""
REUSED = [*alu.IMPORTED, MACHINE / "Lookup/Bytes",
          *(MACHINE / "Alu" / name for name in ("Word", "Tables", "Lt", "Bitwise", "ShiftLeft",
                                                "Existence"))]
MODULES = ["Lift", "Shift", "ShiftWitness", "Immediate", "ShiftLeftImm", "ShiftRight",
           "ShiftRightExistence", "CloClz", "MovCond", "Branch", "Mul", "DivRem", "Misc",
           "BitField", "BitFieldExistence", "Address", "Load", "Store", "Unaligned", "JumpLink",
           "Semantics",
           "MemorySemantics", "Extraction", "Table", "Lookups", "Source", "MemorySource"]
GENERATED = ("Extraction", "Lookups")


def executor(repo):
    text = (repo / "crates/core/executor/src/executor.rs").read_text()
    for name, digest in EXECUTOR.items():
        found = re.findall(rf"^    fn {name}\(.*?^    }}\n", text, re.M | re.S)
        require(len(found) == 1, f"Ambiguous executor function {name}")
        actual = sha256(found[0].encode()).hexdigest()
        require(actual == digest, f"Review the executor function {name}, SHA256 {actual}")


def generate(stage, repo):
    """Run the pinned extractor and the driver. Return the chip sources and the sends."""
    snippets = stage / "empty"
    snippets.mkdir()
    env = dict(os.environ, CARGO_TARGET_DIR=str(WORK / "vm-target"),
               CARGO_PROFILE_DEV_DEBUG="0", PICUS_SNIPPET_DIR=str(snippets))
    names = [name for name in CHIPS if name != "CloClzClo"]
    driver = repo / "crates/fv/picus/examples/integer.rs"
    driver.parent.mkdir(exist_ok=True)
    shutil.copyfile(HERE / "src/driver.rs", driver)
    run = ["cargo", "run", "--locked", "--quiet", "-p", "zkm-picus"]
    chips = [arg for name in [*alu.CHIPS, *names] for arg in ("--chip", name)]
    subprocess.run([*run, "--", *chips, "--format", "lean", "--lean-out-dir", stage],
                   cwd=repo, env=env, check=True, stdout=subprocess.DEVNULL)
    sends = subprocess.check_output([*run, "--example", "integer", "--", stage, *names],
                                    cwd=repo, env=env, text=True)
    read = lambda name: (stage / CHIPS_DIR / f"{name}.lean").read_text()
    return {name: read(name) for name in alu.CHIPS}, {name: read(name) for name in CHIPS}, sends


def narrow(text, limit=255, size=128):
    """Lean compiles constructors with at most 255 fields. Wider rows inherit their columns from
    several parents. Field names, notation and values stay the same."""
    field = r"(?:  /-- `[^`]*` -/\n)?  v\d+ : F\n"

    def split(match):
        fields = re.findall(field, match[2])
        require("".join(fields) == match[2], "Unexpected row structure")
        if len(fields) <= limit:
            return match[0]
        parts = [fields[i:i + size] for i in range(0, len(fields), size)]
        parents = "".join(f"structure Part{i} where\n{''.join(p)}\n" for i, p in enumerate(parts))
        head = ", ".join(f"Part{i}" for i in range(len(parts)))
        return parents + match[1].replace("structure W where", f"structure W extends {head}")

    return re.sub(rf"(/-- The witness row: [^\n]* -/\nstructure W where\n)((?:{field})+)",
                  split, text)


def relation(name, text):
    """Keep the generated declarations and give the opaque byte helpers their table meaning."""
    start = text.index("namespace ZirenDet.Chips.")
    end = text.rindex('#print "PICUS_FILE_DONE"')
    body, count = re.subn(r"^/-- [^\n]* -/\ntheorem .*?\n\n(?=end )", "",
                          text[start:end], flags=re.MULTILINE | re.DOTALL)
    require(count == CHIPS[name][1], f"Unexpected theorems in {name}")
    body = re.sub(r"(?<=^namespace byte_)(and|or|xor)\n\n" + re.escape(alu.OPAQUE),
                  lambda m: f"{m[1]}\n\n" + alu.TABLE.format(op=m[1]), body, flags=re.MULTILINE)
    opaque = alu.OPAQUE.replace("1 output(s)", "2 output(s)")
    body = body.replace(f"namespace byte_shr_carry\n\n{opaque}",
                        f"namespace byte_shr_carry\n\n{SHIFT}")
    require(not re.search(r"\b(theorem|opaque|axiom|sorry|picus_\w+)\b", body),
            f"Unexpected declaration in {name}")
    return "\n".join(["import ZirenDet.Basic", f"import {'.'.join(MACHINE.parts)}.Lookup.Proofs",
                      "set_option maxRecDepth 8192", "set_option linter.dupNamespace false",
                      narrow(body)])


def rows(sources):
    """The selected row relations of every chip."""
    return {name: Module(chip, name, text) for chip, text in sources.items()
            for name in re.findall(r"^namespace (\w+)$", text, re.M)
            if name != "top" and not name.startswith("byte_")}


def prepare(stage, repo, registers, sources):
    """Stage the relations, the shared modules and the local proofs."""
    env = alu.prepare(stage, alu.relations(registers))
    for name, text in sources.items():
        (stage / CHIPS_DIR / f"{name}.lean").write_text(relation(name, text))
    for path in [f"{mod}.lean" for mod in REUSED] + \
            [PROOFS / f"{name}.lean" for name in [*MODULES, "Audit"]]:
        (stage / path).parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(ROOT / path, stage / path)
    return env


BASE = [*alu.SUPPORT, *alu.IMPORTED, alu.AIR.with_suffix(""),
        *(path for path in REUSED if path not in alu.IMPORTED), *(CHIPS_DIR / c for c in CHIPS)]


def claims():
    """Every public theorem of the component is audited."""
    names = [n for module in MODULES for n in
             re.findall(r"^theorem ([\w.]+)", (HERE / f"{module}.lean").read_text(), re.M)]
    require(len(names) == len(set(names)), "Repeated theorem name")
    for op in INSTRUCTIONS:
        require({f"{op}_computes", f"{op}_computes_alu"} & set(names) and f"{op}_exists" in names,
                f"Missing theorem of {op}")
    for op in RESULTS:
        require(f"{op}_computes" in names, f"Missing theorem of {op}")
    return {f"ZirenDet.Bridge.Integer.{name}" for name in names}


def check(stage, write):
    repo = alu.unpack(stage)
    executor(repo)
    registers, sources, sends = generate(stage, repo)
    for name, text in [*registers.items(), *sources.items()]:
        digest, _ = {**alu.CHIPS, **CHIPS}[name]
        actual = sha256(text.encode()).hexdigest()
        require(actual == digest, f"Review the new {name} output, SHA256 {actual}")
    table = alu.project(HERE.parent / "Lookup", "lookup", repo)
    require(table == (HERE.parent / "Lookup/Extraction.lean").read_text(),
            "Unexpected lookup projection. Review it with Lookup/check.py --write.")
    for name, text in zip(GENERATED, render(sends, rows(sources))):
        path = HERE / f"{name}.lean"
        if write:
            path.write_text(text)
        require(text == path.read_text(), f"Unexpected {name}. Review it with --write.")
    expected = claims()
    print("PASS AIR digests, executor functions, byte tables, fetches and byte sends", flush=True)
    env = prepare(stage, repo, registers, sources)
    alu.compile(stage, env, [*BASE, *(PROOFS / name for name in MODULES)])
    audit(stage, env, PROOFS / "Audit.lean", expected)
    print(f"PASS {len(INSTRUCTIONS)} instruction forms with results and operand existence, "
          f"{len(RESULTS)} memory and jump forms with results, {len(expected)} theorems")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh the generated modules")
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        check(Path(directory), args.write)
