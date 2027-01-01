"""Require the decoder proofs to reject each change of the extraction, the ISA model or a claim."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pinned import HERE, ROOT, WORK, require

sys.path.insert(0, str(HERE.parent))
from vm import zirendet  # noqa: E402

COMPONENT = HERE.relative_to(ROOT)
ISA = Path("ZirenDet/Spec/Isa")
# The modules in build order. A change of one of them recompiles the ones after it.
CHAIN = ["Generated/Types", "Generated/Assumptions/FunsExternal", "Generated/FunsExternal",
         "Generated/Funs", "Generated", "Fields", "Executor", "Table"]
WORKERS = 4
# The changed file, the original text, the replacement, and the module and theorem that must fail.
MUTATIONS = [
    ("Generated/Funs", "Instruction.new Opcode.MNE rd rs rt false false",
     "Instruction.new Opcode.MEQ rd rs rt false false", "Executor", "decode_from_eq"),
    ("Generated/Funs", "  let i6 ← insn >>> 21#i32", "  let i6 ← insn >>> 20#i32",
     "Executor", "decode_from_eq"),
    ("Generated/Funs", "Instruction.new Opcode.MULT 32#u8 rt rs false false",
     "Instruction.new Opcode.MULT 32#u8 rs rt false false", "Executor", "decode_from_eq"),
    ("Generated/Funs", "        if rt = 17#u32\n", "        if rt = 16#u32\n",
     "Executor", "decode_from_eq"),
    ("Generated/Funs", "  let i ← N - 1#usize", "  let i ← N - 0#usize",
     "Fields", "sign_extend_low"),
    ("Generated/Types", ",54,55,255]]", ",54,56,255]]", "Executor", "number_SEXT"),
    ("Generated/Assumptions/FunsExternal", "wrapping_shl x s, decide",
     "wrapping_shl x 0#u32, decide", "Fields", "shl_val"),
    (ISA, "  | .mul rd rs rt => ⟨Opc.MUL, regIdx rd, regIdx rt, regIdx rs, false, false⟩",
     "  | .mul rd rs rt => ⟨Opc.MUL, regIdx rd, regIdx rs, regIdx rt, false, false⟩",
     "Executor", "decode_from_eq"),
    (ISA, "    | 0x0a => some (.movz rd rs rt) |", "    | 0x0a => some (.movn rd rs rt) |",
     "Executor", "decode_from_eq"),
    (ISA, "def SRA := 11", "def SRA := 12", "Executor", "decode_from_eq"),
    (ISA, "def sext16 (i : BitVec 16) : W := i.signExtend 32",
     "def sext16 (i : BitVec 16) : W := i.zeroExtend 32", "Fields", "sextN_eq"),
    ("Executor", "  else if LinkBranch w then unimplemented w\n", "", "Executor", "decode_from_eq"),
    ("Executor", "(fld w 0 6 = 26 ∨ fld w 0 6 = 27) ∧ fld w 6 5 = 3",
     "(fld w 0 6 = 26 ∨ fld w 0 6 = 27) ∧ fld w 6 5 = 2", "Executor", "decode_from_eq"),
    ("Executor", "def unimplemented (w : Isa.W) : Isa.Internal := ⟨255, 0, 0, w.toNat, true, true⟩",
     "def unimplemented (w : Isa.W) : Isa.Internal := ⟨255, 0, 0, 0, true, true⟩",
     "Executor", "decode_from_eq"),
    ("Table", "    | some i => encode (base + 4 * k) (internal i)",
     "    | some i => encode (base + k) (internal i)", "Table", "preprocessed_rows"),
    ("Table", "(regular : ∀ w ∈ p.words, ¬ Modulo w ∧ ¬ LinkBranch w) (height : ℕ) :",
     "(regular : ∀ w ∈ p.words, ¬ Modulo w) (height : ℕ) :", "Table", "preprocessed_table"),
]


def span(body, theorem):
    """The lines of a theorem: from its name to the next declaration."""
    found = re.search(rf"^(?:@\[simp\] )?theorem {re.escape(theorem)}\b", body, re.M)
    require(found, f"Missing theorem {theorem}")
    rest = re.search(r"^(?:/--|@\[|theorem |def |end |local |instance |set_option )",
                     body[found.end():], re.M)
    end = found.end() + rest.start() if rest else len(body)
    return body[:found.start()].count("\n") + 1, body[:end].count("\n") + 1


def reject(number, changed, before, after, failing, theorem):
    with TemporaryDirectory(dir=WORK) as directory:
        stage = Path(directory)
        library = ROOT / ".lake/build/lib/lean"
        shutil.copytree(library / COMPONENT, stage / COMPONENT)
        for module in CHAIN:
            shutil.copyfile(HERE / f"{module}.lean", stage / COMPONENT / f"{module}.lean")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(stage), os.environ["LEAN_PATH"]]))
        if changed == ISA:
            source, path, start = zirendet() / f"{ISA}.lean", stage / f"{ISA}.lean", "Fields"
            path.parent.mkdir(parents=True)
        else:
            source = path = stage / COMPONENT / f"{changed}.lean"
            start = changed
        text = source.read_text()
        require(text.count(before) == 1, f"Ambiguous mutation {before!r}")
        path.write_text(text.replace(before, after))
        if changed == ISA:
            subprocess.run(["lean", "-o", f"{ISA}.olean", f"{ISA}.lean"], cwd=stage, env=env,
                           check=True)
        for module in CHAIN[CHAIN.index(start):]:
            target = COMPONENT / f"{module}.lean"
            result = subprocess.run(["lean", "-o", target.with_suffix(".olean"), target],
                                    cwd=stage, env=env, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            if module != failing:
                require(result.returncode == 0,
                        f"Mutation {number} fails in {module} before {failing}\n"
                        f"{result.stdout[-2000:]}")
                continue
            lo, hi = span((stage / target).read_text(), theorem)
            lines = [int(n) for n in
                     re.findall(re.escape(target.name) + r":(\d+):\d+: error", result.stdout)]
            require(result.returncode != 0 and any(lo <= n < hi for n in lines),
                    f"Mutation {number} is not rejected by {theorem}\n{result.stdout[-2000:]}")
            label = after.strip() or "without " + before.strip()
            return f"PASS {changed}: {label[:60]!r} rejected by {theorem}"
    raise SystemExit(f"Mutation {number} names no failing module")


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    with ThreadPoolExecutor(max_workers=WORKERS) as pool:
        for line in pool.map(lambda item: reject(item[0], *item[1]), enumerate(MUTATIONS)):
            print(line, flush=True)
    print(f"PASS {len(MUTATIONS)} changes of the extraction, the ISA model and the claims rejected")
