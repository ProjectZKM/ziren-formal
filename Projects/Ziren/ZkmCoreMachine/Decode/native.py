"""A test: the pinned executor's decoder against `expected` on sampled instruction words."""
import importlib.util
from pathlib import Path
import random
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pinned import HERE, ROOT, WORK, require

MODULE = ".".join(HERE.relative_to(ROOT).parts)
FIELDS = ("opcode", "op_a", "op_b", "op_c", "imm_b", "imm_c")
PER_FUNCTION = 3
EVALUATE = """import {module}.Executor
open ZirenDet ZirenDet.Decode

def line (w : Nat) : String :=
  let j := expected (BitVec.ofNat 32 w)
  s!"{{w}} {{j.opcode}} {{j.opA}} {{j.opB}} {{j.opC}} {{j.immB}} {{j.immC}}"

#eval do
  let text ← IO.FS.readFile "{words}"
  for word in text.splitOn "\\n" do
    if word ≠ "" then IO.println (line word.toNat!)
"""


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


isa = load("isa_native", HERE.parent / "Isa/native.py")


def sample():
    """Every major opcode with every function field, the REGIMM and shift fields that select
    an arm, the extreme immediates and both word classes on which the decoders differ."""
    rng = random.Random(0)
    words = {0, 0xFFFFFFFF}
    for op in range(64):
        for fn in range(64):
            for _ in range(PER_FUNCTION):
                words.add(op << 26 | rng.getrandbits(20) << 6 | fn)
        for imm in (0, 1, 0x7FFF, 0x8000, 0xFFFF):
            words.add(op << 26 | rng.getrandbits(10) << 16 | imm)
    for rt in range(32):
        for rs in (0, 1, 31, rng.getrandbits(5)):
            words.add(1 << 26 | rs << 21 | rt << 16 | rng.getrandbits(16))
    for fn in (0x02, 0x06, 0x1A, 0x1B):
        for field in range(32):
            words.add(rng.getrandbits(15) << 11 | field << 6 | fn)
            words.add(field << 21 | rng.getrandbits(15) << 6 | fn)
    for sa in range(32):
        words.add(0x1F << 26 | rng.getrandbits(15) << 11 | sa << 6 | 0x20)
    return sorted(words)


def model(stage, words):
    """Evaluate `expected` on the words with the Lean interpreter."""
    listing = stage / "decimal.txt"
    listing.write_text("".join(f"{word}\n" for word in words))
    path = stage / "DecodeNative.lean"
    path.write_text(EVALUATE.format(module=MODULE, words=listing))
    output = subprocess.run(["lean", path], cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            check=True).stdout
    rows = [line.split(" ") for line in output.splitlines()]
    require([int(row[0]) for row in rows] == words, "The Lean evaluation skipped a word")
    return {int(row[0]): (*map(int, row[1:5]), row[5] == "true", row[6] == "true")
            for row in rows}


def check(stage):
    words = sample()
    repo = isa.unpack(stage)
    native = isa.decode(stage, repo, [f"{word:08x}" for word in words])
    lean = model(stage, words)
    for word in words:
        entry = native[f"{word:08x}"]
        require(tuple(entry[name] for name in FIELDS) == lean[word],
                f"The executor decodes {word:08x} to {entry}, the theorem states {lean[word]}")
    print(f"PASS the pinned executor decodes {len(words)} sampled words to the fields that "
          "the decoder theorem states. This is a test of the extraction.")


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        check(Path(directory))
