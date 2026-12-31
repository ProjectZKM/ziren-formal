"""Compare the tape models with the pinned Rust and reject altered gadgets."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "extractor"))
import bitcoin
import gates
from sources import ROOT, WORK, require

COMPONENT = HERE.relative_to(ROOT)
PROOF = COMPONENT / "Proofs/Gates.lean"
# Each source change must break the comparison for the named gadget.
MUTATIONS = [
    ("full adder carry", "let yc = b.xor_wire(y, c);", "let yc = b.xor_wire(y, x);", "add_match"),
    ("subtraction carry", "let mut carry = one;", "let mut carry = b.zero();", "sub_match"),
    ("prime comparison", "let comp = (1u128 << width) - c;",
     "let comp = (1u128 << width) - c + 1;", "canonical_match"),
    ("modular folding", "from.push(24 + k, w);", "from.push(23 + k, w);", "mul_match"),
    ("zero test", "b.or_wire(c[0], c[1])", "b.and_wire(c[0], c[1])", "zero_match"),
]


def errors(stage, env, text):
    """Lines with a diagnostic when the gadget proofs read the given gate lists."""
    model = stage / gates.MODULE
    model.write_text(text)
    subprocess.run(["lean", "-o", model.with_suffix(".olean"), model], cwd=stage, env=env, check=True)
    proc = subprocess.run(["lean", PROOF], cwd=stage, env=env, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    found = [int(n) for n in re.findall(rf"^{re.escape(str(PROOF))}:(\d+):\d+: error", proc.stdout, re.M)]
    require((proc.returncode != 0) == bool(found), "Unexpected Lean output\n" + proc.stdout)
    return found


def main():
    WORK.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        tmp = Path(tmp)
        require((ROOT / bitcoin.MODULE).read_text() == bitcoin.extract_tape(tmp), "Stale tape extraction")
        text = gates.extract_gates(tmp)
        require((ROOT / gates.MODULE).read_text() == text, "Stale gate extraction")
        print(f"PASS 48 tape rules and {len(gates.NAMES)} recorded gadgets match the Rust source", flush=True)

        stage = tmp / "stage"
        for path in (gates.MODULE, PROOF):
            (stage / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(ROOT / PROOF, stage / PROOF)
        built = Path(".lake/build/lib/lean", COMPONENT, "Circuit.olean")
        shutil.copy(ROOT / built, stage / COMPONENT)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(stage), os.environ["LEAN_PATH"])))
        require(not errors(stage, env, text), "The unmodified gates fail in the staged copy")

        lines = (ROOT / PROOF).read_text().splitlines()
        files = gates.slices()
        for i, (name, before, after, theorem) in enumerate(MUTATIONS):
            source = files["gates.rs"]
            require(source.count(before) == 1, f"Cannot identify the {name}")
            changed = dict(files, **{"gates.rs": source.replace(before, after)})
            work = tmp / f"mutation{i}"
            rows = gates.record(work, changed, native=False)
            native = subprocess.run([work / "probe"], stdout=subprocess.DEVNULL,
                                    stderr=subprocess.PIPE, text=True)
            require(native.returncode != 0 and "panicked" in native.stderr,
                    f"The native cases accept the altered {name}")
            line, = [n for n, s in enumerate(lines, 1) if s.startswith(f"theorem {theorem} ")]
            found = errors(stage, env, gates.render(gates.parse(rows, cases=0)))
            require(line in found, f"Expected {theorem} to reject the {name}, found lines {found}")
            print(f"PASS altered {name} rejected by {theorem} and the native cases", flush=True)


if __name__ == "__main__":
    main()
