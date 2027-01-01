"""Check all Jump and MemoryBump row outputs and prove the Jump.top projection gaps."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import air_reference
import compare
from full import audit_batches, build
from vm import audit

# The same symbolic fragments as the Rust and Python evaluators. Reject any
# unreviewed text before inserting it in a Lean source file.
PINS = {
    "Jump": "2ff5aea13d404423a993fb52d3f6ed9a94ff1cafe4d148d0e52a0aeaac2bd038",
    "MemoryBump": "6682b25dbea160a4a988639664e55999b62b6d66c1d0463a5f7f6571e0c6972a",
}
MODULES = {"Jump": ("top", "Jump_is_jump", "Jump_is_jumpi", "Jump_is_jumpdirect"),
           "MemoryBump": ("MemoryBump",)}
MAINS = "87c7bb7b078f20f77834478fd76bd7d8289a02b31bc1af8b39fd1bad5dd3b067"
BYTE = "send:Byte:local:5"
MEMORY = "send:Memory:local:7"
WRITE = "receive:Memory:local:7"
SHAPES = {
    "Jump": (["send:Program:local:14"] + [BYTE]*2 + [BYTE, MEMORY]*3 + [BYTE]*2 +
             ["send:State:local:4"] + [BYTE]*7 + [WRITE]*3 + ["receive:State:local:4"]),
    "MemoryBump": [BYTE]*8 + [MEMORY, WRITE],
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def model():
    code = ["import Projects.Ziren.ZkmCoreMachine.Trace.Full", "open Ziren.Trace.Full",
            "set_option linter.unusedVariables false", "set_option maxRecDepth 4096"]
    for chip, pin in PINS.items():
        source = air_reference.source_path(chip).read_bytes()
        require(sha256(source).hexdigest() == pin, f"review changed {chip} AIR")
        code.append(f"""namespace {chip}
open Spec.Ziren.Core
variable {{K : Type}} [Field K]
{source.decode()}
def row (xs : Array Nat) : Evaluation :=
  let m := fun i => ((xs[i]?.getD 0 : Nat) : F)
  ⟨constraints 0 m 0, sends 0 m, receives 0 m⟩

theorem words_iff (xs : Array Nat) :
    (row xs).words.getLast? = some 1 ↔ Valid (row xs) := by
  simp [Evaluation.words, ← accept_iff]
end {chip}""")
    return "\n".join(code) + "\n"


# Only raw columns reach the Lean evaluator. Each original label is retained.
RUN = """
def main (args : List String) : IO Unit := do
  let [src, dst] := args | throw <| IO.userError "expected input and output directories"
  let run := fun (stem : String) (width : Nat) (evaluate : Array Nat → Evaluation) => do
    let out ← IO.FS.Handle.mk (System.FilePath.mk dst / (stem ++ ".full")) .write
    for line in ← IO.FS.lines (System.FilePath.mk src / (stem ++ ".main")) do
      let [tag, data] := line.splitOn " | " | throw <| IO.userError "malformed row"
      let xs ← (data.splitOn " ").mapM fun word => do
        let some n := word.toNat? | throw <| IO.userError "invalid field element"
        if n ≥ 2130706433 then throw <| IO.userError "noncanonical field element"
        pure n
      if xs.length != width then throw <| IO.userError "wrong row width"
      let words := (evaluate xs.toArray).words
      out.putStrLn (tag ++ " | " ++ String.intercalate " " (words.map toString))
    out.flush
"""


def compare_words(stem, index, expected, result):
    actual = list(map(int, result.split()))
    for j, (observed, reference) in enumerate(zip(actual, expected, strict=True)):
        require(observed == reference, f"{stem} row {index} word {j}: Lean {observed}, native {reference}")


def controls(expected):
    # An altered verdict, equation, multiplicity or Byte result must be rejected.
    for word in (0, 44, 201, 215):
        altered = expected.copy()
        altered[word] ^= 1
        try:
            compare_words("Jump.top", 0, expected, " ".join(map(str, altered)))
        except ValueError as error:
            require(f"word {word}:" in str(error), "unexpected negative control failure")
        else:
            raise ValueError(f"accepted the altered output at word {word}")


def verify(stage, directory):
    """Compare each full vector with native constraints, messages and table membership."""
    rows = stage / "rows"
    files = sorted(rows / f"{name}.{module}.main" for name, modules in MODULES.items()
                   for module in modules)
    require(sha256(b"".join(path.name.encode() + b"\0" + path.read_bytes()
                            for path in files)).hexdigest() == MAINS, "review machine trace corpus")
    table = compare.byte_table(rows / "byte_table")
    require(len(table) == 592127, "incomplete receiver table")
    info = json.loads((stage / "columns/Jump.json").read_text())
    [top] = [m for m in info["modules"] if m["lean"] == "top"]
    columns = top["vars"]
    require(top["lookups_ignored"] and top["air"] == list(range(44))
            and len(columns) == 38 and columns == sorted(set(columns))
            and set(columns) <= set(range(50)), "Jump selector projection")
    counts = compare.Report((rows / "summary").read_text()).covered
    gaps, failures = [], Counter()
    for chip, modules in MODULES.items():
        width, constraints, _, _, _, output_width, _ = air_reference.SHAPES[chip]
        for module in modules:
            stem = f"{chip}.{module}"
            def lines(suffix):
                return (rows / f"{stem}.{suffix}").read_text().splitlines()
            raw, lean = lines("rust"), lines("lean")
            kinds = SHAPES[chip]
            require(raw.pop(0) == f"{constraints} 0 | " + " ".join(kinds), f"{stem} native layout")
            _, kept, changed = counts[stem]
            require(kept > 0 and len(raw) == kept + changed, f"{stem} row count")
            header = lean.pop(0)
            if module == "top":
                require(header == "38 " + "e"*44, "unexpected Jump.top header")
            output = (directory / f"{stem}.full").read_text().splitlines()
            records = zip(lines("main"), raw, lean, lines("rows"), output, strict=True)
            for index, (main, native, old, witness, full) in enumerate(records):
                tag, data = main.split(" | ")
                label, sparse, messages = native.split("|")
                name, result = full.split(" | ")
                require(tag == label.strip() == name, f"{stem} row order")
                require(messages.endswith(";") and len(compare.sparse(sparse)) == len(sparse.split()),
                        f"{stem} malformed native row {index}")
                expected = [0] * constraints
                for pos, value in compare.sparse(sparse).items():
                    require(0 <= pos < constraints and 0 < value < compare.P, f"{stem} constraint")
                    expected[pos] = value
                algebraic = not any(expected)
                bits, failed = [], []
                for i, (kind, fields) in enumerate(zip(kinds, messages.split(";")[:-1], strict=True)):
                    msg = list(map(int, fields.split()))
                    require(len(msg) == 1 + int(kind.split(":")[-1]), f"{stem} message width")
                    expected.extend(msg)
                    if kind == BYTE:
                        bits.append(int(not msg[0] or tuple(msg[1:]) in table))
                        if not bits[-1]:
                            failed.append(i)
                    if kind == MEMORY and any(x * msg[0] % compare.P >= 256 for x in msg[4:]):
                        failed.append(i)
                expected.extend(bits)
                expected.append(int(algebraic and not failed))
                require(len(expected) == output_width, f"{stem} output size")
                compare_words(stem, index, expected, result)
                verdict, residues, inputs, outputs = old.split("|")
                projected = module == "top"
                require(int(verdict) == (algebraic if projected else expected[-1]),
                        f"{stem} original Lean verdict at {index}")
                if projected:
                    xs = list(map(int, data.split()))
                    require(len(xs) == width and [xs[k] for k in columns] == list(map(int, witness.split()))
                            and compare.sparse(residues) == compare.sparse(sparse)
                            and not inputs.strip() and list(map(int, outputs.split())) == xs[46:49],
                            f"{stem} projected witness or output at {index}")
                    if algebraic and failed:
                        require(tag.startswith("mutated "), f"unexpected real projection gap {tag}")
                        if not gaps:
                            controls(expected)
                        gaps.append((index, failed[0], xs))
                        failures[kinds[failed[0]]] += 1
            print(f"PASS {stem} {len(raw)} rows, {len(raw)*output_width} full Lean words")
    require(failures == Counter({BYTE: 15, MEMORY: 10}), "review Jump.top regression set")
    return gaps


def certify(tmp, env, gaps):
    script = tmp / "MachineAudit.lean"
    proofs = [model(), "set_option maxHeartbeats 1000000"]
    names = {f"{chip}.words_iff" for chip in MODULES}
    for i, send, xs in gaps:
        name = f"rejectJump{i}"
        names.add(name)
        proofs.append(f"def j{i} := Jump.row #[{','.join(map(str, xs))}]")
        proofs.append(f"theorem {name} : j{i}.algebraic = true ∧ j{i}.accept = false := "
                      f"⟨by decide +kernel, rejects _ {send} (by decide +kernel)⟩")
    proofs.extend("#print axioms " + name for name in sorted(names))
    script.write_text("\n".join(proofs) + "\n")
    audit(tmp, env, script, names)


def check(rows, tmp, env, workers=1):
    script = tmp / "MachineRun.lean"
    calls = [f'  run "{chip}.{module}" {air_reference.SHAPES[chip][0]} {chip}.row'
             for chip, modules in MODULES.items() for module in modules]
    script.write_text(model() + RUN + "\n".join(calls) + "\n")
    subprocess.run(["lean", "--run", script, rows, tmp], check=True, cwd=tmp, env=env)
    gaps = verify(rows.parent, tmp)
    audit_batches(tmp, env, gaps, workers, certify)
    for chip, modules in MODULES.items():
        for module in modules:
            path = tmp / f"{chip}.{module}.full"
            path.replace(rows / path.name)
    print(f"PASS {len(MODULES) + len(gaps)} audited declarations, including {len(gaps)} concrete rejections")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", type=Path, required=True)
    rows = parser.parse_args().stage.resolve() / "rows"
    with TemporaryDirectory(dir=rows) as tmp:
        tmp = Path(tmp)
        check(rows, tmp, build(tmp))


if __name__ == "__main__":
    main()
