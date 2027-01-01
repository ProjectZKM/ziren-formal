# ISA conformance test

Ziren keeps an executable model of its MIPS32r2 instruction set,
[Isa.lean](../ZirenDet/lean4/ZirenDet/Spec/Isa.lean), in the [vendored ZirenDet library](../ZirenDet/README.md).
The AddSub, ALU and integer theorems of this directory state what a chip computes in terms of
that model. This target replays Ziren's own instruction vectors through the model. It is a
test. It gives evidence for the model on the programs and instruction words listed below and
proves nothing about any other program or word.

## Reproduction

Run the target with the [VM prerequisites](../README.md#reproduction).

```sh
make check-vm-isa
```

It is part of `make check-vm`. The Lean part takes about two minutes and needs no Rust.
The last step builds the pinned extractor crate for its executor dependency.

## Inputs

All four inputs come from `crates/core/executor/tests/spec_vectors` of the
[pinned Ziren archive](../../../../sources.json). [check.py](check.py) extracts only that
directory and pins the SHA-256 of each file.

| File | Content |
|---|---|
| `vectors.json` | 770 small programs, ten for each of the 77 instructions of Ziren's ISA table. Each has its machine words, an initial memory image and the final registers, `HI`, `LO` and 16 memory words, or the expectation of a trap. Ziren's `gen.py` assembled them with `llvm-mc` and recorded the results of Unicorn, the MIPS core of QEMU. |
| `decoded.json` | The executor's decoding of the 2275 distinct instruction words of those programs into its internal form: opcode number, three operands and two immediate flags. |
| `gen_lean.py` | Writes one Lean `example` per program: `Isa.check` runs the model and compares the final state. |
| `gen_decode.py` | Writes one Lean `example` per word: `Isa.decodeInternal` equals the recorded fields. |

Both JSON files are committed in Ziren. The check does not regenerate `vectors.json`. It
recomputes `decoded.json` in its last step.

## What the check does

1. It requires that every instruction of the ISA table has vectors, that no instruction has
   more vectors than the generator keeps, that the dump covers exactly the words of the
   programs and that the executor rejected none of them. The generators skip such entries
   without a message.
2. It runs the two pinned generators with `SPEC_LEAN_PER_INSTRUCTION=10` and requires the
   recorded digests of the two generated files, 770 and 2275 examples.
3. It requires that each generated declaration is an `example` closed by `decide +kernel`
   and that the files contain nothing else. Each `example` is renamed to a theorem so that
   its axioms can be printed. Statements and proofs stay as generated.
4. It compiles the vendored `Isa.lean`, which imports nothing, and both files with Lean
   4.35.0. `decide +kernel` makes the kernel evaluate the model. No compiled code is
   trusted, and `native_decide` does not occur. `#print axioms` must report only axioms of
   the [project list](../../../../claims.toml) for all 3045 theorems. The program examples
   use `propext` and `Quot.sound`, the decoding examples `propext`.
5. Negative controls. It changes eight entries of the two JSON files, reruns the pinned
   generators and requires that exactly the eight corresponding examples changed. Lean must
   accept each original example and report each changed one as false. The changes are a
   result register, `HI` and `LO` exchanged, a stored memory word, a trap expected to
   complete, a completed `TEQ` expected to trap, a decoded opcode, a decoded operand and a
   decoded immediate flag.

[test_check.py](test_check.py) tests the shape checks of steps 1 and 3 on small inputs.

[native.py](native.py) copies a [driver](src/decode.rs) into the pinned extractor crate, which
depends on the executor. The driver calls `Instruction::decode_from` of the pinned executor on
the 2275 words, and the result must equal the committed `decoded.json` field for field. The
committed file is therefore not trusted as a record of the decoder.

The check does not run Ziren's own vector test `spec_vectors.rs`, which executes the 770
programs in the Rust executor and compares with the same recorded results. That test builds
guest programs with the Ziren toolchain and stays in Ziren's CI.

## Limits

- The test covers 770 programs and 2275 words. Each program has at most seven assembly
  lines: register set-up with `li`, one instruction under test and, for branches and jumps,
  landing pads. Agreement of the model with the executor or with
  MIPS32r2 on other operands, on instruction sequences or on other encodings is not
  established.
- The expected results come from Unicorn through `gen.py`. This repository does not run
  `gen.py`, `llvm-mc` or Unicorn. `vectors.json` is trusted as the record of that run, and
  Unicorn is trusted as the reference.
- `Isa.check` compares the registers, `HI`, `LO` and the listed memory words. It does not
  compare the program counter or other memory.
- The model has no system calls and no `MOD` or `MODU`, which are not in the ISA table.
  The executor's syscalls and precompiles are outside this test.
- The decoding examples cover the 2275 words of the vectors. The [decoder theorems](../Decode/README.md) relate the model's decoder to the extracted executor decoder on every word.
- The decoding examples compare with what the executor's decoder returned. They say nothing
  about what the executor then does with an instruction. That the executor reaches the
  recorded results on the 770 programs is tested in Ziren and not here.
- No theorem of this repository depends on the test. The theorems that mention the model
  hold for the model as written.
