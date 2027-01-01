# The executor decoder and the Program table

The executor of the [pinned Ziren revision](https://github.com/ProjectZKM/Ziren/tree/0d7c47dcfb833e0b526dcb24a2374244f17e2d16)
lowers each 32-bit MIPS word to an instruction with an opcode, three operands and two immediate
flags. [`Instruction::decode_from`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/core/executor/src/instruction.rs#L312-L515)
does this, and the Program chip writes the result into its preprocessed trace. This target
extracts the decoder with Hax and proves, for all 2^32 words, how its result relates to the
decoder of the [vendored MIPS model](../ZirenDet/lean4/ZirenDet/Spec/Isa.lean). It then proves
that a model of the trace generator writes the encodings of those results, which is the table
premise of theorems about one instruction row.

The modules are part of the Lake build, and the theorems below are exported in
[Claims/Decode.lean](../../../../Claims/Decode.lean).

## Reproduction

```sh
make check-vm-decode
make check-vm-decode-negative check-vm-decode-native check-vm-decode-hax
```

The first target is part of `make check-vm`. [check.py](check.py) compares the pinned Rust
lines of the slice and of the table model and the stored Hax modules with their
[registered digests](pinned.py), requires the registry to refuse ten changed source lines and
audits all 138 theorems of the three proof modules against the project axiom list. It needs
the Ziren archive and no Rust.

The other three are part of `make check-all`.

- [negative.py](negative.py) changes the Hax output, the ISA model, the model of
  `overflowing_shl`, a definition or a premise in sixteen ways, recompiles the proofs and
  requires the named theorem to fail.
- [native.py](native.py) is a test. It runs `Instruction::decode_from` of the pinned executor
  on 13,026 sampled words and compares the six fields with the Lean function `expected`. The
  sample has every pair of opcode and function field, every selector of REGIMM, the shift
  fields that select an arm, the extreme immediates and both classes of the next section.
- [upstream.py](upstream.py) reruns Hax on the slice and compares the five generated modules.
  It needs the `cargo hax` build of the [repository prerequisites](../../../../README.md#proof-obligations).

## Extraction

[pinned.py](pinned.py) writes one crate from five line ranges of the executor, each with its
digest: the `Opcode` enum with its discriminants, the `Instruction` structure, `new` and
`new_with_raw`, `decode_from` and `sign_extend`. The text of the ranges is unchanged. The crate
adds three things:

- a local `anyhow::Result` with the unit type for the error, which `decode_from` never returns,
- two local logging macros `log::trace!` and `log::debug!` that expand to nothing,
- the function `opcode_number`, whose body `opcode as u32` is the cast of
  [`Opcode::as_field`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/core/executor/src/opcode.rs#L159-L161).
  The derive attributes of the enum and the structure are outside the ranges.

Hax writes [Generated](Generated/Funs.lean) from this crate. `CoreModels` has no model of
`u32::overflowing_shl`, which the decoder calls six times. The
[assumption module](Generated/Assumptions/FunsExternal.lean) defines it as the shift by the
amount modulo 32, paired with the test that the amount is 32 or more. This one definition is
written by hand, and [upstream.py](upstream.py) appends it to the file that Hax leaves to the
user.

## The decoder on every word

`fld w lo len` is the field of `len` bits at bit `lo` of the word `w`. The opcode is
`fld w 26 6`, `rs` is `fld w 21 5`, `rt` is `fld w 16 5`, `rd` is `fld w 11 5`, the shift
field is `fld w 6 5` and the function field is `fld w 0 6`. `internal i` is the executor form
of a decoded instruction `i` as the model's record `Isa.Internal`: the number of the opcode,
the values of `op_a`, `op_b` and `op_c`, and the two flags. The field `raw` is dropped. The
Program table does not store it.

[`expected`](Executor.lean) states the result for each word in terms of the ISA model.

| Class of words | Executor | ISA model |
|---|---|---|
| `Syscall`: opcode 0, function 12 | `SYSCALL` with operands 2, 4 and 5 | rejects the word |
| `Modulo`: opcode 0, function 26 or 27, shift field 3 | `MOD` or `MODU` on `rd`, `rs`, `rt` | `DIV` or `DIVU` on `rs`, `rt` |
| `LinkBranch`: opcode 1, `rt` 17, `rs` not 0 | not implemented | `BAL` |
| every other word that the model decodes | `Isa.toInternal` of the decoded instruction | |
| every other word | not implemented: opcode 255, operands 0, 0 and the word, both flags set | rejects the word |

| Theorem | Statement |
|---|---|
| `decode_from_eq` | For every word `w` the extracted `decode_from` returns `Ok i` with `internal i = expected w`. It does not panic and does not return an error. |
| `opcode_number_eq` | The extracted cast of `as_field` returns the number that `internal` uses, for each of the 57 opcodes. |
| `decoder_agrees` | If the model decodes `w` to `i` and `w` is in neither `Modulo` nor `LinkBranch`, the executor decodes `w` to `Isa.toInternal i`. |
| `expected_eq_iff` | `expected w` equals `Isa.toInternal` of the model's decoding exactly if the model decodes `w` and `w` is in neither class. The two classes are therefore the only words that both decoders accept with different results. |
| `expected_rejected`, `syscall_rejected` | A word that the model rejects is a system call or is stored as not implemented. |
| `decodes_iff` | The fields that the executor returns for a word are unique. |

The proof splits on the opcode and, for opcodes 0, 28 and 31, on the function field. The
registers, the shift field and the immediates stay symbolic in each of the 253 cases.
[Fields.lean](Fields.lean) gives every value that `decode_from` computes before its `match`
as a natural number, including `sign_extend::<16>` and the shifted branch, jump and upper
immediates. It uses no `bv_decide` and no `native_decide`.

The decoders agree on many encodings that MIPS32r2 reserves. Both ignore fields that an
instruction does not use, for example the shift field of `ADD` and the `rt` field of `JR`.
The theorems relate the executor to the model. They do not relate either to the MIPS
specification, for which the [ISA conformance test](../Isa/README.md) gives evidence on its
vectors.

## The Program table

[Table.lean](Table.lean) is a reviewed transcription by hand. Its Rust sources are pinned by
line range and digest in [pinned.py](pinned.py).

| Lean | Rust |
|---|---|
| `encode pc j`: the address, the opcode, `op_a`, four byte limbs of `op_b` and of `op_c`, the flag `op_a = 0` and the two immediate flags | [`InstructionCols::populate`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/core/machine/src/instruction.rs#L36-L45), [`Word::from`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/pcs/src/word.rs#L75-L79) and the column order of `ProgramPreprocessedCols` |
| `preprocessed base is height`: row `k` encodes instruction `k` at `base + 4 * k`, and the rows after the last instruction are zero | [`generate_preprocessed_trace`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/core/machine/src/program/mod.rs#L63-L88) |
| `Decoded words is`: `is` holds the result of `decode_from` on each word, in order | the instruction list of [`Program::from`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/core/executor/src/program.rs#L246-L255) |

The cells are in any type `K` with numerals. The chip uses the KoalaBear field, and
`F::from_u32`, `F::from_u8` and `F::from_bool` are read as the casts of natural numbers and
of 0 and 1.

| Theorem | Statement |
|---|---|
| `decoded_exists` | Every list of words has a decoded instruction list: `Program::from` does not fail in the decoder. |
| `preprocessed_rows` | For decoded words, row `k` of the trace is `encode (base + 4 * k) (expected w)` for word `k`, and a zero row past the last word. |
| `preprocessed_mem` | Each row is a zero row or the encoding of `expected w` at the address of a word `w` of the program. No premise on the words. |
| `preprocessed_table` | If no word of the program is in `Modulo` or `LinkBranch`, the trace satisfies `Table`. |

`Table p T` is the premise of the same name of the [step theorems](../Step/README.md) for ALU
rows. Each tuple of `T` is a padding row or `encode` of some instruction at the address of a
word of `p`, and the instruction is `Isa.toInternal` of the decoded word whenever `Isa.decode`
accepts the word. The Step component is compiled by its own check with the extracted chips and
is not part of the Lake build, so [Table.lean](Table.lean) cannot import it. It holds the
definitions `limbs`, `flag`, `encode`, `padding` and `Table` of that component with the
KoalaBear field replaced by a type `K`. [Step/Program.lean](../Step/Program.lean) is compiled
by `make check-vm-step` together with the modules of this component. It shows by reflexivity
that the definitions at the KoalaBear field are those of the Step component, and states
`generated_table` and `generated_context`: the generated trace of a program without words of
the two classes satisfies the table premise of the step theorems. A step theorem that fetches
one word could use `generated_mem` with `expected_decoded` and would need the two classes
excluded for that word only. The step theorems are not stated that way.

## Premises and limits

- **Words.** `preprocessed_table` requires that no word of the program is in `Modulo` or
  `LinkBranch`. For such a word the table holds the executor's instruction, which is not
  `Isa.toInternal` of the model's.
- **Verifying key.** That the preprocessed commitment of a proof is the commitment of this
  trace for the program in question is the binding of the verifying key to the program. It
  stays an assumption, as does the soundness of the lookup that reads the table.
- **Program image.** The theorems start from the list of words and the base address.
  `Program::from` reads them from an ELF file. The ELF loader, the patches and the agreement of
  `pc_base` and the words with `Isa.Program` are not modelled.
- **Address arithmetic.** `preprocessed` adds natural numbers. The Rust code computes
  `pc_base + idx * 4` in `u32`. They agree when `base + 4 * length` is at most 2^32, which
  the loader's bound on the code region implies and the step theorems assume in a stronger form.
- **Height.** `height` is any number of rows. The power of two that the chip chooses and the
  parallel chunks of the generator are not modelled. The result does not depend on them.
- **Table model.** [Table.lean](Table.lean) is read from the Rust source by hand. The digests
  detect a change of the four ranges. They do not check the transcription. The layout of the
  columns follows the field order of two `repr(C)` structures.
- **Extraction.** Rust, Hax, Charon, Aeneas and `CoreModels` are trusted to represent the
  slice, as in the other [Hax extractions](../../../../TRUST.md#hax-extraction). Moving the
  ranges into one crate, the three additions above and the model of `overflowing_shl` are
  trusted to preserve the meaning of `decode_from`. The native test gives evidence for this on
  its sample.
- **After decoding.** Nothing here concerns what the executor or a chip does with a decoded
  instruction.
