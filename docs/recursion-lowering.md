# Recursion Lowering

The recursion programs are written as builder operations and proved as rows of the
[recursion machine](../TRUST.md#recursion-machine-rows). The pinned
[`AsmCompiler`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/compiler/src/circuit/compiler.rs#L483-L712) lies between the two. It assigns an address to every
register and constant, emits one or more instructions for each operation and fills in how often each address is read.
This page states what is proved about that step at Ziren revision `0d7c47dcfb833e0b526dcb24a2374244f17e2d16`.

## Statement

The [model](../Projects/Ziren/ZkmRecursionCore/Model/Compiler.lean) has one operation for each of the 73 kinds
that `compile_one` accepts. [`Ir.holds`](../Projects/Ziren/ZkmRecursionCore/Spec/Registers.lean) gives an operation
its meaning on register values, where a register holds a block of five field elements.

- [`lowering_operations`](../Claims/Lowering.lean): on every memory on which the compiled instructions hold, each
  operation holds for the blocks stored at the addresses of its registers. The proof is an induction over the list
  of operations for every program that the model accepts.
- [`lowering_counts`](../Claims/Lowering.lean): the compiled read counts are the exact numbers of reads, every
  address has one writer, and the instructions read as often as the compiler counted. These are the premises that
  `machine_memory` and `machine_exact` leave open.
- [`lowering_memory`](../Claims/Lowering.lean) and [`lowering_exact`](../Claims/Lowering.lean) compose the two layers:
  satisfying rows with a balanced memory argument that carry a compiled program execute every builder operation.
- [`lowering_completion`](../Claims/Lowering.lean): rows that carry the 382 instructions which the pinned compiler emits
  for the completion checks fix public values which pass `assert_complete`, and whose eight digest slots are the
  digest in the public values of the proof.

## Source correspondence

The model is written by hand from the Rust. The [probe](../Projects/Ziren/ZkmRecursionCore/extractor/compiled.rs)
runs the pinned compiler on two programs and prints the operations and the emitted instructions with their addresses
and read counts. [`lowering_samples`](../Claims/Lowering.lean) evaluates the model on the same operations in the kernel
and compares the instruction lists. The first program contains every accepted kind of operation, and the
[checker](../Projects/Ziren/ZkmRecursionCore/check.py) compares the kinds of the model, of the compiler source and of
that program. The second program is the completion check: a hint for the 248 public values and the flag, the 122
scalar instructions of the [extracted trace](recursion-ir.md), and the commitment.

## Whole programs

The [program probe](../Projects/Ziren/ZkmRecursionCore/extractor/programs.rs) builds four programs the way the
pinned prover does and prints their operations and the instructions that the pinned compiler emits. It requires the
instructions to equal those of `build_compose_program` and `build_wrap_program`.

| Program | Operations | `Parallel` blocks | Instructions | Counted reads |
| --- | ---: | ---: | ---: | ---: |
| Shrink | 517,358 | 10 | 531,181 | 1,029,556 |
| Compress, one proof | 752,831 | 9 | 802,917 | 1,715,643 |
| Compress, two proofs | 1,505,477 | 17 | 1,605,201 | 3,430,552 |
| Compress, three proofs | 2,258,123 | 25 | 2,407,485 | 5,145,461 |

The Compress programs verify proofs of the first shape of `RecursionShapeConfig::default()` and a membership proof
of height 19 for the verifying key. The Shrink program is the one that the prover calls shrink, built by
`build_wrap_program`. Programs for other shapes are not extracted.

The kernel does not evaluate the model on these programs. With a table in place of the association lists, the
kernel needs 6.5 ms and 0.65 MB for each operation: 154 s and 13 GB for 20,000 operations. A whole program
would exceed the memory of the machine. The link has two parts instead.

- [`lowering_fast`](../Claims/Lowering.lean) is proved for all programs. The
  [implementation](../Projects/Ziren/ZkmRecursionCore/Model/Fast.lean) keeps the registers and constants in binary
  tries and counts the reads, and the model returns whatever it returns.
  [`lowering_program`](../Claims/Lowering.lean) and [`lowering_program_exact`](../Claims/Lowering.lean) therefore
  execute every operation of a program from the equation `fast.compile prog = some (ops, n)` and
  `ops.length < 2 ^ 26`.
- That equation is checked for the four programs by [`tools/Replay.lean`](../tools/Replay.lean), which the Lean
  interpreter runs. It reads the two files of a program, evaluates `fast.compile` and compares the result with the
  instructions of the pinned compiler by `sameAll`. This run is a test and not a proof: no theorem states the
  equation for a whole program. The files take 17 to 107 MB each and are not committed.
  [`Programs.json`](../Projects/Ziren/ZkmRecursionCore/Generated/Programs.json) pins their SHA-256 digests and
  sizes, and `make check-recursion-programs` regenerates and compares them.

[`lowering_reads`](../Claims/Lowering.lean) bounds the counted reads of any compiled program by sixteen for each
instruction, so a program of fewer than `2 ^ 26` instructions stays below the characteristic. The program
theorems use this bound and no longer take the number of reads as a premise.

### Linked components

A component is linked when a theorem identifies a range of an extracted program with a fixed list of operations,
its template, at the registers of that program, and states what the template computes.

[`lowering_rename`](../Claims/Lowering.lean) is the general step: an operation at renamed registers holds for
register values exactly if the operation holds for the values read through the renaming.
[`lowering_segment`](../Claims/Lowering.lean) applies it to a program `pre ++ seg ++ post` with a renamed copy `seg`
of any list of operations: rows that carry the compiled program execute all its operations, and the operations of
the list hold for the register values read through the renaming. A statement about a list of operations therefore
applies wherever a renamed copy of the list occurs in a compiled program.

The [probe](../Projects/Ziren/ZkmRecursionCore/extractor/programs.rs) writes named ranges for each program. The
regions that the pinned code brackets with `cycle_tracker_v2_enter` and `cycle_tracker_v2_exit` carry the name of
the marker. For the three statements that open `verify_compress_jagged` and `verify_wrap_jagged`, which read the
witness, hash the verifying keys and check their membership, the probe builds the start of the program again and
requires it to be the start of the whole program. [`Programs.json`](../Projects/Ziren/ZkmRecursionCore/Generated/Programs.json)
pins each range with the digest of its operations.

Four templates are linked.

- The hash of the public values, [`digestT`](../Projects/Ziren/ZkmRecursionCore/Proofs/Digest.lean): sixteen zeros
  and thirty permutations. [`lowering_digest`](../Claims/Lowering.lean) proves that the digest registers hold the
  [sponge](../Projects/Ziren/ZkmRecursionCore/Spec/Hash.lean) digest of the 240 values before them.
- The end of Shrink, [`shrinkT`](../Projects/Ziren/ZkmRecursionCore/Proofs/Digest.lean): the completion flag is
  one, the root of the allow-list in the public values is the root of the witness, the hash, the comparison with
  the digest of the child, and the commitment.
- The hash of a verifying key, [`keyT`](../Projects/Ziren/ZkmRecursionCore/Proofs/Member.lean), with
  [`lowering_key`](../Claims/Lowering.lean).
- The path check of the allow-list, [`merkleT`](../Projects/Ziren/ZkmRecursionCore/Proofs/Member.lean): 19 levels
  of eight selections and one permutation, the comparison with the root, and the comparison of the leaf with the
  digest of the key. [`lowering_path`](../Claims/Lowering.lean) proves that the root registers hold the end of the
  path from that digest, with each level written as the affine form of its selection.
  [`lowering_level`](../Claims/Lowering.lean) gives the two orders for the bits zero and one. The selection chip
  requires its bit to be zero or one, so [`lowering_path_tree`](../Claims/Lowering.lean) proves that every bit of
  the path is zero or one and that the root registers hold the root of the
  [tree of compressions](../Projects/Ziren/ZkmRecursionCore/Spec/Hash.lean) that has the digest at the position
  of those bits.

The theorems about whole programs combine them on one memory.

- [`lowering_digest_tail`](../Claims/Lowering.lean), for a program that ends in the hash, the completion checks and
  the commitment: the statement of `lowering_tail`, and the digest of the proof is the sponge hash of the 240
  committed values before the digest slots.
- [`lowering_shrink_end`](../Claims/Lowering.lean), for a program that ends in the end of Shrink: the committed
  public values have the completion flag one, their root of the allow-list is the value of the root registers,
  and their digest slots carry the digest of the proof, which is the sponge hash of the 240 values before them
  and equals the value of the digest registers that the end compares with it.
- [`lowering_compose_member`](../Claims/Lowering.lean) and [`lowering_shrink_member`](../Claims/Lowering.lean), for
  a program that also contains the hash of a key and its path check: the root of the allow-list in the committed
  public values is the end of the path from the digest of the key. They hold for each child of a Compose program.
  [`lowering_compose_tree`](../Claims/Lowering.lean) and [`lowering_shrink_tree`](../Claims/Lowering.lean) state
  the same with membership: every bit of the path is zero or one, and that root is the root of the tree of
  compressions with the digest of the key at the position of the bits.

The kernel compares the committed ranges with the templates:
[`lowering_compose_tails`](../Claims/Lowering.lean) for the 123 last operations of each Compose program,
[`lowering_compose_digests`](../Claims/Lowering.lean) for the 46 operations before them,
[`lowering_shrink_ends`](../Claims/Lowering.lean) for the 65 last operations of Shrink, and
[`lowering_members`](../Claims/Lowering.lean) for the seven pairs of a key hash and a path check, with the two
register links that the member theorems take as premises. The ranges are committed in
[`Tails.lean`](../Projects/Ziren/ZkmRecursionCore/Generated/Tails.lean),
[`Ends.lean`](../Projects/Ziren/ZkmRecursionCore/Generated/Ends.lean) and
[`Members.lean`](../Projects/Ziren/ZkmRecursionCore/Generated/Members.lean). That each committed range is the range
of its extracted program is compared by `make check-recursion-programs` and is not a theorem, like the equation
between the model and the pinned compiler on the whole program.

| Component | Compress, one to three proofs | Shrink |
| --- | --- | --- |
| Hash of each verifying key | linked for every child | linked |
| Path check of the allow-list | linked for every child as membership in a tree of compressions with Boolean path bits; its root is the root in the committed public values | linked in the same form |
| Completion checks | linked | the program has none; its end requires the completion flag to be one, linked |
| Hash of the public values and commitment of the digest | linked: the committed digest is the sponge hash of the committed values | linked, with the comparison to the digest of the child |
| Comparison of the root of the allow-list with the public values of the child | executed as operations in the compose loop | linked in the end |
| Compose loop | executed as operations; its [claims](../Claims/Programs.lean) are about a model | not present |
| Challenger and transcript | executed as operations; model | executed as operations; model |
| WHIR opening | range `whir_open` pinned; executed as operations; model | the same |
| Zerocheck | [certified](recursion-equations.md): the operations assert the native equations | the same |
| LogUp-GKR | [certified](recursion-equations.md) in the same way | the same |
| Jagged reduction | [certified](recursion-equations.md) up to the final evaluation of its inner sumcheck | the same |
| Jagged evaluation | ranges `jagged_eval_sumcheck` and `row_count_le_cube` pinned; executed as operations; model | the same |

"Executed as operations" means that `Ir.holds` is true of each extracted operation on the register values. No
theorem identifies such a range with the trace of its component. "Certified" means that the kernel finds the
equations of the component in the operations, in a module that `make check-recursion-equations-all` generates. A pinned range fixes where the component lies
and is the input that `lowering_segment` needs once a statement about its operations exists.

The member theorems name the registers of the commitment and of the start address of the key, and the end of
Shrink names the registers that it commits and the digest registers that it compares. That the verification of
the child reads the same key and observes the same public values is a property of the operations between the
linked ranges and is not stated. The specifications of the sponge, of the hash of a key and of the compression are written by hand
from [`hash.rs`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/hash.rs#L42-L50),
[`types.rs`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/types.rs#L64-L74) and
[`merkle_tree.rs`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/merkle_tree.rs#L131-L145).

### Parallel blocks

A `Parallel` operation holds blocks of operations. The pinned compiler lowers the blocks in order with the one
compiler state ([`compile_block`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/compiler/src/circuit/compiler.rs#L739-L803), lines 773 and 782), and a program lists the instructions of its
blocks in that order ([`RawProgram::iter`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/core/src/runtime/seq_block.rs#L66-L68) and lines 181 to 190 of the same file). The
instructions of a program with blocks are therefore those of the flat list of its operations. This is read from the
source and trusted. The check requires the quoted lines to be present, and the replay confirms the consequence on
the 61 blocks of the four programs. The block structure affects only how the trace is generated. The theorems take
the instructions of the rows up to order, so they do not depend on it.

## Limits

- No theorem states that the model returns the instructions of a whole program. The replay is run by the Lean
  interpreter, and the probe, the parser of the replay and the interpreter are trusted for it.
- Agreement of the model with the compiler on programs other than the two samples and the four replayed programs is
  trusted. Other shapes, other heights of the allow-list and the remaining recursion programs are not extracted.
- The model takes a flat list of operations. The treatment of `Parallel` blocks is trusted as described above.
- The rows must carry the compiled instructions, up to order. That the verifying key commits to the preprocessed
  columns of this program is the fixed-column premise of the machine.
- The balance of the memory argument remains a premise.
- The number of counted reads is bounded by `lowering_reads` for programs of fewer than `2 ^ 26` instructions.
- A hint constrains nothing. A plain quotient is constrained by its product, and only if some instruction reads it.
  The operation semantics state exactly this, and a program must supply the missing facts by its own
  assertions. The bit of `Select` is zero or one, which the selection chip requires.
- The machine commits to the digest only. `lowering_digest_tail` and `lowering_shrink_end` relate the remaining
  public values to the proof through the sponge hash in the digest slots. No theorem states that the sponge is
  collision resistant.
- The path check of the allow-list gives membership of the digest of the key in a tree of compressions with the
  committed root. That two different leaves cannot have paths to one root is collision resistance of the
  compression, which no theorem states.
- The components in the [table](#linked-components) that are marked as executed are not related to their claims.
  The scalar bridge `lowering_scalar` covers the instruction forms of [BuilderIR](../Lib/BuilderIR.lean) without
  range checks.

## Division and selection sites

The machine accepts every quotient of zero by zero and does not constrain a plain quotient that nothing reads.
Its [selection chip](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/core/src/chips/select.rs#L230)
requires the bit of every `Select` instruction to be zero or one. The tables list sites in
[`crates/recursion/circuit/src`](https://github.com/ProjectZKM/Ziren/tree/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src) with the reason for which the site is safe.
The selection table also names the guard each site has in the program itself. A quotient that
nothing reads is used by no later check, so only a zero divisor matters below.

| Division | Quotient | Reason | Lean claim |
|---|---|---|---|
| [`univariate_skip.rs:48`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/univariate_skip.rs#L48) | Lagrange weight `vanish * c / (z - w)` | [`assert_off_skip_domain`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/univariate_skip.rs#L18-L27) asserts `z^16 != 1`, so no divisor is zero. Both callers assert it first: [`jagged_eval_primitives.rs:196`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/jagged_eval_primitives.rs#L196) and [`zerocheck.rs:360`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/zerocheck.rs#L360). | `skip_weights`, `jagged_inner`, `branch_evaluation` |
| [`logup_gkr.rs:573`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/logup_gkr.rs#L573-L575) | LogUp output fraction `n / d` | [`logup_gkr.rs:569`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/logup_gkr.rs#L569) asserts `d != 0` in the same loop. | `logup_table` |
| [`logup_gkr.rs:114`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/zk/logup_gkr.rs#L114) | LogUp output fraction `n / d` | [`logup_gkr.rs:113`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/zk/logup_gkr.rs#L113) asserts `d != 0` in the same loop. | |
| [`public_values_folder.rs:152`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/public_values_folder.rs#L152) | Interaction term `multiplicity / denominator` | Each denominator is recorded and [`logup_gkr.rs:240`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/logup_gkr.rs#L240-L242) asserts it nonzero. | |
| [`whir.rs:378`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/zk/whir.rs#L378) | `rho * scale / last_coefficient` | [`whir.rs:354`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/zk/whir.rs#L354) asserts the divisor nonzero. | |
| [`jagged_eval_primitives.rs:298`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/jagged_eval_primitives.rs#L298) | `(1 - p) / (2p - 1)` | The divisor is zero only at `p = 1/2`, where the dividend is `1/2`. The product constraint then has no solution, so the proof is rejected and no quotient is free. The source [states this](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/jagged_eval_primitives.rs#L257-L261). | `weighted_prefixes` takes regular divisors as a premise |

Other divisions are not instructions of a recursion program: constants inverted by the host
([`univariate_skip.rs:43`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/univariate_skip.rs#L43), [`univariate.rs:112`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/univariate.rs#L112), [`univariate.rs:140`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/univariate.rs#L140),
[`sumcheck.rs:266`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/sumcheck.rs#L266), [`cells.rs:51`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/zk/cells.rs#L51), [`cells.rs:200`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/zk/cells.rs#L200)), tests
([`jagged_eval_primitives.rs:420`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/jagged_eval_primitives.rs#L420), [`challenger.rs:883`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/challenger.rs#L883-L884)), and
[`domain.rs`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/domain.rs#L51-L88), whose `selectors_at_point_variable` has no caller.

| Selection | Bit | Reason |
|---|---|---|
| [`whir_circuit.rs:379`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/whir_circuit.rs#L379) in `merkle_bind_leaf`, called from [`whir_circuit.rs`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/whir_circuit.rs#L570-L684) and [`zk/whir.rs`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/zk/whir.rs#L490-L663) | Query index bits | The bits come from [`sample_bits`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/challenger.rs#L131-L136), whose decomposition [`builder.rs:69`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/compiler/src/circuit/builder.rs#L69) asserts every bit Boolean. |
| [`whir_circuit.rs:355`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/whir_circuit.rs#L355) in `exp_bits_lsb` | Query index bits | The same bits. The selection is the affine form `1 + bit * (pow - 1)`. |
| [`global_challenge.rs:219`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/global_challenge.rs#L219-L237) | Lane selector | [`global_challenge.rs:207`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/global_challenge.rs#L207-L210) asserts every bit Boolean and their sum equal to one. |
| [`merkle_tree.rs:141`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/merkle_tree.rs#L141) in `verify`, called from [`vkey_proof.rs:83`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/machine/vkey_proof.rs#L83) | Index bits of the verifying key path | The bits are [read from the witness](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/machine/witness.rs#L165) with [`read_bit`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/lib.rs#L297-L301), which asserts `bit * (bit - 1) = 0` in the inner and wrap configurations. |

The compiled form of the scalar and extension selections in [`lib.rs`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/lib.rs#L361-L388) is affine in the bit, and
[`lowering_operations`](../Claims/Lowering.lean) gives the `Select` instruction the same affine meaning together
with a bit that is zero or one. The scalar selections that are written as arithmetic, such as `exp_bits_lsb`, do
not pass through the chip and rely on the guard of their site.

## Reproduction

`make check-recursion-machine` runs the probe, compares the generated samples byte for byte and builds the claims.
`make check-recursion-machine-negative` changes the pinned compiler in three places and requires the sample
theorems to fail, and requires 24 altered statements to fail in their own proofs.
`make check-recursion-programs` extracts the four programs, compares their digests, their named ranges and the
committed ranges, and replays them. It requires the replay to reject instructions of Shrink that differ in one
address, and the comparison with the templates to reject two altered ends of Shrink. It takes about
twenty minutes, and `make check-all` includes it.
