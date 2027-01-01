# Recursion Lowering

The recursion programs are written as builder operations and proved as rows of the
[recursion machine](../TRUST.md#recursion-machine-rows). The pinned
[`AsmCompiler`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/compiler/src/circuit/compiler.rs#L483-L712) lies between the two. It assigns an address to every
register and constant, emits one or more instructions for each operation and fills in how often each address is read.
This page states what is proved about that step at Ziren revision `72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e`.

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
| Shrink | 517,288 | 10 | 531,102 | 1,029,398 |
| Compress, one proof | 752,761 | 9 | 802,838 | 1,715,485 |
| Compress, two proofs | 1,505,337 | 17 | 1,605,043 | 3,430,236 |
| Compress, three proofs | 2,257,913 | 25 | 2,407,248 | 5,144,987 |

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

The last 123 operations of each Compress program are the 122 scalar operations of the completion checks and the
commitment to the public values, at the registers of that program.
[`lowering_compose_tails`](../Claims/Lowering.lean) proves this in the kernel for the three committed
[tails](../Projects/Ziren/ZkmRecursionCore/Generated/Tails.lean), and the check requires each tail to be the end of
its extracted program. [`lowering_tail`](../Claims/Lowering.lean) holds for every program with such an end: rows
that carry it execute the operations before the end, and the public values, which are the values of the 248
registers of the commitment, pass `assert_complete` and carry the digest of the proof in their digest slots.

| Component | State |
| --- | --- |
| Completion checks | linked inside Compress for one to three proofs |
| Commitment to the digest of the public values | linked for the eight digest slots; the hash that produces them is executed as operations and not related to a specification |
| Compose loop | executed as operations; its [claims](../Claims/Programs.lean) are about a model |
| Challenger and transcript | executed as operations; model |
| WHIR opening | executed as operations; model |
| Zerocheck | executed as operations; model |
| LogUp-GKR | executed as operations; model |
| Jagged evaluation | executed as operations; model |
| End of Shrink | executed as operations; not related to a claim |

"Executed as operations" means that `Ir.holds` is true of each extracted operation on the register values. No
theorem identifies a segment of an extracted program with the trace of one of these components.

### Parallel blocks

A `Parallel` operation holds blocks of operations. The pinned compiler lowers the blocks in order with the one
compiler state ([`compile_block`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/compiler/src/circuit/compiler.rs#L739-L803), lines 773 and 782), and a program lists the instructions of its
blocks in that order ([`RawProgram::iter`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/core/src/runtime/seq_block.rs#L66-L68) and lines 181 to 190 of the same file). The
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
  `Select` does not constrain its bit. The operation semantics state exactly this, and a program must supply
  the missing facts by its own assertions.
- The machine commits to the digest only, so `lowering_tail` relates the remaining public values to the proof
  through the digest slots and not through a hash.
- Apart from the end of Compress, the components of the programs are not related to their claims. The scalar bridge
  `lowering_scalar` covers the instruction forms of [BuilderIR](../Lib/BuilderIR.lean) without range checks.

## Division and selection sites

The machine accepts every quotient of zero by zero, does not constrain a plain quotient that nothing reads, and
does not require the bit of a selection to be Boolean. The tables list sites in
[`crates/recursion/circuit/src`](https://github.com/ProjectZKM/Ziren/tree/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src) with the reason for which the site is safe.
One selection has no guard at this revision and is marked in its row. A quotient that
nothing reads is used by no later check, so only a zero divisor matters below.

| Division | Quotient | Reason | Lean claim |
|---|---|---|---|
| [`univariate_skip.rs:48`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/univariate_skip.rs#L48) | Lagrange weight `vanish * c / (z - w)` | [`assert_off_skip_domain`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/univariate_skip.rs#L18-L27) asserts `z^16 != 1`, so no divisor is zero. Both callers assert it first: [`jagged_eval_primitives.rs:196`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/jagged_eval_primitives.rs#L196) and [`zerocheck.rs:360`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/zerocheck.rs#L360). | `skip_weights`, `jagged_inner`, `branch_evaluation` |
| [`logup_gkr.rs:573`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/logup_gkr.rs#L573-L575) | LogUp output fraction `n / d` | [`logup_gkr.rs:569`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/logup_gkr.rs#L569) asserts `d != 0` in the same loop. | `logup_table` |
| [`logup_gkr.rs:114`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/zk/logup_gkr.rs#L114) | LogUp output fraction `n / d` | [`logup_gkr.rs:113`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/zk/logup_gkr.rs#L113) asserts `d != 0` in the same loop. | |
| [`public_values_folder.rs:152`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/public_values_folder.rs#L152) | Interaction term `multiplicity / denominator` | Each denominator is recorded and [`logup_gkr.rs:240`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/logup_gkr.rs#L240-L242) asserts it nonzero. | |
| [`whir.rs:378`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/zk/whir.rs#L378) | `rho * scale / last_coefficient` | [`whir.rs:354`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/zk/whir.rs#L354) asserts the divisor nonzero. | |
| [`jagged_eval_primitives.rs:298`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/jagged_eval_primitives.rs#L298) | `(1 - p) / (2p - 1)` | The divisor is zero only at `p = 1/2`, where the dividend is `1/2`. The product constraint then has no solution, so the proof is rejected and no quotient is free. The source [states this](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/jagged_eval_primitives.rs#L257-L261). | `weighted_prefixes` takes regular divisors as a premise |

Other divisions are not instructions of a recursion program: constants inverted by the host
([`univariate_skip.rs:43`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/univariate_skip.rs#L43), [`univariate.rs:112`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/univariate.rs#L112), [`univariate.rs:140`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/univariate.rs#L140),
[`sumcheck.rs:266`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/sumcheck.rs#L266), [`cells.rs:51`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/zk/cells.rs#L51), [`cells.rs:200`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/zk/cells.rs#L200)), tests
([`jagged_eval_primitives.rs:420`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/jagged_eval_primitives.rs#L420), [`challenger.rs:883`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/challenger.rs#L883-L884)), and
[`domain.rs`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/domain.rs#L51-L88), whose `selectors_at_point_variable` has no caller.

| Selection | Bit | Reason |
|---|---|---|
| [`whir_circuit.rs:379`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/whir_circuit.rs#L379) in `merkle_bind_leaf`, called from [`whir_circuit.rs`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/whir_circuit.rs#L570-L683) and [`zk/whir.rs`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/zk/whir.rs#L490-L663) | Query index bits | The bits come from [`sample_bits`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/challenger.rs#L131-L136), whose decomposition [`builder.rs:69`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/compiler/src/circuit/builder.rs#L69) asserts every bit Boolean. |
| [`whir_circuit.rs:355`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/whir_circuit.rs#L355) in `exp_bits_lsb` | Query index bits | The same bits. The selection is the affine form `1 + bit * (pow - 1)`. |
| [`global_challenge.rs:219`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/global_challenge.rs#L219-L237) | Lane selector | [`global_challenge.rs:207`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/global_challenge.rs#L207-L210) asserts every bit Boolean and their sum equal to one. |
| [`merkle_tree.rs:141`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/merkle_tree.rs#L141) in `verify`, called from [`vkey_proof.rs:83`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/machine/vkey_proof.rs#L83) | Index bits of the verifying key path | **Not guarded at this revision.** The bits are [read from the witness](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/machine/witness.rs#L165) and nothing requires them to be Boolean. Ziren at `e364233d` [asserts it in the selection chip](https://github.com/ProjectZKM/Ziren/blob/e364233dd19dd7872957d91f67526b162bf0be6e/crates/recursion/core/src/chips/select.rs#L230). |

The compiled form of the scalar and extension selections in [`lib.rs`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/lib.rs#L359-L386) is affine in the bit, and
[`lowering_operations`](../Claims/Lowering.lean) gives the `Select` instruction the same affine meaning. At this
revision Booleanity is a fact about the bit at each site, not about the instruction. From `e364233d` on it is a constraint
of the selection chip. The statements here keep the pinned form until the pin moves.

## Reproduction

`make check-recursion-machine` runs the probe, compares the generated samples byte for byte and builds the claims.
`make check-recursion-machine-negative` changes the pinned compiler in three places and requires the sample
theorems to fail, and requires thirteen altered statements to fail in their own proofs.
`make check-recursion-programs` extracts the four programs, compares their digests and the tails, and replays
them. It requires the replay to reject instructions of Shrink that differ in one address. It takes about
twenty minutes, and `make check-all` includes it.
