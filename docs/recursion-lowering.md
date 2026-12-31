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

## Limits

- Agreement of the model with the compiler on programs other than the two samples is trusted.
- The probe prints the operations of a `Parallel` block in order. The model takes a flat list and does not represent
  the block structure of the compiled program.
- The rows must carry the compiled instructions, up to order. That the verifying key commits to the preprocessed
  columns of this program is the fixed-column premise of the machine.
- The balance of the memory argument remains a premise.
- The number of counted reads must be below the field characteristic. This is a premise of the general theorems and
  is proved for the two samples.
- A hint constrains nothing. A plain quotient is constrained by its product, and only if some instruction reads it.
  `Select` does not constrain its bit. The operation semantics state exactly this, and a program must supply
  the missing facts by its own assertions.
- The completion theorem concerns the completion program alone. The machine commits to the digest only, so the
  theorem relates the remaining public values to the proof through the digest slots and not through a hash.
- The Compose loop, the caller tails and the Compress and Shrink programs are not lowered. The scalar bridge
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
theorems to fail, and requires four altered statements to fail in their own proofs.
