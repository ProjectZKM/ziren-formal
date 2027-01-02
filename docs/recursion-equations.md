# The equations that a recursion program asserts

The recursive verifier folds the constraints of a chip as the native one does
([`folder_conforms`](../Claims/Conformance.lean)). This page states what is proved about the next
step: that the program passes these values into the equations of LogUp, of the zerocheck and of the
jagged reduction, and that these are the equations of the native verifier. All source references
are to Ziren `bf38a7e3c4427674ecac294372bd715228900a91`.

## Statement

A [`Certificate`](../Projects/Ziren/ZkmRecursionCore/Model/Equations/Shard.lean) names one shard proof
inside a recursion program. It holds the arithmetic operations on which the equations depend, a
table in which equal values have one entry, the registers of the proof, and a hint for every step.

- [`asserted_equations`](../Claims/Equations.lean): on all register values on which the operations
  hold, the data of the proof satisfies `Recursive`. This is the conjunction of
  - the LogUp equations, from the output of the circuit to the leaves, with the native fraction of
    every lookup on the opened row and on the zero row, and with the digest of the public values,
  - `Zero.Ordinary`, in which the evaluation of each chip is the output of the recursive folder at
    the opened columns, with the folding challenge and the public values of the same proof,
  - the jagged reduction of the columns that the zerocheck opened, for any final evaluation of its
    inner sumcheck and any opening of the committed polynomial.
- [`asserted_native`](../Claims/Equations.lean): if the [tables](../TRUST.md#chips-of-the-core-and-wrap-machines)
  of the chips pass the kernel check, the same values satisfy `Native`, in which each chip has the
  native fold of its constraints. Both verifiers then check the same equations on the same data.
- [`asserted_heights`](../Claims/Equations.lean): if the certificate reads the heights, the value that
  the program computes as the height of a chip is the one height that the native verifier accepts
  for the opened degree bits.
- [`program_checks`](../Claims/Equations.lean): satisfying, balanced rows of the recursion machine that
  carry a compiled program give one memory on which this holds for every certificate whose
  operations occur in the program.

The premise of the first three is that the operations hold on the register values. No source marker
is involved. `program_checks` derives this premise from the rows.

[`child_accepted`](../Claims/Equations.lean) puts the values of a child of the recursion machine into
`Shard.Accepted`. The premise `evaluated` of [`native_logup`](../Claims/Conformance.lean) is then a
theorem, [`child_evaluated`](../Claims/Equations.lean).

### Use for a proof tree

[`Check`](../Composition/Ziren/Equations.lean) is the check of one shard proof, of the core machine or of
the recursion machine. `check c ρ` is the check that the certificate `c` finds on the registers `ρ`.
The step from a parent to its children is `program_checks`: rows that carry the program of the parent
give `(check c ρ).accepted` and `(check c ρ).native` for each child. For a leaf the program is
Normalize and the chips are those of the core machine. What the step takes is listed
[below](#what-remains-a-premise).

## How a certificate is checked

`zerocheck`, `logup`, `reduction` and `heights` in
[`Verifier.lean`](../Projects/Ziren/ZkmRecursionCore/Model/Equations/Verifier.lean) are the steps of the
verifier, written over entries of a table. The [checker](../Projects/Ziren/ZkmRecursionCore/Model/Equations/Checker.lean)
runs them on an extracted program. It accepts an operation only if the table has the result, and an
equation only if the program asserts it. The [proofs](../Projects/Ziren/ZkmRecursionCore/Proofs/Equations)
show that a run that succeeds gives the equations of the reviewed models. A wrong hint makes the
check fail. It cannot make a false statement pass.

The recursion machine leaves a quotient free if no instruction reads it. For every quotient the
checker therefore asks for an operation of the trace that reads it, and `program_checks` derives from
it that the quotient is constrained.

The [probe](../Projects/Ziren/ZkmRecursionCore/extractor/equations.rs) builds the programs of the pinned
prover on dummy proofs. [`tools/Equations.lean`](../tools/Equations.lean) finds the steps in the
operations and writes the certificate. The kernel checks it in a module outside this library,
because the certificates take 1 to 55 MB. The module ends in the theorem `native` for its program.

`make check-recursion-equations` checks the Normalize program of the global memory shard and Compress
with one proof. `make check-recursion-equations-all` checks every program in the table of
[shapes](#shapes-of-the-prover) below.
[`Equations.json`](../Projects/Ziren/ZkmRecursionCore/Generated/Equations.json) pins the digests of the
operations, the registers and the tables. For Compress with one to three proofs of the first class and
for Shrink the check also compares four ranges with the digests of the
[replayed programs](recursion-lowering.md#whole-programs). Every certificate reads the heights.

### Shapes of the prover

The prover builds a verifying key for each shape that [`ZKMProofShape::generate_all`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/prover/src/shapes.rs#L534-L546)
enumerates. The probe cuts the enumeration of the Normalize classes and of the global rounds from
the pinned source and writes every shape.
[`Shapes.json`](../Projects/Ziren/ZkmRecursionCore/Generated/Shapes.json) pins the list by its digest
and counts it. The shapes of the recursion machine are the tuples of the pin classes of the children,
`3` classes and one to `3` children, which the check reads from the constants of the prover.

| Shape | Admitted | With a certificate |
| --- | --- | --- |
| Compose, one to three children | 39 tuples of classes | all 39, every child |
| Compose that closes the tree | 3 classes | all 3 |
| Deferred, one to three proofs | 39 tuples of classes | all 39, every proof |
| Shrink | the root class | yes, with the heights |
| Normalize | 41,547 classes of 14 chip sets | one class of each of 13 chip sets |
| Global round | 282 shapes | none |

The Normalize program of a class is built on a dummy shard with 32 rows per chip, and `Shapes.json`
records whether its class is one that the prover enumerates. The blocks of the three rounds of a
class enter the program, so the other classes of a chip set have programs without a certificate.
Three kinds of shapes are not covered:

- **The other Normalize classes.** They are built from the same verifier with other blocks of the
  three rounds. Their certificates are as large as the one of their chip set, up to a million entries,
  and are not made.
- **The shard with the Keccak worker chip.** The verifier runs the layered sumchecks of this chip
  and binds their claims in the zerocheck. The steps in `Verifier.lean` have neither, so the search
  stops in LogUp. The [layered verifier](../Composition/Ziren/KeccakLayers/Verifier.lean) is modelled
  on its own and is not connected to the certificates.
- **The global rounds.** Their proofs hold global lookups, which the model of LogUp excludes.

Shrink splits an extension value into limbs without the coordinate instruction: it asserts that
the value is the sum of the limbs times the coordinates and [binds](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/compiler/src/circuit/builder.rs#L254-L277)
each limb to a base field value by an addition. The checker accepts this as a split of the
heights, and [`fact_split`](../Projects/Ziren/ZkmRecursionCore/Proofs/Equations/Trace.lean) proves that
the first limb is then the base coordinate of the value. The negative check changes the builder in
four ways, each of which leaves a limb unbound or in the wrong coordinate, and requires that
Shrink then has no certificate.

## The values that both verifiers observe

[`native_transcript`](../Claims/Conformance.lean) compares the order of the challenger calls and reads
both orders in one way. Two values are computed differently by the two verifiers.

- The native verifier observes the height that the proof states. The recursive one observes the value of
  bits that it rebuilds from the opened degree.
- The native verifier observes three coefficients that it interpolates from the values of a round
  polynomial of the jagged reduction at zero, one and two. The recursive one receives the coefficients.

The [translator](../Projects/Ziren/ZkmRecursionCircuit/extractor/ir/src/bin/native_values.rs) turns the native
functions for both into [Lean](../Projects/Ziren/ZkmRecursionCircuit/Generated/NativeValues.lean).
[`native_values`](../Claims/Equations.lean) proves that for a child with native heights and rounds of three
coefficients there is a native proof with the same values, which passes the native comparison of the
heights and the native round checks, and on which the native verifier sends the same steps through
the challenger. [`native_round`](../Claims/Equations.lean) states that the interpolation is a bijection.
All other steps are still read with one interpretation.

## What remains a premise

1. **The challenges.** The data contains the registers of the samples. That they are the samples of the
   challenger on the specified transcript is not derived from the operations. The same holds for the
   statement that the registers of the openings, of the messages and of the heights are the ones that
   the challenger absorbs.
2. **The two links of the reduction.** `Reduced` is stated for every final evaluation of the inner
   sumcheck and every opening. The [prefix-sum evaluation](../Claims/Shard.lean) and WHIR supply them.
3. **The program.** The rows must carry the compiled program, and the compiler model must return it. This
   is [replayed](recursion-lowering.md#whole-programs) for Shrink and for Compress with one to three
   children of the first class. It is not replayed for the other programs.
4. **The rows.** That they satisfy the chips and balance is the conclusion of the proof system for the
   parent. Acceptance of a parent proof gives it only through the soundness of its own openings.
5. **The registers.** A [record](../Projects/Ziren/ZkmRecursionCore/extractor/equations_log.rs) compiled into
   the verifier says which registers hold the openings, the messages and the samples. The check
   compares the certificate with it.
6. **The preprocessed heights and the committed columns.** The equations read the openings of a proof. Their
   relation to the commitments is the subject of the opening.

Not covered: the shapes [listed above](#shapes-of-the-prover), the zero-knowledge shards and the outer
circuit. The digest of the public values of a core shard is the sum of the signed fractions of its
six public lookups, which the program computes and the probe reads from the pinned
`eval_public_values`.

For the recursion machine the chips are given by tables. The [terms](../Projects/Ziren/ZkmRecursionCore/Generated/Folded.lean)
of [`folded_air`](../Claims/Conformance.lean) are exported from the same functions, and no theorem
identifies the two, so the premise `folded` of [`native_zerocheck`](../Claims/Conformance.lean), which
names the chips, is not discharged in that form.
