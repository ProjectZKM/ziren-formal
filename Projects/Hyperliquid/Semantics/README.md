# Signed BTC funding semantics

[Model.lean](Model.lean) defines one expression, `rule`, over the gross
product `position × oracle × rate`. A positive product gives a debit.
The expression negates the input and truncates its last 23 decimal places
toward zero. The scale comes from [Funding.denominator](../Funding/Model.lean).
Position is in units of 10⁻⁵ BTC, oracle price in micro-USDT per BTC and
the hourly rate in units of 10⁻¹⁸. The result is a signed micro-USDC
account delta under the assumptions of the [funding model](../Funding/README.md).

## Correctness

The restricted syntax consists of an integer input, negation and truncation
by a power of ten. The following statements are proved in Lean 4.37.

* `funding_payment` relates the rule to `Funding.payment .towardZero` for
  every signed position, natural oracle price and signed hourly rate.
  `exact_multiple` proves that a product of `k` and the denominator yields
  exactly `-k`, including when `k` is negative.
* `smt_correct` covers every expression and integer input. One translation
  divides the magnitude and restores the sign. The second adds one to
  Euclidean division precisely for negative inexact dividends.
* `tla_correct` covers every expression and signed decimal digit sequence.
  The representation stores a sign bit and the least significant digit
  first. Dropping digits implements magnitude division. Sign inversion and
  normalization of zero preserve the intended integer interpretation.
  TLC manipulates digits and small indices, avoiding large integer literals.
* `agree_payment` combines both translations and the signed encoding with
  the original payment model. [Emit.lean](Emit.lean) also emits a Lean
  function and a proof of its definitional equality to the rule.

These proofs concern the semantics of the syntax trees. The generated
Lean function is checked again by the kernel. The TLA+ and SMT-LIB
printers, parsers and external tools are checked experimentally. Solver
verdicts contribute no axioms. The choice of rounding policy is a replay
assumption. Timing, premium reconstruction, the exchange implementation
and the reachability of example amounts lie outside this result.

## Reproduction

Use the repository Lean toolchain, Java 21, a pinned
[TLC v1.8.0](https://github.com/tlaplus/tlaplus/releases/tag/v1.8.0)
jar and the [solver environment](../../../tools/solvers/README.md).

```sh
make check-funding-semantics SOLVER_PYTHON=/path/to/venv/bin/python \
  TLA2TOOLS=/path/to/tla2tools-v1.8.0.jar
```

The target regenerates all artifacts under `.work/funding-semantics/`.
`Generated.lean`, `Audit.lean` and `audit.log` record the compiled
expression, witness checks and dependencies of 16 theorems. The allowed
axioms are `propext`, `Classical.choice` and `Quot.sound`.

| Experiment | Domain | Required result |
| --- | --- | --- |
| `symbolic.smt2` | Unrestricted integer gross product | Both solvers find disagreement UNSAT |
| `samples.smt2` | 31 signed cases from `samples.tsv` | Both translations match every payment |
| `floor.smt2` | Strictly negative dividend smaller than one unit in magnitude | Both solvers witness a floor error |
| `direction.smt2` | Exact multiples above 2²⁵⁶ | Both solvers witness a reversed payment |
| `Funding.tla` | Cycle through all 31 cases | Every input and payment matches the expected digits |
| `Funding.tla` with `Fault` | Same cycle with reversed payment | First failure at state 8, gross 10²³, payment +1 instead of −1 |

The finite cases include zero, both signs, adjacent values around exact
division, 2²⁵⁶ and its neighbors, and an exact payment of magnitude 10⁶⁰.
Python checks the samples with exact fractions. Each backend's verdict
and query digest are retained under `solver/`. The TLC states are in
`normal.json` and `mutant.json`. Lean checks the four solver witnesses
and the first erroneous TLC payment by kernel reduction.
