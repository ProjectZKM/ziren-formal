# BTC margin and liquidation rules

[Model.lean](Model.lean) defines two expressions over a typed syntax of
integer arithmetic, comparisons, conditional branches and conjunctions.
[Emit.lean](Emit.lean) uses these expressions to generate Lean, TLA+ and
SMT-LIB. The independent relations on the right of the SMT disagreement
queries provide a separate specification for each calculation.

## Model correspondence

The margin projection consumes nonnegative notional in 10⁻¹¹ quote units
and an integer leverage request. It returns the leverage cap, admission
decision and maintenance numerator. The threshold comes from the
[BTC margin model](../Margin/Model.lean). The 40× tier includes exactly
150 million quote units. The higher tier permits 20×. The maintenance
numerator is divided by 8,000,000 to obtain micro-USDC.

* `margin_model` proves agreement with the cap, admission and maintenance
  numerator for all absolute lot counts, marks and natural leverage requests.
  `margin_amounts` recovers the exact rational initial and maintenance amounts.
* `centered` proves that subtracting the threshold from both notional and
  the cut preserves cap and admission, and subtracts the same amount from
  the maintenance numerator. TLC uses this coordinate change to evaluate
  one-unit offsets from a threshold that exceeds its native integer range.

The liquidation projection takes signed lots, equity and maintenance in a
common positive scale, and a flag for an unsuccessful order-book attempt.
An open position breaches maintenance strictly below the requirement.
Backstop eligibility additionally requires the flag and equity strictly
below two thirds of maintenance.

* `liquidation_model` relates these decisions to the
  [isolated liquidation model](../Liquidation/Model.lean) for any exact
  common scale. `scaled_exact` constructs that scale from the product of
  the denominators of two rational amounts.
* `at_mark` composes the margin and liquidation expressions for any
  position, mark, natural leverage request and failure flag. Both
  expressions use the same mark. The construction preserves fractional
  maintenance and signed equity without rounding.

## Evidence

The emitted Lean function has a kernel proof of definitional equality to
the corresponding interpreted expression. Each target also reconstructs
the original normal query in [queries.py](../queries.py) and the two
generated UNSAT statements. The [decoder](../../../tools/solvers/kernel/render.py)
reads the SMT-LIB declarations and all assertions. Lean proves the
resulting implications over every declared integer input. The closed
sample query is checked by kernel reduction.

| Rule family | TLC and SMT sample coverage | Deliberate SMT changes |
| --- | --- | --- |
| Margin | 18 states from offsets −1, 0, 1 and leverage 0, 1, 20, 21, 40, 41 | Exclude the cut from the lower tier or omit the upper-tier deduction |
| Liquidation | 10 states covering long, short, flat, negative equity, equality, the two-thirds boundary and both flag values | Include equality in the liquidation or backstop trigger |

Z3 and cvc5 must each return UNSAT for `symbolic` and `samples`, then SAT
for each deliberate change. For every SAT assignment, Lean verifies both
the decoded assertions and the output difference between the emitted
function and the modified expression. TLC must report its first mismatch
at state 7 for the changed leverage cap and state 6 for the changed
backstop trigger. Lean replays every positive TLC observation and the first
erroneous backstop decision or cap. Each run audits 15 named theorems,
including six shared model proofs. The permitted axioms are `propext`,
`Classical.choice` and `Quot.sound`.

The universal proofs cover the Lean models and the decoded formulas.
The text decoder remains a trust boundary. TLC checks finite inputs.
The SMT formulas start from an integer notional or scaled amounts.
The Lean theorems supply the reduction from positions and rational values.
Mark formation, order-book execution and the production engine are outside
this comparison.

## Reproduction

Use the pinned Lean toolchain, Java 21, [TLC v1.8.0](https://github.com/tlaplus/tlaplus/releases/tag/v1.8.0)
and the [solver environment](../../../tools/solvers/README.md).

```sh
make -j2 check-margin-semantics check-liquidation-semantics \
  SOLVER_PYTHON=/path/to/venv/bin/python TLA2TOOLS=/path/to/tla2tools-v1.8.0.jar
```

The targets are independent. Each generates `Generated.lean`, `Rules.tla`,
TLC observations, `Audit.lean` and `audit.log` under
`.work/margin-semantics/` or `.work/liquidation-semantics/`.
The submitted bytes and backend records are retained in
`solver/<id>/{query.smt2,z3.json,cvc5.json}`.
