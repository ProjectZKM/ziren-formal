# From generated solver inputs to business properties

Run `make check-generated-evidence SOLVER_PYTHON=/path/to/venv/bin/python`.
Use the [solver](../README.md), [TLC](../../transitions/README.md) and
[certificate](../../certificates/GENERATED.md) prerequisites. With the two
pinned source archives cached, add `CERTIFICATE_FLAGS=--offline`. This
target regenerates every query. It requires a fresh external check and
kernel audit. Its output is `.work/verification/report.json`.

The five original [reconstructions](README.md) remain separate. This
suite checks two bridge transition queries and six BTC queries.

| Profile | Inputs | Property |
|---|---|---|
| Goat | 29 integers | Initial frame and transition membership match the indexed interpretation of the 12 Gateway rows. |
| Metis | 25 integers | The same correspondence holds for the 16 ERC20 rows. |
| Funding | Signed gross amount | Both translations implement the negative gross amount truncated toward zero at scale 10²³. |
| FundingSamples | Closed, 31 cases | Both translations agree with payment on signed samples, including large and inexact values. |
| Margin | Nonnegative `n` and `leverage` | The cap, admission and maintenance numerator agree at and around the tier boundary. |
| MarginSamples | Closed, 18 cases | The generated values agree with the margin model on the original sample table. |
| Liquidation | Signed lots and equity, nonnegative maintenance, failure flag 0 or 1 | Both strict trigger decisions agree with the equity gap formulation. |
| LiquidationSamples | Closed, 10 cases | Both decisions agree with the original liquidation samples. |

The bridge proofs quantify over all integer assignments to the named
pre-frame and post-frame fields and choice. The predicates themselves
guard the valid domain. Explicit stutter and rejection have different
tick semantics. The principal and liveness theorems require additional
conditions. Production payment, historical prices and transaction
reachability are outside these statements.

[meaning.py](meaning.py) reads each full ASCII input, including whitespace.
The generated declaration `raw` represents its characters in small lists
to keep kernel reduction tractable. Each namespace `Meaning.<profile>`
provides the following checked steps.

1. `parsed` and `valid` relate the original characters to the command
   representation. `exact_syntax` preserves the entire parsed tree.
2. `computes` shows that symbolic evaluation succeeds for **every**
   valuation with term depth 256. Each free integer is read by its exact
   SMT name. An exhausted budget or invalid command cannot prove this.
3. `correspondence` and `meaning` connect the Boolean disagreement to
   the negated business predicate. `business_true` and `evaluated`
   establish the property and rule out an inconclusive evaluation.
4. `unsat` applies `no_disagreement` and canonical re-parsing to the
   actual input. Every declaration is audited for transitive axioms.

The two `Bridge.smt2` files only define predicates. The corresponding
`equivalence/query.smt2` files add the indexed reference and the assertion.
The 17 changed queries are intentional controls. Both backend assignments
are checked by the executable reader and by kernel reduction of all the
reconstructed assertions. These concrete checks still rely on the restricted
term translator. The eight universal results use the Lean parser and evaluator
on the input characters. File input, external solver and certificate tools,
and correspondence of the projected models to deployed software remain
distinct trust boundaries.
