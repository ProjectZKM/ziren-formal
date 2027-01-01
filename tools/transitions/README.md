# Finite transition projections

A project adapter enumerates its existing Lean executor at a fixed environment.
The interchange file supplies a numeric initial state, named states with
natural-valued observations, concrete actions with arguments, and a total
table of `[source, action, success, destination]` rows. Indices start at zero.
Rows cover every pair once. A rejected call must preserve the projected state.
An accepted call may also leave it unchanged. Hidden history, environment
choices and unbounded amounts require separate refinement arguments.

Run `lake env python3 tools/transitions/run.py OUT --adapter PATH/adapter.py --native`.
The adapter exports `OUT/rules.json`. Omitting the adapter reads an existing
rules file. The generator emits a Lean program and TLA+ specification,
checks each Lean transition, audits the generated rollback theorem and
compares TLC's entire reachable state dump with the projection. Observation
and action labels include the values and parameters. The protocol state and
the instrumentation are separate. Every submitted call flips a parity bit,
including a repeated failure. A temporal stutter leaves every field unchanged.

The `mutate` pair selects one success bit to invert in the TLA+ model.
The regression requires a violation of `Consistent` and a JSON counterexample.
It checks step order, state, input identity, arguments, parity and observations
before producing `injected.json` and a corrected `control.json`. Unsupported
environment actions cause an error. The generated Lean replay and, with an
adapter, the existing Lean executor must identify the same first difference.
`--native` also requires real contract replay. A checker crash, timeout or
unmapped action cannot count as a reproduced counterexample. All artifacts
remain in OUT. These are controlled mutations. A baseline violation stops
the check and needs separate investigation.

Use Java and set `TLA2TOOLS` to the official [TLC jar](https://github.com/tlaplus/tlaplus/releases/tag/v1.8.0).
The previous Fleet pin and the 31 December 2026 release asset have distinct
digests listed in [run.py](run.py). The runner records which digest ran.
The Fleet check retains its original pin. The default generator tests use
only Python. TLC and Foundry run in the project-specific native checks.
Exhaustive agreement here concerns the enumerated projection. It gives no
theorem about the completeness of the projection, the compiler or an
unbounded state space.

## Compiler semantics

Run `make check-transition-binding` with Lean and Python. The default `make check` includes this step. For the full comparison, install [the pinned solver packages](../solvers/requirements.txt) in an isolated Python environment and supply the pinned TLC 1.8.0 jar.

```sh
TLA2TOOLS=/path/to/tla2tools.jar make check-transition-semantics SOLVER_PYTHON=/path/to/venv/bin/python
```

[Lib.Transition](../../Lib/Transition.lean) defines an order-independent source relation and validates its dense representation. There is one row per state and action. The initial state and every target are in range. Every rejected row keeps its source state. A frame records source, action, target, success, parity, action arguments and the complete target observation, including amounts.

The compiler has three targets in a restricted language.

* Lean matches the first arm with the requested constructor pair. Uniqueness and coverage follow from the checked row positions and the injectivity of `state × width + action`.
* The TLA+ fragment stores separate guard and target tuples. Lookup uses the one-based position `state × width + action + 1`. Its rejection branch selects the old state. The preservation theorem uses the rollback law to relate this branch to the explicit source target.
* [Lib.Transition.SMT](../../Lib/TransitionSMT.lean) emits a disjunction of conjunctions of equalities. Each attempted call binds the previous state index, selected action and all output fields to the corresponding row. The temporal stutter branch equates every pair of previous and next wires.

The theorem `SMT.preserve_history` starts with any finite source trace from the initial frame. It derives the required index bounds and proves that all three targets admit the same observations at every step. The converse holds on legal indices by the two `trace_correct` theorems. Counting changes of the parity bit recovers the number of attempts. Rejections and successful no-ops each count once. A temporal stutter leaves the entire frame unchanged, including its arguments and parity.

## Binding to the two snapshots

[The binding check](semantics.py) instantiates the compiler from the checked-in [GOAT](../../Composition/BitVM/Transitions/rules.json) and [Metis](../../Composition/Metis/Transitions/rules.json) tables. It extends the existing generated Lean program with proofs of density, the initial observation, constructor correspondence and one-step preservation for arbitrary frames. The kernel checks all source/action cases. The audit covers 25 generic theorems and five theorems per generated program, including its original rollback theorem. It permits only `propext`, `Classical.choice` and `Quot.sound`.

| Table | Rows | TLC labeled states | SMT-LIB equivalence | Altered references |
|---|---:|---:|---|---:|
| GOAT | 12 | 25 | UNSAT from both solvers | 6 |
| Metis | 16 | 33 | UNSAT from both solvers | 5 |

TLC compares the entire reachable dump of the existing unmodified specification with injection disabled. A separate cardinality check requires both parity values for every row and exactly one initial state. The labels include each action argument and observed value.

The emitted `Bridge.smt2` defines two Boolean predicates over integer wires, `initialFrame` and `transition`. A query can append an assertion over either predicate. The state and action names are encoded by their table indices. Choice equal to the number of actions denotes a temporal stutter. The same sentinel encodes the initial action, whose unused argument wires are zero. The profile requires uniform field names, sorted by key for each payload type. Prestate values are nonnegative, indices are bounded, and success and tick use 0 or 1.

[The independent SMT comparison](compare_smt.py) constructs an indexed expression with nested conditionals. It asks Z3 and cvc5 for any assignment where initial states or step relations differ in either direction. Each solver must return UNSAT. The controls change stuttering, rollback, success, parity, an action parameter or an amount in the reference. The check requires SAT and replays each complete witness against the original rows. Artifacts are retained under `.work/transition-semantics/{Goat,Metis}`, or `.work/transition-binding` for the Lean-only check.

The generic proofs cover the restricted target syntax and its interpretation. JSON decoding, text rendering, integer wire encoding, the external parsers and the model checker and solver implementations remain outside the Lean proof. The concrete checks exercise these interfaces on both snapshots. Existing project adapters separately check how each snapshot relates to its bounded execution environment.
