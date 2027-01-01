# Solver evidence

Use a separate Python environment on Linux. Install `tools/solvers/requirements.txt`
with pip and run `make check-solvers SOLVER_PYTHON=/path/to/venv/bin/python`.
This optional acceptance target requires both pinned solvers. No solver
output is imported as a Lean axiom.

The runner discovers project `queries.py` files. Each task supplies an ID,
integer variables, a common SMT-LIB body, an expected result and an independent
Python replay function. The worker parses the same QF_LIA bytes with Z3 and
cvc5. Each process has a 15 second deadline and a 1 GiB address space limit.
Set `--timeout` in seconds and `--memory` in MiB on `tools/solvers/run.py`
to change the limits. Each pair runs concurrently. The elapsed time includes
process startup. Per-backend JSON records the input digest, version, result,
witness, replay status, elapsed milliseconds, command and limits. Feed the
adjacent `query.smt2` to the recorded command on standard input. The summary
is `.work/solvers/linear.json`.

SAT requires an independently reproduced witness. UNSAT describes the encoded
disagreement query only. Unsupported results, errors and timeouts fail the
acceptance target. They provide no evidence for the obligation. The default
suite includes intentional rule changes to test the witness path.

[Hyperliquid](../../Projects/Hyperliquid/queries.py) compares the BTC tier
threshold, leverage and continuous deduction, signed funding truncation and
strict liquidation thresholds with independent arithmetic relations. It uses
a precomputed funding numerator and equally scaled equity and maintenance.
It does not determine the historical price, validate the engine or prove that
a satisfying arithmetic input is reachable by a trader.

## Kernel reconstruction

[Lean reconstruction](kernel/README.md) checks the five original obligations
without an installed solver and can replay both backends’ SAT assignments.

## Bridge projections

`make check-bridge-solvers SOLVER_PYTHON=/path/to/venv/bin/python` also
requires the two Lean adapter exports under `Composition/{BitVM,Metis}/Transitions`.
Run `make check-goat-transitions` and `make check-metis-transitions` to bind
the snapshots to the executors. Use `--bridges --rules-root DIR` on
`run.py` to point to a separate checkout. Missing inputs are errors.
[Bridge obligations](BRIDGES.md) cover the complete finite tables, immediate
retries and controlled changes. The checker perturbs each field of every
solver witness and requires rejection.

## Unified run

With both [bridge](BRIDGES.md) adapters and the [bounded tools](BOUNDED.md)
installed, `make check-symbolic SOLVER_PYTHON=/path/to/venv/bin/python` runs
both task families. Add the contract prerequisites and use
`make check-symbolic-native` with the same Python setting for Foundry replay.
The runner writes `.work/solvers/results.json` and retains each specification,
command, raw solver output and normalized trace. Elapsed time covers the
backend invocation. Replay is a separate check. The default bounded timeout
is 90 seconds per backend. Use `--bounded-timeout` to override it.

For the finite bridges both model checkers receive identical TLA+ at depths
one and three. Each backend checks the reference relation and one deliberately
flipped success bit. All four counterexamples at depth three must reproduce
at the second attempted action. A depth-one pass on a two-step mutation
illustrates the limit of the bound. Neither bounded safety nor agreement
between tools is a Lean proof.
