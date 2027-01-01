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
