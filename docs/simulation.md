# Finite schedule replay

[Simulation](../Lib/Simulation.lean) runs a finite list of transactions against an [execution model](../Lib/Execution.lean). The model defines primitive state changes. Its view translates one input into an ordered list of commands and reads the committed result. The simulator records the input, success flag, observation and visible state after each transaction.

## Reproducible inputs

A `Scenario S I` contains a version identifier, an initial state and the ordered input list. Each adapter should identify its protocol revision and model parameters in the version or initial state. Include clock readings, availability, faults and retry choices in the inputs. The optional `Choice Action Time Fault` structure keeps these values together. Execution reads no external clock or random source.

`simulate m v expected scenario` returns `none` if the recorded version differs from the expected string. On a match it returns a report from the specified initial state. Version comparison establishes equality of the labels only. The adapter is responsible for their source correspondence and for faithfully capturing its execution environment. Save the full scenario with every report. A schedule index alone is insufficient to reproduce a run.

## Execution and exploration

| Operation | Meaning |
|---|---|
| `distinctSchedules xs` | Enumerate the distinct permutations of the multiset of inputs. Each step selects a distinct next input and removes one occurrence. |
| `replay m v s xs` | Process inputs in their supplied order from state `s`. Failure rolls back the whole transaction and records a failed observation. Later inputs still execute. |
| `resume m v report suffix` | Continue at the report's final state, retaining its recorded frames. The replay law assumes an authentic report from the same model and view. |
| `fork m v s stem branches` | Replay a shared prefix once and continue independently along each submitted suffix. Each resulting report includes the prefix. |
| `checkPrefixes p s report` | Check the initial state and every visible transaction boundary. Intermediate states within a transaction are excluded. |
| `firstViolation p s report` | Return the first failing prefix length or `none`. Zero indicates that the initial state fails. A rejected input can leave the predicate true. |
| `allSchedules m v p s xs` | Check every prefix of every distinct ordering of the supplied actions. |

For example, the [reserve fixture](../tests/SimulationCore.lean) begins with one unit. An interrupted five-unit deposit rolls back. A retry succeeds, taking the balance to six. A collection before time 10 fails, a collection at time 10 succeeds, and a duplicate collection fails. The visible balances are `[1, 6, 6, 1, 1]`. A five-unit upper bound holds at both ends and first fails after transaction two.

## What the proofs establish

* `mem_distinctSchedules` and `nodup_distinctSchedules` prove exact permutation coverage and uniqueness. Repeated inputs retain their multiplicities. Equality includes all choices represented by the input type.
* `recorded`, `observations` and `replay_sound` relate the report to the input list, the execution trace and the labelled transition relation. `rejected` proves that a failed transaction leaves subsequent inputs the same starting state.
* `replay_append` and `fork_eq` establish equality of the full reports obtained by continuation and replay from the beginning.
* `prefixes_iff` and `allSchedules_iff` characterize the finite Boolean checks. `safe_prefixes` lifts a proof that each successful command preserves a predicate to every prefix of arbitrary-length replays, including failed transactions.

The laws quantify over arbitrary models and finite lists. An enumerated campaign fixes its initial state, input multiset and environmental choices. Enumeration may grow factorially. Permuting events does not enforce nondecreasing time, prerequisites or protocol feasibility. Adapters must specify which schedules are admissible and whether invalid attempts are modeled as rejections. A trace witnesses model reachability only under its premises. An outcome absent from a bounded campaign may still be reachable. Recovery by an explicit retry does not establish eventual delivery, fairness or liveness.

Run `make check-simulation-core` from the repository root. The [audit](../tools/simulation_audit.py) checks 17 theorem reports against the three permitted Lean axioms and runs 14 kernel examples. These cover version mismatches, the empty schedule, repeated inputs, all 120 permutations of five distinct inputs, rollback after partial execution, boundary times, recovery, forks and intermediate predicate failures.
