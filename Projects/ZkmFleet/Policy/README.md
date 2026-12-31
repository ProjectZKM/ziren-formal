# Preemption and batch retry policy

Run `lake env python3 Projects/ZkmFleet/Policy/check.py` at the repository root. The check
unpacks ProjectZKM/zkm-fleet at `479bc4b96d8ff646265ea874faf026bc45c6baa0`,
regenerates both Lean modules in a temporary directory, compares them with the
committed output and audits nine theorems against the project axiom list.

## Candidate selection

The Rust extractor uses `syn` on `crates/fleet-scheduler/src/preemption.rs`.
It translates the initializers of `plan::eligible` (22–31) and
`choose_victims::pool` (258–267), plus `takeable` (200–204).
`eligible_iff` characterizes global membership by the input list, namespace
equality, strict priority, the preemptible flag and the elapsed time check when
a start time is present. `pool_iff` adds node affinity and exclusion of previously
selected job IDs. For any permutation of that pool, `picked_safe` proves that
every ID in any prefix has a qualifying source row.

Rust references, cloning and iteration project to values and lists. The model
embeds i32 priority into Int, represents HashSet by its membership predicate on
a list and uses Lean Float for f64 subtraction, comparison and conversion from
u64. This assumes the same binary64 behavior on both platforms. The theorem
about prefixes assumes sorting preserves the pool and ID collection follows a
prefix, as in lines 268–279. It covers individual candidate rows. A claim about
all rows of a multi-node job requires coherent job metadata. Pin validation,
choice of the best node, quota interaction, complete plan assembly and actual
eviction remain outside the proof.

## Attempt transitions

The Python AST extractor reads `bridge/fleet_bridge/jobs.py`. It translates the
normal post-attempt branch in `JobRunner._run` (373–388) and the `budgets`
fold (434–445). The projection observes directory state at the guard, records
the requested update and tracks both integer counters. It assumes ordinary
returns from external calls and ignores logging fields, exceptions and races.
`Attempt.ok` represents the upstream exit status predicate. The cause projection
distinguishes absent, preempted, out-of-memory and other causes.

* `success` and `stopped` characterize successful completion and an interrupted
  failed attempt. Neither transition enters retry.
* `retry_iff` states the precise condition and counters for another attempt,
  including preferential use of an available OOM restart. `progress` proves that
  nonnegative counters stay nonnegative and their sum falls by exactly one.
* `skip_history` proves that appending a successful or preempted attempt leaves
  both budgets unchanged. `replay` relates a live retry to recomputation from
  history when its recorded cause is distinct from preemption. Counter values
  use Int because recomputation over arbitrary histories can yield negatives.

## Evidence and assumptions

The check compares Lean evaluation with 48 calls to the extracted Rust filters
on projected records, 72 one-attempt calls to the upstream Python runner with
mock process and directory effects, and 144 upstream budget folds. Two separate
AST changes admit equal priority and invert the success test. Each must change
the corresponding Lean definition and fail its designated theorem.
The extractors, adapters and native comparisons provide correspondence
evidence. The kernel proofs concern the generated definitions. They assume the
indicated entry state and do not verify either language implementation.
