# Batch quota admission

Run `lake env python3 Projects/ZkmFleet/Quota/check.py` from the repository root with Cargo,
rustc and the pinned Lean toolchain. The target compares the generated source,
compiles the proofs in a temporary directory and audits [fourteen theorems](Audit.lean).

## Admission invariant

[Policy.lean](Policy.lean) characterizes the two checks for a new or changed
allocation. Both the request itself and each projected total must fit each configured
CPU and GPU limit. An absent cap is unlimited. The comparison uses binary64
addition and the Rust tolerance of 1e-9.

- The namespace total includes every entry in the same namespace except the ID being replaced.
- The tag total additionally requires an equal optional tag. The tag cap is looked
  up under the empty key for an absent tag and defaults to unlimited if missing.
- The totals follow the iteration order observed under the allocation lock.
  Each fold starts at positive zero and adds the proposed charge last.

[Lifecycle.lean](Lifecycle.lean) links this invariant to the launch branch for a
fresh allocation ID. After worker selection, placement reaches the launch call
only on a successful preflight and an ordinary reservation. The reservation requires
the quota checks and successful storage. A failed reservation returns the job to
`waiting_quota` with no worker or quota hold.

An unchanged reservation can be replayed. Restore mode can insert a missing record
without a new quota check. For an accepted worker report the effective job state,
cleanup flag and current hold determine whether to release, retain or restore the
reservation. The report branch never requests ordinary admission.

## Extraction and evidence

The [Rust extractor](src/main.rs) uses syntax trees to obtain
[Quota::fits](https://github.com/ProjectZKM/zkm-fleet/blob/479bc4b96d8ff646265ea874faf026bc45c6baa0/crates/fleet-proto/src/models.rs#L357-L373)
and [Scheduler::allocate](https://github.com/ProjectZKM/zkm-fleet/blob/479bc4b96d8ff646265ea874faf026bc45c6baa0/crates/fleet-scheduler/src/fleet.rs#L523-L549).
It translates the filters, folds and guards. Float literals carry their binary64
bits into Lean. The [lifecycle projection](src/workload.rs) follows the result of
[reserve_job](https://github.com/ProjectZKM/zkm-fleet/blob/479bc4b96d8ff646265ea874faf026bc45c6baa0/crates/fleet-scheduler/src/fleet.rs#L551-L570),
the final [placement branch](https://github.com/ProjectZKM/zkm-fleet/blob/479bc4b96d8ff646265ea874faf026bc45c6baa0/crates/fleet-scheduler/src/workloads.rs#L1899-L1955)
and the [report quota actions](https://github.com/ProjectZKM/zkm-fleet/blob/479bc4b96d8ff646265ea874faf026bc45c6baa0/crates/fleet-scheduler/src/workloads.rs#L1316-L1345).

The [native probe](probe.rs) runs the original Rust guard and allocation statements
against an instrumented ordered map adapter. It compares 250 decisions with Lean
including fractional caps, tolerance boundaries, replay, replacement, restoration
and the three refusal codes. Separate syntax tree controls modify the tolerance and
placement's restore flag. Each change must affect extraction and invalidate the
corresponding theorem.

## Boundaries

The proof assumes valid, finite, nonnegative input charges and caps, resolved
namespace and allocation IDs, a consistent map snapshot and the synchronization
used by the scheduler. Rust syntax translation and binary64 correspondence are
trusted. The preflight decision and storage result are inputs. The lifecycle model
assumes supporting effects complete and concerns the initial launch call and
accepted report branch. Persistence rollback, crash recovery, command delivery,
subsequent changes to caps and totals recomputed in another iteration order are
outside the invariant.
