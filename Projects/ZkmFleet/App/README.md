# Container App deployment and scaling

The model covers controller decisions for `SetApp` results and scale requests in [zkm-fleet at 479bc4b](https://github.com/ProjectZKM/zkm-fleet/tree/479bc4b96d8ff646265ea874faf026bc45c6baa0). It tracks the namespace reservation and the controller's estimate of worker capacity separately.

## Decision boundaries

| Controller path | Property checked in Lean |
|---|---|
| [Process a result](https://github.com/ProjectZKM/zkm-fleet/blob/479bc4b96d8ff646265ea874faf026bc45c6baa0/crates/fleet-scheduler/src/workloads.rs#L1353-L1436) | The container stop release requires the command's worker, a previously unfinished command, no error and a positive cleanup result. The same observation clears the recorded stop gate once the command is marked done. A replay of a completed command does not release again. |
| [Drain and update](https://github.com/ProjectZKM/zkm-fleet/blob/479bc4b96d8ff646265ea874faf026bc45c6baa0/crates/fleet-scheduler/src/workloads_scale.rs#L742-L838) | On the first decision, bypassing a stop requires a disabled intent and a fresh disabled, cleaned entry. With a recorded stop, advancement needs successful cleanup and confirmation that the node wrote the named entry. A previously recorded update is a separate recovery case. |
| [Admit a scale start](https://github.com/ProjectZKM/zkm-fleet/blob/479bc4b96d8ff646265ea874faf026bc45c6baa0/crates/fleet-scheduler/src/workloads.rs#L1691-L1811) | A container start must belong to the current scale, stay within the replica limit, remain on the selected worker, pass the room check and obtain a successful reservation. |
| [Estimate capacity](https://github.com/ProjectZKM/zkm-fleet/blob/479bc4b96d8ff646265ea874faf026bc45c6baa0/crates/fleet-scheduler/src/workloads.rs#L1489-L1519) | After admission, an open start on that worker enters the pending charge filter and leaves the waiting filter. Capacity uses reported free resources less pending jobs, starts and pod claims. |
| [Finish a change](https://github.com/ProjectZKM/zkm-fleet/blob/479bc4b96d8ff646265ea874faf026bc45c6baa0/crates/fleet-scheduler/src/workloads_scale.rs#L854-L933) | Completion requires a fresh report and one entry with matching name, resources and disabled status. A disabled target needs cleanup. An enabled target needs readiness or native allocation. A timeout alone cannot complete the change. |

The room check has two alternatives. An enabled entry already matching the requested name and resources may satisfy it through readiness or native allocation. Otherwise the worker must be ready, outside draining, at most 30 seconds old and have sufficient estimated capacity. The matching-entry branch has no independent age test here. The stop bypass and completion checks require reports strictly younger than 30 seconds.

## Evidence and limits

[The extractor](src/main.rs) parses Rust syntax with `syn`, follows nested guards and early exits, and checks the reservation arguments, deployment key construction and [command result readers](https://github.com/ProjectZKM/zkm-fleet/blob/479bc4b96d8ff646265ea874faf026bc45c6baa0/crates/fleet-proto/src/workload.rs#L1013-L1077). [Extraction.lean](Extraction.lean) records the resulting Boolean conditions and list quantifier. A test strengthens the Rust room disjunction to a conjunction and requires the independent admission specification to fail.

[Proofs.lean](Proofs.lean) treats each `Facts` value as the observations at one decision. The command's optional disabled bit distinguishes an explicit start from a missing setting. The release proof starts with a known command after report validation. The finite trace proof uses `Lib.Lease` and the effect of successfully persisting one result on its addressed namespace and serialized deployment key. It excludes account changes from other mechanisms, including explicit app removal, adoption and new admissions.

Source correspondence relies on the selected Rust blocks, their operation lock, command identity, valid observations, and successful storage and helper calls. Replica counts, prior placement, matching running entries, floating-point fit, runtime reports, quota outcomes and persistence remain external to the guard proofs. The claims describe controller accounting. Physical cleanup, crash atomicity across records, scheduler progress and the full deployment lifecycle remain open.

## Reproduction

From the repository root run

```sh
python3 Projects/ZkmFleet/App/check.py
python3 Projects/ZkmFleet/App/native.py
```

The first command regenerates the projection from the archive pinned in `sources.json`, checks nine Lean theorems and audits their axioms. The second runs eight original scheduler tests, covering placement, restart, release, capacity waiting, failed starts, retry, configuration writes and stale starts. It uses temporary state directories and two Cargo build jobs.
