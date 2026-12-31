# Batch execution leases

This model covers the batch-job part of Fleet's [durability contract](https://github.com/ProjectZKM/zkm-fleet/blob/479bc4b96d8ff646265ea874faf026bc45c6baa0/docs/reference.md#L116-L132). A trace follows one assignment of a job to a worker under one lease. Requeue under a new lease starts a new trace.

## Results

The [proofs](Proofs.lean) distinguish admission, local execution and the release of each reservation.

| Event | Result in the model |
|---|---|
| Scheduler replay | An assigned, queued job without a stop intent retains its worker, job ID and lease. The launch comparison ignores completion when worker, operation and parameters match. |
| Same-lease launch with a local record and no stop marker | A running or terminal job is acknowledged. A job with a recorded start or uncertain container absence cannot pass the replay guard. An interrupted launch can proceed to admission if it never started and the old container is confirmed absent. |
| Duplicate runner | A registered job suppresses the second runner start. |
| Connection failure or rejected heartbeat | The observed relay actions preserve both reservations. |
| Bridge cleanup | The ledger release and positive cleanup result require an inactive runner and confirmed container absence. |
| Scheduler quota release | A matching worker and lease, an existing reservation and a positive cleanup report are necessary. A job report also requires an effective terminal or preempted state. A command result requires a failed launch or successful pending stop. |

For either resource, `retain_unconfirmed` proves preservation over every finite trace lacking the corresponding confirmation. `separate_releases` shows that the node can release its local claim before the scheduler commits quota release. A failed durable release leaves quota held.

## Extraction and assumptions

The [Rust extractor](src/main.rs) parses the scheduler's [three job release sites](https://github.com/ProjectZKM/zkm-fleet/blob/479bc4b96d8ff646265ea874faf026bc45c6baa0/crates/fleet-scheduler/src/workloads.rs#L1261-L1423), [replay filter](https://github.com/ProjectZKM/zkm-fleet/blob/479bc4b96d8ff646265ea874faf026bc45c6baa0/crates/fleet-scheduler/src/workloads.rs#L1957-L1972), [command comparison](https://github.com/ProjectZKM/zkm-fleet/blob/479bc4b96d8ff646265ea874faf026bc45c6baa0/crates/fleet-scheduler/src/workloads.rs#L566-L590), [payload](https://github.com/ProjectZKM/zkm-fleet/blob/479bc4b96d8ff646265ea874faf026bc45c6baa0/crates/fleet-proto/src/workload.rs#L1096-L1105) and [node relay](https://github.com/ProjectZKM/zkm-fleet/blob/479bc4b96d8ff646265ea874faf026bc45c6baa0/crates/fleet-node/src/main.rs#L233-L335). It preserves the Boolean structure of the guards and checks the command forwarding path. Facts denote predicate values at their evaluation sites. Worker and lease matching precede any requeue. Status tests in the job release guard use the reconciled state.

The [bridge probe](bridge.py) executes the [same-lease entry checks](https://github.com/ProjectZKM/zkm-fleet/blob/479bc4b96d8ff646265ea874faf026bc45c6baa0/bridge/fleet_bridge/node.py#L396-L414), [cleanup](https://github.com/ProjectZKM/zkm-fleet/blob/479bc4b96d8ff646265ea874faf026bc45c6baa0/bridge/fleet_bridge/node.py#L325-L330) and [runner registration](https://github.com/ProjectZKM/zkm-fleet/blob/479bc4b96d8ff646265ea874faf026bc45c6baa0/bridge/fleet_bridge/jobs.py#L405-L411) over all 22 combinations of their respective Boolean inputs. It substitutes the filesystem observations, shim and ledger interfaces. The [generated module](Extraction.lean) contains the resulting finite decisions and Rust guard projection.

The correspondence between these slices and the full programs is trusted. The trace assumes successful lookups, serialized transitions for one lease, authoritative reports, correct shim observations, and a commit indicator reflecting [durable release](https://github.com/ProjectZKM/zkm-fleet/blob/479bc4b96d8ff646265ea874faf026bc45c6baa0/crates/fleet-scheduler/src/fleet.rs#L572-L609). A device claim denotes ledger ownership. The trace excludes initial reservation, failed-start rollback, claim recovery, new admissions, attempt retries, arbitrary concurrent failures and other workload types. It does not establish eventual cleanup or exactly-once container execution.

## Reproduction

From the repository root with Cargo, Python and the pinned Lean toolchain, run

```sh
lake env python3 Projects/ZkmFleet/Leases/check.py
```

The checker verifies the source archive, regenerates the model, compares it with the checked-in file and [audits](Audit.lean) all thirteen theorems. After reviewing a source update, use `--write` to refresh the model.
