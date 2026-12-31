# Fleet resource accounting

The input is [zkm-fleet at 479bc4b9](https://github.com/ProjectZKM/zkm-fleet/tree/479bc4b96d8ff646265ea874faf026bc45c6baa0). The [manifest](../../sources.json) fixes the archive, the lockfile and the principal entry points. Scope follows the [batch durability contract](https://github.com/ProjectZKM/zkm-fleet/blob/479bc4b96d8ff646265ea874faf026bc45c6baa0/docs/reference.md#L116-L132).

## Results and roadmap

| Boundary | Current evidence | Remaining obligation |
|---|---|---|
| [GPU allocation](GPU/README.md) | The Python decision AST yields the exact ordered allocation, replacement and replay rules. [Serialized requests](Traces.lean) preserve validity and exclusive ownership. | Refine locks, file writes, device identity and the busy observation. Validate the evidence for recovery by adoption. |
| [Leases](Leases/README.md) | The Rust report and relay guards and Python bridge observations separate local device cleanup from durable quota release. Every release in a single reservation trace has a matching confirmation. | Connect the event projections to persistence and process recovery across attempts. |
| [Batch recovery](Recovery/Batch.tla) | Finite interleavings cover interrupted assignments, delayed cleanup reports, restart and competing admissions. | Refine the transitions against the durable controller and node records. |
| [Placement](Quota/README.md) | Fresh placements require namespace and tag budgets in the observed order. Accepted reports use the same effective state and held bit as the lease guard. | Connect admission and restart to a single persistent history. |
| [Policy](Policy/README.md) | Characterize eligible preemption candidates and retry budget updates. | Verify plan assembly. Compose resource accounting and conditional progress across workers. |
| [Container Apps](App/README.md) | Scale changes check placement, quota, pending starts and cleanup acknowledgements. | Extend the serial result history to all mutations of the same deployment and relate reports to physical cleanup. |

The [placement claims](../../Claims/Placement.lean) distinguish ordinary admission from restoration of an existing assignment. The [resource claims](../../Claims/Fleet.lean) use four general lemmas. [StateMachine](../../Lib/StateMachine.lean) composes labelled executions. [Transaction](../../Lib/Transaction.lean) preserves invariants under serialized partial updates. [Resource](../../Lib/Resource.lean) derives ownership uniqueness from pairwise separation. [Lease](../../Lib/Lease.lean) identifies the confirming event for a lost reservation.

## Recovery model

The TLA+ model contains two jobs, two devices, one worker and at most two attempts per job. Separate runs set the namespace capacity to one and two jobs. Each accepted job accounts for one unit. A cleanup returns the device locally. An acknowledgement carrying the current job and generation can then release quota. Old reports remain deliverable. Replays without a durable change are stuttering steps. Restart preserves durable records.

Safety constrains device ownership, quota, attempt history and stage consistency. Once stopping begins, release follows under eventual continuous connectivity and weak fairness for cleanup and acknowledgement. This is a bounded model with atomic persistence and truthful reports. It abstracts the gap between saving a queued job, recording quota and enqueueing a command. It provides no unconditional scheduling or completion guarantee.

## Reproduction

Use the [repository toolchain](../../README.md#reproduction). The source checks require Python 3.12, PyYAML and Cargo. The native suite also needs pytest, protoc and the Fleet build dependencies. The recovery suite uses Java and hash-checked TLC 1.8.0.

```sh
make proof
make check-fleet
make check-fleet-native
make check-fleet-recovery
```

The first two targets audit the public and local theorems, regenerate the models and compare Rust and Python decisions. The native target runs four upstream Python suites, eight named scheduler tests and the node tests with isolated state directories. The last target checks both finite configurations. All four targets run locally without submitting jobs to a fleet.

Use a short local `TMPDIR` such as `/tmp` for Unix sockets and subsecond directory timestamps. At the pinned revision, one bridge test expects `os.scandir` to return `job-done` before `job-live` even after recreating the directory. Python leaves this order unspecified. If the local filesystem enumerates these names differently, set `FLEET_ORDERED_TMPDIR` to a writable directory on a filesystem with the required order. The runner then collects all 123 cases, runs that case there and runs the other 122 locally. It checks both pass counts. This reproduces the upstream test under its filesystem assumptions. It gives no ordering guarantee on other filesystems.
