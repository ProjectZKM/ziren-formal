# GPU allocation in the Fleet ledger

Run `lake env python3 Projects/ZkmFleet/GPU/check.py` from the repository root. The check verifies
the pinned archive, regenerates [the allocation decisions](Generated.lean) and
audits [eight Lean theorems](Audit.lean). The Python runs use temporary ledgers
and an injected busy-device observation. They require no physical GPU.

## Scope

The [extractor](extract.py) translates the Python syntax tree of
[Ledger.claim](https://github.com/ProjectZKM/zkm-fleet/blob/479bc4b96d8ff646265ea874faf026bc45c6baa0/bridge/fleet_bridge/ledger.py#L165-L198).
It separates lookup and replay from admission inside one locked operation.
Comprehensions preserve capacity order. Set operations are represented by membership
on lists. A successful write and a replay are distinct observable decisions.

[Policy.lean](Policy.lean) proves that admission writes exactly the requested prefix
of eligible GPUs when scalar capacity and GPU count permit it. With a duplicate-free
capacity, each written GPU is configured, absent from the observed busy set and
held by no other holder. The returned record has the requested length and no duplicates.

- A matching CPU, GPU count, memory and disk request replays the complete old record.
  A changed busy observation does not reassign these devices.
- A different request requires `replace=True`. Admission then excludes the old
  record of this holder from resource accounting and checks the busy observation.
- [Ledger.adopt](https://github.com/ProjectZKM/zkm-fleet/blob/479bc4b96d8ff646265ea874faf026bc45c6baa0/bridge/fleet_bridge/ledger.py#L200-L210)
  records an already running workload or returns its existing record. This recovery
  path is tested separately and carries no fresh admission guarantee.

[Invariant.lean](Invariant.lean) proves preservation of the ledger invariant under
a successful write. The invariant requires distinct configured devices, distinct
holders, and disjoint, duplicate-free assignments within capacity. A subsequent bind
of the same share returns the same record even if busy devices or scalar availability change.

## Assumptions and checks

The [model](Model.lean) assumes serialized operations, consistent reads, successful
atomic replacement by holder, nonnegative resource requests and stable device naming.
CPU values have equality-preserving labels. The non-GPU shortage calculation is a
Boolean input. Translation of this Python subset, pure diagnostic expressions, file
identity, lock implementation and telemetry remain trusted. The busy set represents
the observation at allocation time. The results do not cover unobserved activity,
later device use, process launch or cluster scheduling.

The differential check uses the original file-backed Python ledger and compares
132 decisions with Lean by kernel reduction. It exercises admission, replay,
conflicting shares, replacement and shortages. A formatting round trip preserves
the extraction. Changing the busy-device membership test in a temporary syntax
tree changes the generated decision and causes the admission proof to fail.
