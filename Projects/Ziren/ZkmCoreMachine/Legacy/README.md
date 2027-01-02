# Legacy proof migration

The [inventory](INVENTORY.md) compares the [Ziren proof archive](https://zkm-toolchain.s3.amazonaws.com/fv/ziren-fv-lean-20261001b.tar.gz)
at `f20eafb2` with [Ziren at the repository pin](https://github.com/ProjectZKM/Ziren/tree/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/fv/picus).
The hand-written Lean library, snippets and scanner come from the [vendored copy](../ZirenDet/README.md).
The [input checker](archive.py) verifies the archive digest and base revision before extracting any recipes.
The comparison uses the vendored statement scanner to group changes in AIR constraints, port origins,
assumptions and theorem statements. The checked fingerprints are in [pins.json](pins.json).

| Source | Chips | Determinism statements | Selector statements | Opaque helpers |
|---|---:|---:|---:|---:|
| Archive | 62 | 104 | 23 | 26 |
| Pinned Ziren | 72 | 131 | 29 | 27 |

These are statement counts. The [Lean replay](Reuse/README.md) covers AddSubImm, BitwiseImm and ShiftLeftImm.
It checks the historical and current files independently under Lean 4.37, then tests two selector proofs on
the current relations. A failed axiom audit rejects a transfer even when Lean exits successfully.
The checks establish conditional row properties. Cross-table consistency and trace existence remain separate obligations.

The ShaCompress `top` module of the Picus extraction has no lookup conditions, and no claim here uses it as an exact model of the chip.
The [complete row check](../Trace/FULL.md) closes that gap for the tested rows. It is a test, not a proof.

The [selector audit](Batch/transfer.md) proves all 23 current selector statements with
historical counterparts. It checks 17 transferred proofs and six current Picus proofs.
Each of the six corresponding archived proofs must be rejected for depending on `sorryAx`.

## Reproduction

Run `make check-vm-selectors` for the 23 selector proofs and six negative controls in `make check-all`.

Run `make check-vm-legacy` to extract base relations, compare fingerprints and audit the three files per revision.
This target is part of `make check-vm`. The archive is cached under `.work/legacy`.

Run `make check-vm-legacy-full` for the same checks with complete script regeneration.
The full run reconstructs the archived division reference, checks its digest, and drops only the retired
Keccak recipe in a temporary copy following the vendored
[snippet guide](../ZirenDet/lean4/snippets/README.md).
It compares all 72 regenerated interfaces with the base extraction. Regeneration alone establishes no additional theorem.
`make check-all` uses this mode.

The [second batch](Batch/second.md) proves the 29 determinism and six selector statements that have no
historical counterpart. Run `make check-vm-second`. Together the three checks cover all 131 determinism and
29 selector statements of the pinned machine under the premises recorded for each claim.
Run `make check-vm-tables` to remove the byte helper premises from the 32 first-batch claims that have them.
It reads each helper from the extracted table.

## Determinism replay

Run `make check-vm-determinism` for the 102 deterministic output claims shared by the 55 chips
in the [migration plan](Batch/replay.md). This target is part of `make check-all`. It checks
the pinned AIR, ports and statements, builds the generated proofs and imports each result in
a fresh Lean process for axiom inspection. It then checks the selected historical proofs
independently in those same contexts. Each statement counts once.
The [mutation checks](Batch/split_test.py) require the interface checker to reject
12 edits to the split Keccak relation, including a stronger premise, a weaker
conclusion, an added axiom and a duplicate statement.

The [current receipt](Batch/current.json) records the hypotheses, interface hashes and
axioms per statement. A helper premise remains an obligation even if its use introduces
no extra Lean axioms. The [transfer plan](Batch/replay.json) fixes the proof chosen for each
statement. Failure of a selected transfer fails the run.

The batch writes a fresh directory under `.work/current-dets`. Increase
`DETERMINISM_WORKERS` only when memory permits. A single large chip can require tens
of GiB. `DETERMINISM_TIMEOUT` sets the compilation timeout in seconds for each
current proof or split module (default 7200). The last successful current run is recorded in `.work/current-dets/verified.path`.

The current proof scheduler admits a module only after its dependencies finish.
`DETERMINISM_CPUS` selects a contiguous Linux CPU range. `DETERMINISM_SLOTS`
names a file containing an integer between one and `DETERMINISM_WORKERS`.
Replace the file atomically to change the limit on new submissions. Work already
in progress continues. `DETERMINISM_RESERVE_GIB` pauses dispatch below the
Linux `MemAvailable` threshold. The check fails if memory remains below that
threshold with no replay workers running. These controls do not change the
proof inventory or its axiom policy.
