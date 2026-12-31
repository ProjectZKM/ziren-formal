# Legacy proof migration

The [inventory](INVENTORY.md) compares the [Ziren proof archive](https://zkm-toolchain.s3.amazonaws.com/fv/ziren-fv-lean-20261001b.tar.gz)
at `f20eafb2` with [Ziren at the repository pin](https://github.com/ProjectZKM/Ziren/tree/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/fv/lean4).
The [input checker](archive.py) verifies the archive digest and base revision before extracting any recipes.
The comparison uses the pinned statement scanner to group changes in AIR constraints, port origins,
assumptions and theorem statements. The checked fingerprints are in [pins.json](pins.json).

| Source | Chips | Determinism statements | Selector statements | Opaque helpers |
|---|---:|---:|---:|---:|
| Archive | 62 | 104 | 23 | 26 |
| Pinned Ziren | 72 | 131 | 29 | 27 |

These are statement counts. The [Lean replay](Reuse/README.md) covers AddSubImm, BitwiseImm and ShiftLeftImm.
It checks the historical and current files independently under Lean 4.35, then tests two selector proofs on
the current relations. A failed axiom audit rejects a transfer even when Lean exits successfully.
The checks establish conditional row properties. Cross-table consistency and trace existence remain separate obligations.

The [selector audit](Batch/transfer.md) proves all 23 current selector statements with
historical counterparts. The standard check uses 15 transferred proofs and eight
fresh Picus proofs. A longer run verifies two additional transfers for the same statements.

## Reproduction

Run `make check-vm-selectors` for the 23 selector proofs in `make check-all`.
Use `make check-vm-selector-retry` to repeat four expensive historical attempts.

Run `make check-vm-legacy` to extract base relations, compare fingerprints and audit the three files per revision.
This target is part of `make check-vm`. The archive is cached under `.work/legacy`.

Run `make check-vm-legacy-full` for the same checks with complete script regeneration.
The full run reconstructs the archived division reference, checks its digest, and drops only the retired
Keccak recipe in a temporary copy following the pinned
[snippet guide](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/fv/lean4/snippets/README.md).
It compares all 72 regenerated interfaces with the base extraction. Regeneration alone establishes no additional theorem.
`make check-all` uses this mode.
