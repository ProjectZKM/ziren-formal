# The remaining determinism and selector claims

## Claims

The [first batch](current.md) proves 102 of the 131 determinism statements of
the pinned machine and the [selector audit](transfer.md) proves 23 of the 29
selector statements. This batch proves the other 29 and 6. They belong to 14
chips that have no archived proof of the same statement. Every statement,
relation and port list is the one Picus extracts from Ziren at `72bd054c`.

A determinism claim takes two rows of one module that satisfy the generated
AIR and agree on their inputs and assumed values. It concludes that their
output lists are equal. A selector claim takes one row and concludes that each
selector is a bit and that at most one is set.

| Chip | Determinism | Selector | Premises beyond the AIR and equal inputs |
|---|---:|---:|---|
| KeccakSponge | 6 | 1 | Determinism assumes the layer relation on both rows |
| MemoryImage | 1 | | None |
| MemoryProgram | 1 | | None |
| ShaCompressControl | 1 | | Both rows have the same 32 initial-state bytes |
| ShaExtendControl | 1 | | None |
| U256AddSub | 2 | 1 | None |
| U256Bitwise | 4 | 1 | AND, OR and XOR assume that the byte helper is a function. The table form below removes this premise |
| U256Compare | 6 | 1 | None |
| U256Copy | 1 | | None |
| U256RevCopy | 1 | | None |
| U256Set | 1 | | None |
| U256Shl | 1 | 1 | None |
| U256Shr | 2 | 1 | None |
| U256Swap | 1 | | None |

The [receipt](second.json) lists the premises, axioms and hashes of each claim.
All proofs depend on exactly `propext`, `Classical.choice` and `Quot.sound`.

## What the claims leave open

- The six KeccakSponge claims assume `Keccak.layerRel` for both rows. It states
  that the 100 output limbs are four rounds of the layer maps applied to the
  state bits. The AIR of the chip does not constrain those limbs. Ziren proves
  the relation by sumchecks outside the AIR, and the
  [upstream claims](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/fv/lean4/CLAIMS.md)
  say that their soundness is not machine-checked. It is not proved here either.
- In ShaCompressControl and ShaExtendControl every output column is also an
  input or an assumed column. The claims hold for any constraints. The
  `computed` field of the receipt counts the other output columns, and it is
  zero for these two. Upstream reports the same limit for both chips. The
  initial state is bound to memory by the first eight ShaCompress rows, which
  is an argument about two chips.
- Uniqueness of the outputs says nothing about their value, about the existence
  of a satisfying row or about the balance of the buses. Picus is trusted for
  the constraints, the ports and the selector specialization.

## Proofs

For 32 claims the batch keeps the generated proof. It changes each admitting
alternative to a failure, as the first batch does. The upstream `picus_det`
tactic can still admit a goal by itself. The build log and the axiom audit
expose that, and the run fails. No claim needs the splitter.

The generated proofs of the three U256 shift claims take 24 to 57 MB of source.
We did not run them. [shift.py](shift.py) writes a proof of the same statement
over the lemmas in [ShiftRow.lean](ShiftRow.lean). A shift amount below 256
determines the one-hot byte and bit selectors, and these determine the split of
every operand byte. For a larger amount the byte selector is zero. The split is
then free, but the result does not depend on it. The script only selects
conjuncts of the generated relation. Lean checks the proof.

## Byte helpers as tables

Picus leaves the AND, OR, XOR, NOR and shift-with-carry lookups opaque, so 32
claims of the first batch and three of this one assume that they are functions.
[ByteTables.lean](ByteTables.lean) defines each helper as membership in the
Byte table that the [Lookup](../../Lookup/README.md) component extracts from
the Rust source, as the [ALU proofs](../../Alu/README.md) do for four of them.
It proves that each relation is a function. With these definitions the claim
holds without the helper premise.

- The three U256Bitwise claims are replayed in both forms. The table form is
  the theorem `deterministic_table`, listed under `table` in the receipt.
- [tables.py](tables.py) replays the first-batch claims over the table and
  removes the premise from all 32. The [table receipt](tables.json) binds
  each of these to the relation and port hashes of the first receipt. The first
  receipt and its count stay as they are.

The table form trusts that the opaque Picus call stands for the byte message
`(operation, a, carry, b, c)`. A lookup with multiplicity zero reads the table
at `(0, 0)`, following Picus. Membership of an active message assumes a sound
lookup argument.

## Reproduction

```sh
make check-vm-second
make check-vm-tables
```

Both targets are part of `make check-all` and need the
[machine prerequisites](../../README.md#reproduction). `SECOND_WORKERS` sets the
number of Lean processes, three by default.

On a shared 16-core host each KeccakSponge determinism proof took 5 to 12
minutes and 10 GB. Every other claim of the batch took under three minutes and
8 GB. The table check is much longer. It splits MiscInstrs INS into 276
parts and MemoryUnaligned LWL and LWR into 34 and 33. MiscInstrs
EXT took 25 minutes and 16 GB there. A process that exceeds
`--timeout` fails the run. KeccakSpongeControl and the ShaCompress compression
claim split into 774 and 91 parts. The last theorem of each split did not fit
in 16 GB, so the table check needs a host with more memory. There the two took
36 and 16 minutes. `--only` replays the named modules without comparing the
receipt.

```sh
lake env python3 Projects/Ziren/ZkmCoreMachine/Legacy/Batch/tables.py \
  --workers 8 --timeout 14400 --only KeccakSpongeControl ShaCompress_is_compression
```

An interrupted run can continue with `--resume RUN`. The checker prepares every
input again, drops an object whose input changed and audits the others in a
fresh process. Like the first batch, it trusts the objects in its own run directory.

Pass `--stage /path/to/derived` to reuse generated source, whose digest is
checked. Pass `--only` with module names for a partial run, which never touches
the receipt. Use `--record` to write a receipt for review.

## Checks

1. [second.py](second.py) authenticates the archive, regenerates the Picus
   output and checks its digest. The pinned statement scanner compares the
   constraints, columns, ports, premises, binders and conclusion of each claim
   between the base extraction, the generated proof and the Lean input.
2. A fresh Lean process imports each compiled proof and prints its axioms. An
   admission, a missing or repeated audit, a timeout or another axiom fails the run.
3. [second_test.py](second_test.py) requires the two receipts and the selector
   audit to name 131 and 29 distinct statements. It rejects changed receipts and
   proof inputs.
4. [second_controls.py](second_controls.py) makes 18 edits to relations, ports,
   premises and conclusions and requires the scanner to notice each one. It then
   weakens four proofs and requires an error or an admission from Lean. One
   removes a constraint of MemoryImage, one an assumed column of
   ShaCompressControl, one the result column of the byte table and one the range
   of the shifted high parts.
