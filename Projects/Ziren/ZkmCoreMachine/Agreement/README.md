# The two exports of a chip

The [row theorems](../README.md) start from the relations that the Picus extractor writes.
The recursive and the native verifier evaluate the
[symbolic constraints](../../../../TRUST.md#chips-of-the-core-and-wrap-machines) and the lookups
of the same chips, which two other drivers print. This component proves for each chip that the
second export implies the first one. For the module `AddSub_is_add` it is

```lean
theorem link {p m v : Nat → F} (h : Row InByteTable AddSub.chip p m v)
    (h_is_add : m 4 = 1) (h_is_sub : m 5 = 0) : constraints (witness p m v)
```

where `p`, `m` and `v` are the preprocessed columns, the main columns and the public values,
`constraints` is the relation of the extracted file, unchanged, and `witness` puts each main
column in its place.

| Part | Content |
|---|---|
| [Checker](Checker) | The syntax of a relation, its comparison with the exported tables and the proof that the comparison is sound. Built by Lake and exported in [Claims/Agreement.lean](../../../../Claims/Agreement.lean). |
| [Table.lean](Table.lean) | The facts about the [extracted Byte table](../Lookup/README.md) that the extractor uses, and the Byte premise of a row from a balanced Byte bus. |
| [Reify.lean](Reify.lean) | Reads the syntax of an extracted definition. Each file proves by reduction that it means the definition. |
| [lookups.rs](src/lookups.rs) | Prints the lookups of every chip in the affine form that the lookup argument evaluates, and the selector columns. |
| [terms.py](terms.py), [reasons.py](reasons.py), [quiet.py](quiet.py), [writer.py](writer.py) | Parse the exports, search the hints and write the Lean file of each chip. Not trusted. |
| [pins.json](pins.json) | The digest of the lookups of each chip and the number of conjuncts by reason. |

## Reproduction

```sh
make check-vm-agreement
make check-vm-agreement-all
make check-vm-agreement-negative
```

The first target is part of `make check` and covers the instruction, system call and memory
chips. The second one covers all 69 chips with constraints and, like the third, is part of
`make check-all`. It audits 562 theorems on the 163 modules and 483 on the messages, and takes
about an hour of processor time and up to 7 GB for each worker. Each run regenerates both exports from the pinned Ziren archive, compares
the relations with the digests of the [readable forms](../Forms/inventory.json), the
constraint tables with those of the [folder check](../../ZkmRecursionCore/Generated/Folders.json)
and the lookups with [pins.json](pins.json), and audits every theorem. Use `--write` when
reviewing an update. The third target requires the kernel to reject changes of each export, of
the hints and of the messages.

## Theorems

| Theorem | Statement |
|---|---|
| `link`, one for each module | A row that satisfies the exported chip satisfies the extracted relation. |
| `quiet`, one for each chip with selectors | A row that is not real takes part in no lookup: every multiplicity is zero by the constraints. Not real means `is_real` zero, or all selectors zero in a chip without that column. For CloClz the reason is a range argument and has a [proof by hand](CloClz.lean). |
| `cases`, one for each chip with selectors except ShaCompress | The constraints leave only these values for the selector columns: those of a `quiet` row or of one of the modules. |
| `inputs_link`, `outputs_link` | The ports of the module are the named entries of the exported messages, times their multiplicity, or columns. |
| `<definition>_link` | The tuples that the [step](../Step/README.md), [system call](../Syscall/README.md), [receiver](../Receivers/README.md) and [precompile](../Precompile/README.md) theorems read on the Program, State, Memory, Syscall, SyscallHalves, SyscallResult and CommitChain buses are all messages of the exported chip on that bus, with their multiplicities. Messages whose multiplicity is zero in the module are left out, and `Relation.idle` states that they are zero. |
| `add_row` ([Addition.lean](Addition.lean)) | An ADD row of the exported AddSub chip writes the wrapping sum of the words it reads, unless the destination is register zero. It composes `link` with the [AddSub](../AddSub/README.md) theorem and shows how the other row theorems use the comparison. |
| [`extracted_relation`](../../../../Claims/Agreement.lean) | The general form of `link` for any relation and chip that pass the check. |

## How a conjunct is justified

The check compares the relation with the packed table of the constraints, entry by entry, and
with the affine forms of the lookups as polynomials. Every conjunct needs one of these reasons.

| Conjuncts | Reason |
|---:|---|
| 44,178 | It is an exported constraint after the selector columns have their values. |
| 9,589 | It defines a variable that the extractor added, for a large subterm or a port. The witness gives the variable this value. |
| 80 | It is such a definition for the split of a byte, and an identity. |
| 30,766 | It follows from a Byte lookup of the row, as a bound, a bit, a comparison or the table itself. 768 of them are ranges whose width a row selects by flags. |
| 9,097 | It bounds a value word that the row consumes on the Memory bus. |
| 16 | It bounds an argument half of a SyscallResult message. |

The extractor multiplies a lookup by its multiplicity. This is right only for a multiplicity
of zero or one, which the check derives from the constraints by an explicit polynomial
identity. In the chips with a register-zero flag it also uses that the flag of the Program
tuple is zero or one.

## Premises and scope

- `Row` has one premise on the constraints and four on the buses of the shard: an active Byte
  lookup is in the table, the words that an active Memory access consumes hold bytes, the
  argument halves of an active SyscallResult message are below 2^16, and the last three values
  of an active Program tuple are zero or one. `byte_premise` gives the first one for a balanced
  Byte bus. The others are facts of the memory argument, of the sender of the message and of
  the Program table. They are not derived here.
- `link` concerns a row whose selector and `is_real` columns have the values of the module.
  `cases` and `quiet` show that every other row takes part in no lookup. ShaCompress has no
  `cases`, because its selectors are products of other columns, which the case analysis does
  not read. `quiet`, `cases` and the comparison of the `top` module need the constraints only.
  MemoryLocal, MemoryImage and MemoryProgram have no selector, and their `link` covers every
  row.
- Three modules come from drivers of other components that call the library of the extractor:
  the CLO half of CloClz and the subtraction rows of the two base field chips.
- Only the direction from the exported chip to the relation is proved.
- No chip reads the next row: the driver of the constraint tables stops at such a column, and
  an affine form of a lookup cannot name one. The public values are the input `v` of both
  exports.
- The Keccak layer relation that the KeccakSponge determinism statements assume is not a
  constraint of the chip. It is removed from the staged file and remains a premise there.
- The theorems rest on the two drivers that print the constraint tables and the lookups. That
  the prover commits to these columns, and that an accepted proof gives rows on which the
  constraints vanish and buses that balance, is the subject of the
  [verifier claims](../../../../Claims/Conformance.lean).
- Byte, Program and Range have no constraints and no module.
