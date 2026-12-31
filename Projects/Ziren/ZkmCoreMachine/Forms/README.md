# Readable chip constraints

The Picus extractor writes each chip module as one structure of variables `v0..vn`
and one conjunction of constraints. This component adds a second form of every
module, in the layout of [openvm-fv](https://github.com/openvm-org/openvm-fv):

| Form | Location | Content |
|---|---|---|
| Raw | staged as `ZirenDet.Chips.<Chip>`, pinned by SHA-256 in [inventory.json](inventory.json) | The declarations the extractor writes, without its generated proofs. |
| Readable | [Constraints/](Constraints) | A structure with the Rust column names and a `Constraints` predicate grouped by the Rust statement that produced each constraint. |
| Link | [Link/](Link) | `toRaw`, the theorem `link` and the port equations of every module. |

For every module the link is the kernel-checked theorem

```lean
theorem link (row : LtCols) (aux : Aux) :
    ZirenDet.Chips.Lt.Lt_is_sltu.constraints (toRaw row aux) ↔ Constraints row aux
```

`toRaw_surjective` states that every raw witness is the image of a named row. A
theorem on either form therefore transfers to the other.

## Reproduction

Run these targets with the [VM prerequisites](../README.md#reproduction) and `patch`.

```sh
make check-vm-forms
make check-vm-forms-all
```

The first target is part of `make check-vm`. [check.py](check.py) applies
[picus.patch](picus.patch) to a temporary copy of the pinned Ziren archive, runs the
extractor on all 72 chips and compares the SHA-256 digest of each Lean file with
[inventory.json](inventory.json). It regenerates both forms of every chip and compares
them byte for byte with the committed files. It then compiles the raw declarations,
the readable form and the link of AddSub, Bitwise, Lt and ShiftLeft, audits their
link theorems, and audits the [theorems on the readable form](#theorems) against the
staged hand proofs. Use `--write` when reviewing an update.

The second target is part of `make check-all`. It also runs the unpatched extractor
and requires the same 72 digests, and it compiles and audits the link of every chip.

## Column names

The extractor numbers main column `i` as variable `i` and reports the top-level
fields of the column struct with their column ranges. The patch writes that table to
a sidecar file. [layout.py](layout.py) finds the Rust struct with these fields in the
pinned source and expands each field through the `#[repr(C)]` structs, arrays and
type aliases it is made of. It keeps an expansion only when its width equals the range
the extractor reports. Otherwise the field stays a flat array over that range. An
array becomes a function on `Fin n`, a single-field tuple struct such as `Word` is
its content, and a nested struct becomes a Lean structure of the same name.

| Chips | Column names |
|---:|---|
| 43 | Every field resolved to its Rust components. |
| 24 | At least one field kept flat: 21 curve, field and big-integer precompiles with type-level array lengths, one union, one constant with two definitions and one computed length. Only SysLinux among them has linked modules. |
| 5 | No annotated column struct. The row is one array. |

Variables that are not main columns go to the `Aux` structure of the module. A
variable bound to a port is named after the port, such as `state_send_1`.

## Groups

The patch records the Rust call chain of every `assert_zero`, `send` and `receive`
and the statement each emitted constraint was lowered from. The generator groups a
module by that record:

| Group | Constraints |
|---|---|
| `selectors` | Booleanity of a selector column or of `is_real`. |
| `eval` | Assertions made directly in the chip's `eval`. |
| a function name such as `eval_r_type_frame` or `add_operation_eval` | Assertions made inside a gadget, one group for each call site in `eval`. |
| `byte_send`, `memory_send`, `state_receive` and similar | Range facts and port equations the extractor derives from the interactions on one bus. |
| `reified` | Definitions of the variables that name a large subterm. |

Every constraint carries the Rust source line it comes from as a comment. A group of
more than 32 constraints is split into parts `name__0`, `name__1`. The named ports of
the raw module are restated on the named columns, with an equation to the raw port.

## Theorems

| Theorems | Statement |
|---|---|
| `add_computes_alu`, `sub_computes_alu`, `add_zero_write`, `sub_zero_write`, `add_exists`, `sub_exists` ([AddSub](AddSub.lean)) | The [AddSub](../AddSub/README.md) theorems of the same names for a named row. |
| `slt`, `sltu`, `and`, `or`, `xor`, `nor`, `sll` with `_computes_alu` and `_exists` ([Alu](Alu.lean)) | The [ALU](../Alu/README.md) theorems of the same names for a named row. |
| `sltu_computes_alu_readable` ([Sltu](Sltu.lean)) | The SLTU result, proved on the readable form without the raw theorem. |
| `sltu_computes_alu_raw` | The raw SLTU statement, derived from the readable proof. |

The first two rows follow from the existing theorems through `link` and
`toRaw_surjective`. The existing statements are unchanged.

## Coverage

The extractor writes 160 modules with constraints for 69 chips. Byte, Program
and Range have only an abstract table relation.

| Modules | Chips | Raw constraints | Result |
|---:|---:|---:|---|
| 112 | 42 | 13,162 | `link` and `toRaw_surjective` proved and audited. |
| 48 | 27 | 78,820 | No form. The raw witness has 301 to 3,501 variables and Lean 4.35 rejects a structure with more than 255 compiled fields, so the raw module itself does not elaborate. [inventory.json](inventory.json) lists them under `skipped`. |

The limit is the constructor size, not the proof. The largest linked chip is
ShaCompress with 1,834 constraints in four modules of up to 238 variables. Its link
file checks in 27 s of wall time and 47 s of CPU time with a peak of 2.3 GiB, of which
2.0 GiB is the Mathlib import that the smallest chip also pays. The 72 link files
take 10 minutes of CPU time together. Linking the remaining modules needs an
extractor that splits the witness into nested structures or indexes it by a function.

The ported SLTU proof has 19 lines and 1,258 characters and names no raw variable.
The [raw proof](../Alu/Lt.lean) has 21 lines and 1,125 characters and names `w.v…`
30 times. Both use the lemma `compared`. The readable file repeats the ten-line
private lemma `written`.

## Premises and scope

- The raw form remains the trusted output of the pinned extractor. The link adds no
  premise: a readable statement is equivalent to its raw statement.
- [picus.patch](picus.patch) adds a call-site record to the builder and a sidecar
  writer. It changes no emitted constraint. The check compares the digests of the
  patched output with digests recorded from the unpatched extractor, four of which
  the AddSub and ALU checks pin independently, and `--pristine` reruns the unpatched
  extractor.
- Column names and comments are documentation. A wrong name would mislead a reader
  but cannot make `link` false. The name of a nested field is checked against the
  extractor only through the width of its top-level field.
- Call chains come from the debug line tables of the pinned toolchain.
- A module is a specialization at one selector. Its constraints do not mention the
  specialized columns. The `top` module keeps them.
