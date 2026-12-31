# Immediate, shift, count, move, branch, product and division rows

This target proves that the rows of twelve further integer chips of the
[pinned core machine](https://github.com/ProjectZKM/Ziren/tree/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/core/machine/src)
write the MIPS result, and that such a row exists for every operand. It extends
[Alu](../Alu/README.md) and [AddSub](../AddSub/README.md).

## Reproduction

Run these targets with the [VM prerequisites](../README.md#reproduction).

```sh
make check-vm-integer
make check-vm-integer-negative
```

The first target is part of `make check-vm`. [check.py](check.py) verifies the Ziren
archive, runs the pinned Picus extractor and compares the SHA-256 digest of each output. It
then compiles the proofs and audits all 275 public theorems. The
[driver](src/driver.rs) is compiled into the temporary copy of the extractor as an example. It
lowers the CLO half of CloClz, for which the extractor has no selector, and prints the Program
and Byte sends that the Rust lookup builder records. [sends.py](sends.py) renders the sends in
[Extraction.lean](Extraction.lean) and writes one membership proof per row relation in
[Lookups.lean](Lookups.lean). The check regenerates and compares both files. Use `--write` when
reviewing an update.

The second target is part of `make check-all`. [negative.py](negative.py) changes the Rust AIR
at fifteen sites, reruns the extractor for each and requires the named theorem to fail. It then
alters ten claims and requires the first error in the altered theorem.

## Coverage

Each instruction below has a correctness theorem `*_computes_alu` or `*_computes` for every
satisfying row and an existence theorem `*_exists`.

| Chip | Instructions | Module |
|---|---|---|
| AddSubImm | ADD and SUB with an immediate, which covers ADDI, ADDIU and LUI | [Immediate](Immediate.lean) |
| BitwiseImm | ANDI, ORI, XORI | [Immediate](Immediate.lean) |
| LtImm | SLTI, SLTIU | [Immediate](Immediate.lean) |
| ShiftLeftImm | SLL | [ShiftLeftImm](ShiftLeftImm.lean) |
| ShiftRight, ShiftRightImm | SRL, SRA and ROR by a register or an immediate | [ShiftRight](ShiftRight.lean), [ShiftRightExistence](ShiftRightExistence.lean) |
| CloClz | CLZ, CLO | [CloClz](CloClz.lean) |
| MovCond | MOVN, MOVZ, WSBH | [MovCond](MovCond.lean) |
| Branch | BEQ, BNE, BLTZ, BGEZ, BLEZ, BGTZ | [Branch](Branch.lean) |
| Mul | MUL, MULT, MULTU | [Mul](Mul.lean) |
| DivRem | DIV, DIVU, MOD, MODU | [DivRem](DivRem.lean) |
| MiscInstrs | SEB and SEH, TEQ, MADD, MADDU, MSUB, MSUBU | [Misc](Misc.lean) |
| MiscInstrs | EXT, INS | [BitField](BitField.lean), [BitFieldExistence](BitFieldExistence.lean) |

Every result is zero when `op_a_0` is nonzero. Writes to HI are not gated by that flag.

## Conventions

[Semantics](Semantics.lean) relates the results to the
[pinned executable ISA](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/fv/lean4/ZirenDet/Spec/Isa.lean#L308-L395)
and to integer arithmetic. We compared each instruction with
[executor.rs](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/core/executor/src/executor.rs#L2142-L2616)
by reading. The check pins the digests of the fourteen functions involved.

- **Division by zero.** The executor returns `ExceptionOrTrap`. The AIR agrees: every
  satisfying DivRem row has a nonzero divisor, and every nonzero divisor has a row. The ISA model
  gives the unreachable quotient zero.
- **Signed overflow.** The least word divided by minus one gives itself with remainder zero, as
  `wrapping_div` and `wrapping_rem` do. The quotient otherwise truncates toward zero and the
  remainder takes the sign of the dividend.
- **MOD and MODU** are the Release 6 encodings that the executor
  [decodes](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/core/executor/src/instruction.rs#L353-L366).
  The ISA model has no such instruction and decodes these words as DIV and DIVU. The theorems
  state the remainder directly.
- **Shift amounts** are the low five bits of the operand. A ShiftLeftImm row accepts only
  immediates below 32. A ShiftRightImm row also accepts larger bytes, which the decoder never
  produces, and masks them like the executor.
- **Branches** receive the address of the delay slot and add the byte offset to it modulo 2³².
  The row requires both addresses below the KoalaBear modulus and a nonzero target. The executor
  rejects a zero target too. The fall-through address is computed in the field. It equals the
  32-bit sum unless the delay slot is one of the last four values below the modulus. Those are
  unaligned or lie beyond the guest memory.
- **EXT and INS** rows exist exactly for the fields that the executor accepts, namely
  `msbd + lsb < 32` and `lsb ≤ msb < 32`.
- **TEQ** rows exist exactly for unequal operands. Equal operands trap.
- **SEB and SEH** are one opcode with the immediate 0 or 1. The row reads only the low limb of
  the immediate. The executor treats every positive immediate as SEH. The two agree on the
  decoded immediates, which is a premise of the theorem.
- **MUL** leaves HI unchanged. Its access to HI has multiplicity zero.

## Instruction selection and lookups

| Theorems | Statement |
|---|---|
| `*_fetch` ([Source](Source.lean)) | The Program send of each row carries the ISA opcode number, the operand ports, the register-zero flag and the immediate flags. |
| `*_selectors` ([Source](Source.lean)) | At most one selector of a chip is active. A CloClz row is padding, CLO or CLZ. |
| `*_lookups` ([Lookups](Lookups.lean)) | Every byte send with multiplicity one of a satisfying row belongs to the extracted table. |
| `*_table` ([Table](Table.lean), [Shift](Shift.lean)) | For each lookup shape, table membership is equivalent to the arithmetic facts that Picus states for it. |

The remaining public theorems are supporting lemmas. [Shift](Shift.lean) treats the byte and bit
stages of the right shift that ShiftRight, CloClz and MiscInstrs share.
[Mul](Mul.lean) contains the 64-bit product used by DivRem and MiscInstrs.

## Premises and scope

- Picus is trusted to specialize the AIR to one selector, to identify the ports and to translate
  the Rust constraints. The digest check covers its output only. The equivalence of the lookup
  summaries is proved per shape. That Picus attaches the right summary to each lookup of a row is
  trusted. `*_lookups` checks the direction from the summaries to the table.
- [The memory interface](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/fv/picus/src/picus_builder.rs#L648-L658)
  adds byte bounds on register reads. `register_words` in [Lookup](../Lookup/README.md) derives
  such bounds for a balanced register history.
- Program fetch supplies the immediate as four bytes. The arithmetic, comparison, branch, EXT and
  INS theorems take this as a hypothesis. The bitwise theorems obtain it from the table.
- MovCond and MiscInstrs keep the immediate flags as columns. Their theorems assume the flags of
  the decoded instruction.
- The BLEZ and BGTZ theorems assume that the second operand is zero. The decoder names register
  zero, and the register history must supply its value.
- `op_a_0` must equal the test of the destination index. Register indices, the matching of the
  buses and the soundness of the lookup argument are machine obligations.
- The existence theorems fix the clock, the register indices and the previous timestamps. Branch
  existence assumes a canonical delay slot and a canonical nonzero target. The theorems do not
  show that the trace generator produces the row or that a complete trace balances its buses.
- MiscInstrs rows have more than 400 columns. Lean compiles constructors with at most 255 fields,
  so the staged relation distributes the columns over several parent structures. Field names and
  constraints stay unchanged.
