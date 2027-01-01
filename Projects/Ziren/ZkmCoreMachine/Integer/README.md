# Immediate, shift, count, move, branch, product, division, memory and jump rows

This target proves that the rows of twelve further integer chips of the
[pinned core machine](https://github.com/ProjectZKM/Ziren/tree/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/core/machine/src)
write the MIPS result, and that such a row exists for every operand. It also proves the
results of the load, store and jump rows of six chips, without existence theorems. It extends
[Alu](../Alu/README.md) and [AddSub](../AddSub/README.md).

## Reproduction

Run these targets with the [VM prerequisites](../README.md#reproduction).

```sh
make check-vm-integer
make check-vm-integer-negative
```

The first target is part of `make check-vm`. [check.py](check.py) verifies the Ziren
archive, runs the pinned Picus extractor and compares the SHA-256 digest of each output. It
then compiles the proofs and audits all 370 public theorems. The
[driver](src/driver.rs) is compiled into the temporary copy of the extractor as an example. It
lowers the CLO half of CloClz, for which the extractor has no selector, and prints the Program
and Byte sends that the Rust lookup builder records. [sends.py](sends.py) renders the sends in
[Extraction.lean](Extraction.lean) and writes one membership proof per row relation in
[Lookups.lean](Lookups.lean). The check regenerates and compares both files. Use `--write` when
reviewing an update.

The second target is part of `make check-all`. [negative.py](negative.py) changes the Rust AIR
at 24 sites, reruns the extractor for each and requires the named theorem to fail. It then
alters eighteen claims and requires the first error in the altered theorem.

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

Each instruction below has a correctness theorem `*_computes` for every satisfying row. These
rows have no existence theorem.

| Chip | Instructions | Module |
|---|---|---|
| LoadWord | LW, LL | [Load](Load.lean) |
| LoadNarrow | LB, LBU, LH, LHU | [Load](Load.lean) |
| StoreWord | SW, SC | [Store](Store.lean) |
| StoreNarrow | SB, SH | [Store](Store.lean) |
| MemoryUnaligned | LWL, LWR, SWL, SWR | [Unaligned](Unaligned.lean) |
| Jump | Jump, Jumpi and JumpDirect, which the decoder uses for JR, JALR, J, JAL and BAL | [JumpLink](JumpLink.lean) |

## Memory rows

The machine stores memory as words at addresses that are multiples of four. A memory row
reads the word that contains the addressed bytes and writes that word back, changed by a
store. [Address](Address.lean) proves the part that the five memory chips share.

- **Address.** `Accesses base offset bus` states that the 32-bit sum of the base register and
  the offset is greater than 35 and less than 2130706432, and that the address on the memory bus
  is this sum with its two low bits cleared. The row enforces both bounds. They exclude the
  register addresses and every address at or above `0x7f000000`. The low two bits come from the
  AND lookup of the byte table, which [`bitwise_iff`](../Lookup/README.md) turns into a fact about
  the low address byte.
- **Alignment.** Word rows exist only for a sum that is a multiple of four, and half-word rows
  only for an even sum. The executor rejects the other addresses.
- **Loads.** The value written to the destination register is the word on the memory bus for LW
  and LL, and the sign or zero extension of the addressed byte or half of that word for LB, LBU,
  LH and LHU. The memory word is written back unchanged and the base register is kept.
- **Stores.** The word written to memory is the source register for SW and SC. For SB and SH
  it is the word read from memory with the addressed byte or half replaced by the low byte or
  half of the source register, `storeByte` and `storeHalf`. SW, SB and SH keep the source
  register. SC writes one to it.
- **Unaligned loads and stores.** `shiftIn x v k` is `x` with its bytes `k` to 3 replaced by
  the low bytes of `v`, and `shiftOut x v k` is `x` with its bytes 0 to `k` replaced by the high
  bytes of `v`. With the byte offset `k` of the address, LWL writes `shiftIn` of the old
  register and the memory word at `3 - k`, LWR writes `shiftOut` of them at `3 - k`, SWL writes
  `shiftOut` of the memory word and the register at `k` to memory, and SWR writes `shiftIn` of
  them at `k`. `lwl_bytes`, `lwr_bytes`, `swl_bytes` and `swr_bytes` show that these are the
  shifts and masks of the ISA model, and `unaligned_exec` gives the state after each
  instruction. Every offset has a row.
- **ISA.** [MemorySemantics](MemorySemantics.lean) relates these statements to the byte memory
  of the ISA model. `load_exec` and `store_exec` give the register and memory after each
  instruction. `read_byte` and `read_half` show that the addressed byte or half of the aligned
  word is what `readByte` and `readHalf` return. `write_byte` and `write_half` show that
  writing the replaced word at the aligned address gives the same byte memory as `writeByte`
  and `writeHalf`.

The word that the row reads from memory is a bus value. That it equals the content of the
memory at that address is the consistency of the memory argument and is not part of these
theorems. LL and SC are the plain load and store of the executor, which has no link bit. SC
always reports success.

## Jump rows

A Jump row receives the shard, the clock and the address of the delay slot, and sends the
clock plus five, the delay slot and the target, `Jumps`. The target is below the KoalaBear
modulus and nonzero. `Links` states that the destination register receives the canonical word
whose field value is the delay slot plus four, or zero when `op_a_0` is nonzero.
`Links.next` turns this into the 32-bit sum when the delay slot plus four is below the modulus.

| Row | Target | Decoded from |
|---|---|---|
| Jump | The second operand register | JR, JALR |
| Jumpi | The immediate | J, JAL |
| JumpDirect | The delay slot plus the immediate modulo 2³² | BAL |

`jump_exec` gives the ISA results. `link_sequential` identifies the link `pc + 8` of the ISA
with the delay slot plus four when the jump is not itself in a delay slot. The decoder passes
the 26-bit index of J and JAL shifted left by two as the immediate of Jumpi. `region_zero`
shows that this is the ISA target when the delay slot lies in the lowest 256 MiB, where the
upper four bits that MIPS takes from the delay slot are zero.

## Conventions

[Semantics](Semantics.lean) relates the results to the
[pinned executable ISA](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/fv/lean4/ZirenDet/Spec/Isa.lean#L308-L395)
and to integer arithmetic. We compared each instruction with
[executor.rs](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/core/executor/src/executor.rs#L2142-L2616)
by reading. The check pins the digests of the nineteen functions involved.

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
| `*_fetch` ([Source](Source.lean), [MemorySource](MemorySource.lean)) | The Program send of each row carries the ISA opcode number, the operand ports, the register-zero flag and the immediate flags. |
| `*_selectors` ([Source](Source.lean), [MemorySource](MemorySource.lean)) | At most one selector of a chip is active. A CloClz row is padding, CLO or CLZ. The [CPU](../CPU/README.md) target treats the Jump selectors. |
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
- Program fetch supplies the immediate as four bytes. The arithmetic, comparison, branch, EXT,
  INS, load and store theorems take this as a hypothesis. The bitwise theorems obtain it from
  the table. The memory theorems have no other hypothesis. Their offset is the immediate word,
  which the decoder sign-extends from 16 bits.
- Jump rows keep the immediate flags as columns. The Jump theorem assumes that the second
  operand is a register, and the Jumpi and JumpDirect theorems assume that it is an immediate
  of four bytes.
- The memory and jump theorems state results only. No row is constructed for these chips.
- SyscallInstrs has determinism proofs only. The driver does not lower its sends, and the ISA
  model has no system call.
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
