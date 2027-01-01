# One instruction against one step of the ISA model

The [pinned core machine](https://github.com/ProjectZKM/Ziren/tree/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/core/machine/src)
has no CPU table. Each instruction is one row of the chip of its opcode, and that row carries a
[frame](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/core/machine/src/frame/mod.rs)
that fetches the instruction, accesses its registers and passes the program counters on. This
target joins the frame with the result theorems of [AddSub](../AddSub/README.md),
[Alu](../Alu/README.md) and [Integer](../Integer/README.md). For the register and immediate
forms of the ALU, for the conditional branches, for the jumps, for the loads and stores and for
the multiply, divide, count, conditional move, extend, bit-field, accumulate and trap rows it
proves that a satisfying row agrees with one step of the
[pinned executable ISA](../ZirenDet/lean4/ZirenDet/Spec/Isa.lean) on the program counters, the
destination register, every other register and the memory.

## Reproduction

Run these targets with the [VM prerequisites](../README.md#reproduction).

```sh
make check-vm-step
make check-vm-step-negative
```

The first target is part of `make check-vm`. [check.py](check.py) verifies the Ziren archive,
runs the pinned Picus extractor on AddSub, on Jump and on the chips of the Alu and Integer checks,
the five memory chips and the Mul, DivRem, MovCond, CloClz and MiscInstrs chips included, and
compares the digest of each output. The Jump output has the digest and the slices of the
[CPU check](../CPU/README.md). The [driver](src/driver.rs) is compiled into the temporary copy of the extractor as an
example. It prints the Program, State and Memory interactions that `Chip::sends` and
`Chip::receives` record for each row relation after the specialization of the extractor, and
the interaction of the Program chip. For the CLO half of CloClz, which has no selector, it uses
the environment of the Integer driver and the name `CloClzClo_is_clo` of its relation.
[interactions.py](interactions.py) renders them in [Extraction.lean](Extraction.lean) and omits
a Memory tuple whose multiplicity is the constant zero after the specialization, such as the HI
access of a MiscInstrs row that does not use HI. The check regenerates and compares that file, compiles the
proofs and audits all 186 public theorems. It also compiles the modules of the
[decoder component](../Decode/README.md), which [Program.lean](Program.lean) imports. Use
`--write` when reviewing an update.

The second target is part of `make check-all`. [negative.py](negative.py) changes 39
generated interactions the way a changed frame would and 41 definitions or claims. It
requires a proof to fail after each change.

## What a row sends and receives

| Bus | Direction | Tuple |
|---|---|---|
| Program | send | `pc`, opcode, `op_a`, four limbs of `op_b`, four limbs of `op_c`, `op_a_0`, `imm_b`, `imm_c` |
| State | receive | shard, clock, `pc`, `next_pc` |
| State | send | shard, clock + 5, `next_pc`, `next_pc + 4` |
| Memory | send, for each register access | shard, previous clock, register index, previous value |
| Memory | receive, for each register access | shard, clock of the access, register index, value |
| Memory | send, for the data access of a load or store | previous shard, previous clock, aligned address, previous word |
| Memory | receive, for the data access of a load or store | shard, clock, aligned address, word |
| Byte | send | range checks and byte operations, treated in the chip components |

The register frame accesses `op_b`, `op_c` and `op_a`. It sends one limb of each register
operand with three zero limbs, and both immediate flags as zero. The immediate frame accesses
`op_b` and `op_a` and sends `imm_b = 0` and `imm_c = 1` with the four limbs of the immediate.
The shift frame sends one limb of the shift amount. The branch frame accesses `op_b` and `op_a`,
returns both unchanged, sends `imm_b = 0` and `imm_c = 1` with the four limbs of the offset, and
takes its program counters from its own columns: it receives `pc` and the delay slot `next_pc`
and sends `next_pc` and the address after it. The jump frame is the full frame: it accesses
`op_b` with multiplicity `1 - imm_b`, `op_c` with multiplicity `1 - imm_c` and `op_a`, and it
takes its program counters from its own columns like the branch frame. A load or store row
accesses the word of the data memory at the aligned address first, then `op_b`, the base
register, and `op_a`. It sends `imm_b = 0` and `imm_c = 1` with the four limbs of the offset.
The address of the data access is the expression `a0 + a1 * 256 + a2 * 65536 + a3 * 16777216 -
l` over the address limbs and the two low bits of the row. A Mul or DivRem row has the register
frame and a fourth access to HI, register 33. Its multiplicity is a column of the Mul row, which
the constraints set to zero for MUL and to one for MULT and MULTU, and the constant one for DIV
and DIVU. A MovCond or MiscInstrs row has the full frame, and the accumulate rows add the HI
access with multiplicity one. A CloClz row has the immediate frame. The opcode is the
constant of the selector.
The Program chip receives its fourteen preprocessed columns with one multiplicity column.
The driver stops on an interaction of any other kind or scope, so the lists in
[Extraction.lean](Extraction.lean) are all Program, State and Memory interactions of a row.

## Theorems

| Theorems | Statement |
|---|---|
| `program_lookup` ([Model](Model.lean)) | With balanced counts, a Program tuple that a row sends is a tuple that the Program chip receives. |
| `fetch_word` ([Fetch](Fetch.lean)) | The table tuple at the program counter of the ISA state encodes the word that `Isa.Program.fetch` returns there. |
| `register_form`, `immediate_form` ([Register](Register.lean), [Immediate](Immediate.lean)) | An instruction with an ALU opcode and the immediate flag of the frame names the registers of the frame, and `Isa.exec` writes `Isa.alu` of the operands to the first. |
| `register_row`, `immediate_row` | A row with the interactions of the frame and the result of its chip performs the step. |
| `*_step` ([Rows](Rows.lean)) | The statement below for each row relation. |
| `branch_form`, `branch_row`, `*_step` ([Branch](Branch.lean)) | A branch names two registers and an offset, and a Branch row with the transition of its chip performs the step. |
| `jump_form`, `jump_row`, `*_step` ([Jump](Jump.lean)) | A jump names a link register and a target operand, and a Jump row with its link value and target performs the step. |
| `readWord_writeWord`, `readByte_outside`, `word_kept` ([Memory](Memory.lean)) | Writing a word at an aligned address of the byte memory of the ISA model gives that word back and keeps every byte of the other words, so every other aligned word is unchanged. |
| `*_form` ([Memory](Memory.lean)) | A word with the opcode of a load or store decodes to that instruction, and `Isa.exec` writes the loaded value or leaves the memory after writing one word at the aligned address. They use `read_byte`, `read_half`, `write_byte`, `write_half` and the `*_bytes` theorems of [Integer](../Integer/README.md#memory-rows). |
| `load_row`, `store_row` ([Memory](Memory.lean)) | A row with the interactions of a memory chip and the result of its chip performs the step. |
| `*_step` ([MemoryRows](MemoryRows.lean)) | The statement below for each load and store row. |
| `StoreStep.words` | After a store step every aligned word other than the accessed one is unchanged. |
| `effect_set`, `effect_keep`, `effect_both` ([Alu](Alu.lean)) | A write to a general register, no write, and a write to LO and HI each change the program counters and the named registers only. |
| `*_form` ([Alu](Alu.lean)) | A word with the opcode of the row decodes to an instruction that reads `op_b` and a register or an immediate `op_c`, and `Isa.exec` leaves in `op_a`, and in HI where the instruction writes it, the value that the result theorem of [Integer](../Integer/README.md) states. |
| `alu_core`, `alu_row`, `alu_row_short` ([Alu](Alu.lean)) | A row with the interactions of a frame with two operand tuples and an optional HI access, or with one operand tuple, and the result of its chip performs the step. |
| `*_step` ([AluRows](AluRows.lean)) | The statement below for each multiply, divide, conditional move, count and miscellaneous row. |
| `covered` ([Coverage](Coverage.lean)) | Every instruction of the ISA model has the opcode and the immediate flag of a row with a step theorem. |
| `encode_eq`, `padding_eq`, `table_iff` ([Program](Program.lean)) | `encode`, `padding` and `Table` are the definitions of the [decoder component](../Decode/README.md) at the KoalaBear field. |
| `generated_table`, `generated_context` | The trace that the model of the Program chip's generator writes from the executor's decoding of the words of `p` satisfies `Table p`, if no word of `p` is in the classes `Modulo` or `LinkBranch` of the decoder component. With the other four premises it gives `Context`. |
| `generated_mem` | Each row of that trace is a padding row or encodes the executor's decoding of a word of `p` at its address, for every program. |

Each `*_step` theorem takes a satisfying row `w` and the premises of the next section and
concludes `RegisterStep` or `ImmediateStep` for the rows of [Rows](Rows.lean):

- the State tuple that the row sends carries `pc` and `nextPc` of `s'`,
- `Isa.Program.fetch` returns a word at `s.pc`, the word decodes to an instruction `i`, and the
  executor form of `i` has the opcode of the row and the immediate flags of the frame,
- the Memory tuples of the row name the registers of `i`, return the operands unchanged and
  leave in the destination the value that it has in `s'`,
- every other register, LO and HI included, has the same value in `s` and `s'`, and the memory
  and the trap flag of the ISA state are unchanged.

| Row relation | MIPS instructions | Theorem |
|---|---|---|
| AddSub | ADD, ADDU, SUB, SUBU | `add_step`, `sub_step` |
| Bitwise | AND, OR, XOR, NOR | `and_step`, `or_step`, `xor_step`, `nor_step` |
| Lt | SLT, SLTU | `slt_step`, `sltu_step` |
| ShiftLeft, ShiftRight | SLLV, SRLV, SRAV, ROTRV | `sll_step`, `srl_step`, `sra_step`, `ror_step` |
| AddSubImm | ADDI, ADDIU, LUI, MFHI, MFLO, MTHI, MTLO and the words that decode to no operation | `add_imm_step` |
| BitwiseImm | ANDI, ORI, XORI | `and_imm_step`, `or_imm_step`, `xor_imm_step` |
| LtImm | SLTI, SLTIU | `slt_imm_step`, `sltu_imm_step` |
| ShiftLeftImm, ShiftRightImm | SLL, SRL, SRA, ROTR | `sll_imm_step`, `srl_imm_step`, `sra_imm_step`, `ror_imm_step` |
| Branch | BEQ, BNE, BLTZ, BGEZ, BLEZ, BGTZ | `beq_step`, `bne_step`, `bltz_step`, `bgez_step`, `blez_step`, `bgtz_step` |
| Jump | JR, JALR (`Jump`); J, JAL (`Jumpi`); BAL (`JumpDirect`) | `jump_step`, `jumpi_step`, `jumpdirect_step` |
| LoadWord | LW, LL | `lw_step`, `ll_step` |
| LoadNarrow | LB, LBU, LH, LHU | `lb_step`, `lbu_step`, `lh_step`, `lhu_step` |
| MemoryUnaligned | LWL, LWR, SWL, SWR | `lwl_step`, `lwr_step`, `swl_step`, `swr_step` |
| StoreWord | SW, SC | `sw_step`, `sc_step` |
| StoreNarrow | SB, SH | `sb_step`, `sh_step` |
| Mul | MUL, MULT, MULTU | `mul_step`, `mult_step`, `multu_step` |
| DivRem | DIV, DIVU | `div_step`, `divu_step` |
| MovCond | MOVN (`mne`), MOVZ (`meq`), WSBH | `movn_step`, `movz_step`, `wsbh_step` |
| CloClz | CLZ, CLO | `clz_step`, `clo_step` |
| MiscInstrs | SEB, SEH (`sext`); EXT; INS; MADD, MADDU, MSUB, MSUBU; TEQ | `sext_step`, `ext_step`, `ins_step`, `madd_step`, `maddu_step`, `msub_step`, `msubu_step`, `teq_step` |

The branch theorems conclude `BranchStep`: the State tuple that the row sends carries `pc` and
`nextPc` of `s'`, the word at `s.pc` decodes to a branch with the opcode of the row, the row
reads the two registers of the branch and returns them unchanged, `s'.nextPc` is
`s.pc + 4 + offset` when `branchCond` holds for the two register values and `s.nextPc + 4`
otherwise, and every register, the memory and the trap flag are unchanged. They take the extra
premise `s.nextPc = s.pc + 4`. The ISA model adds the offset to `pc + 4`, while the chip adds it
to the delay slot that it receives. The two agree when the branch is not itself in a delay slot.
BAL is lowered to the jump opcode `JumpDirect` and is covered with the jumps.

The jump theorems conclude `JumpStep`: the State tuple that the row sends carries `pc` and
`nextPc` of `s'`, the word at `s.pc` decodes to a jump with the opcode of the row, `s'.nextPc`
is `jumpTarget` (the register, `((pc + 4) & 0xf0000000) | target` or `pc + 4 + offset`), the
link register holds `pc + 8` in `s'` and the row leaves that value in it, the register form
reads its target register and returns it unchanged, the other accesses are inactive, and every
other register, the memory and the trap flag are unchanged. They take the premise
`s.nextPc = s.pc + 4`. The chip writes `next_pc + 4` to the link register and adds the offset
of BAL to the delay slot, while the ISA model uses `pc + 8` and `pc + 4`. The J and JAL
theorem also assumes `(s.pc + 4) &&& 0xf0000000 = 0`. The chip uses the target of the
instruction as the address, while the ISA model keeps the region bits of the delay slot.

The load theorems conclude `LoadStep` and the store theorems `StoreStep`. Both state that
the State tuple that the row sends carries `pc` and `nextPc` of `s'`, that the word at `s.pc`
decodes to a load or store with the opcode of the row, a register `rt`, a base register and a
16-bit offset, and that the address `A`, the base register plus the sign-extended offset
modulo 2³², satisfies `35 < A < 0x7f000000`. The two low bits of `A` are zero for LW, LL, SW
and SC and even for LH, LHU and SH. The row consumes the Memory tuple of the aligned address
`A - A % 4`, reads the base register and returns it unchanged.

- A load row produces the memory word unchanged and leaves in `rt` the value that the register
  has in `s'`. Every other register, the memory and the trap flag are unchanged.
- A store row produces the word that the memory of `s'` holds at the aligned address, and
  leaves in `rt` the value that the register has in `s'`. Every byte of the memory of `s'`
  outside the accessed word is the byte of `s`. Every register is unchanged, except that SC
  writes one to `rt`. The trap flag is unchanged.

The ISA model keeps a byte memory. `word_kept` and `StoreStep.words` turn the statement on
bytes into the statement that every other aligned word is unchanged, which is the form of the
memory premise for the next row. LL and SC are the plain load and store of the ISA model and of
the executor. SC always succeeds.

The theorems of [AluRows](AluRows.lean) conclude `AluStep`: the State tuple that the row sends
carries `pc` and `nextPc` of `s'`, which are `s.nextPc` and `s.nextPc + 4`, and the word at
`s.pc` decodes to an instruction with the opcode of the row. The row reads `op_b` and returns it
unchanged. It does the same with the register `op_c`, and that access is idle when `op_c` is an
immediate. The row leaves in `op_a` the value that the register has in `s'`. A row that writes
HI (MULT, MULTU, DIV, DIVU and the four accumulate rows) consumes the Memory tuple of register
33 and leaves the value that HI has in `s'`. Its `op_a` is LO, register 32. On any other row
the HI tuples are idle or absent. Every register other than `op_a`, and other than HI on a row
that writes it, has the same value in `s` and `s'`, and the memory and the trap flag are
unchanged.

- MULT, MULTU, MADD, MADDU, MSUB and MSUBU exchange their factors in the executor form. The
  products do not depend on the order.
- The accumulate rows read the previous LO from the access to `op_a` and the previous HI from
  the HI access.
- A DIV or DIVU row exists for a divisor that is not zero only. The ISA model leaves the
  results of `BitVec.sdiv`, `srem`, `udiv` and `umod` for every divisor, and the step theorem
  holds for the rows that exist.
- A MOVN or MOVZ row that does not move returns the previous value of its destination.
- A TEQ row exists for operands that differ only, and `teq_step` states that the ISA model does
  not trap in this step and changes the program counters only. No row performs the step of a
  TEQ with equal operands, in which the ISA model sets the trap flag and keeps the program
  counters.
- INS reads the previous value of its destination from the access to `op_a`.

The executor lowers LUI, the moves from and to LO and HI and the no-operation words to ADD with
an immediate. The ISA model has no instruction that lowers to SUB with an immediate, so the
`AddSubImm_is_sub` relation has no step theorem. It has none that lowers to the opcodes MOD and
MODU either, so the `DivRem_is_mod` and `DivRem_is_modu` relations have no step theorem.

## Coverage of the ISA model

Every instruction that `Isa.decode` returns has a step theorem. `covered`
([Coverage](Coverage.lean)) proves the part of this statement that concerns opcodes: the
executor form of every instruction of the ISA model is a register form with the opcode of a
register row, an immediate form with the opcode of an immediate row, or has the opcode of one of
the other rows, whose `*_form` theorems hold for every instruction with that opcode. The
premises of the next section apply to all classes. The table lists the premises that a class
adds.

| ISA instructions | Theorems | Added premises and limits |
|---|---|---|
| ADD, ADDU, SUB, SUBU, AND, OR, XOR, NOR, SLT, SLTU, SLLV, SRLV, SRAV, ROTRV | the twelve register `*_step` | none |
| ADDI, ADDIU, LUI, MFHI, MFLO, MTHI, MTLO, NOP, ANDI, ORI, XORI, SLTI, SLTIU, SLL, SRL, SRA, ROTR | the ten `*_imm_step` | none |
| BEQ, BNE, BLTZ, BGEZ, BLEZ, BGTZ | `beq_step` to `bgtz_step` | `s.nextPc = s.pc + 4` |
| JR, JALR, BAL | `jump_step`, `jumpdirect_step` | `s.nextPc = s.pc + 4` |
| J, JAL | `jumpi_step` | `s.nextPc = s.pc + 4` and `(s.pc + 4) &&& 0xf0000000 = 0` |
| LW, LL, LB, LBU, LH, LHU, LWL, LWR | `lw_step` to `lwr_step` | data memory |
| SW, SC, SB, SH, SWL, SWR | `sw_step` to `swr_step` | data memory |
| MUL, MULT, MULTU, DIV, DIVU | `mul_step` to `divu_step` | none |
| MOVN, MOVZ, WSBH, CLZ, CLO, SEB, SEH, EXT, INS | `movn_step` to `ins_step` | none |
| MADD, MADDU, MSUB, MSUBU | `madd_step` to `msubu_step` | none |
| TEQ | `teq_step` | none. The step with equal operands, which traps, has no row. |

These have no step theorem against the ISA model:

- SYSCALL. `Isa.decode` returns nothing for it, so the ISA model has no step and this target
  has no theorem for the SyscallInstrs chip. The [syscall component](../Syscall/README.md)
  compares that row with a reviewed model of the executor.
- The step of a TEQ with equal operands, which sets the trap flag.
- The executor opcodes MOD and MODU and the opcode SUB with an immediate. They have rows and
  no ISA instruction. The opcode of a word that is not implemented has no row.

The step theorems take the table premise for the instruction that `Isa.decode` returns. For a
word of the classes `Modulo` and `LinkBranch` of the [decoder component](../Decode/README.md)
the executor decodes another instruction or none. The generated trace of a program with such
a word holds the executor's instruction there, and `generated_table` does not supply the
premise for that program.

## Premises and scope

Every premise is a hypothesis of the theorem or a field of
[`Context`](Model.lean).

- **Program lookup.** The Program tuple of the row is a member of a list `T`. `program_lookup`
  derives this from balanced counts on the Program bus and from the statement that the Program
  chip receives tuples of `T` only. The soundness of the lookup argument and the binding of the
  preprocessed trace to the verifying key are protocol obligations.
- **Table.** `Table p T` states that each tuple of `T` is a padding row or the encoding of an
  instruction at the address of a word of the program, and that this instruction is
  `Isa.toInternal` of the decoded word whenever `Isa.decode` accepts the word.
  [`encode`](Model.lean) is a reviewed transcription of
  [`generate_preprocessed_trace`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/core/machine/src/program/mod.rs#L63-L88)
  and
  [`InstructionCols::populate`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/core/machine/src/instruction.rs#L37-L46).
  The check pins the digests of both functions and of the `eval` of the Program chip. The
  step theorems take `Table` as a premise, which contains the agreement of the executor decoder
  with `Isa.decode` and `Isa.toInternal`. `generated_table` derives it for the generated trace
  from the [decoder theorem on every word](../Decode/README.md), for a program without words
  of the two classes on which the decoders differ. For such a word the generated trace holds
  the executor's instruction, which is not the one that `Table` names. That the table of a proof is this trace is the
  binding of the verifying key to the program and stays a premise.
- **Program counter.** The State tuple that the row receives carries `pc` and `nextPc` of `s`
  as canonical field elements. `s.pc` is not zero, which separates the row from the padding
  rows of the table. The program ends below the KoalaBear modulus, and so does
  `s.nextPc + 4`. The State bus must supply the received tuple from the previous row or from
  the shard boundary.
- **Registers.** Every Memory tuple that the row consumes carries the value that its register
  has in `s`, as four canonical bytes. LO is register 32 and HI is register 33. This is the conclusion of the memory argument for the
  accesses of the row, with register zero holding zero. It has the form of the conclusion of
  a last-write theorem of offline memory checking: the value that an access consumes is the
  value that the last write to its address left, and that write left the register of `s`.
  The theorems do not derive it. The
  row theorems of the chips use the byte bounds that Picus attaches to register reads.
- **Data memory.** Every Memory tuple that a load or store row consumes at an address `A` that
  is a multiple of four with `35 < A < 0x7f000000` carries `s.mem.readWord A` as four
  canonical bytes, `Stores`. This is the premise on registers for the words of the data
  memory. `stores_of_last` states it in the form of the conclusion of
  [`last_write`](../Memory/README.md): the consumed value is the value that the last access to
  the address left, and that access left the word of `s`. The theorems do not derive it. The
  memory of the ISA model is total and reads zero where nothing was written. That the initial
  tuples of the memory argument agree with the initial memory of the ISA state is part of this
  premise.
- **Delay slot.** The branch and jump theorems assume `s.nextPc = s.pc + 4`.
- **Region.** The J and JAL theorem assumes that the delay slot lies in the first 256 MiB,
  `(s.pc + 4) &&& 0xf0000000 = 0`.
- **ISA step.** `Isa.step p s = some s'`. The theorems say nothing when the ISA model does not
  decode the word at `s.pc`.
- Picus is trusted to specialize the AIR to one selector and to translate the constraints. The
  interactions come from the lookups that the Rust builder records, with the same
  specialization. That a satisfying row of the specialized relation is a row of the chip with
  that selector, and that the interactions of the chip are those of its rows, is trusted.
- The theorems concern one row. The clock, the shard, the order of rows, system calls, the
  public values and the existence of a trace are outside this target. No row is constructed
  for the memory chips or for the chips of [AluRows](AluRows.lean).
