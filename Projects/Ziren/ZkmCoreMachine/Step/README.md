# One instruction against one step of the ISA model

The [pinned core machine](https://github.com/ProjectZKM/Ziren/tree/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/core/machine/src)
has no CPU table. Each instruction is one row of the chip of its opcode, and that row carries a
[frame](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/core/machine/src/frame/mod.rs)
that fetches the instruction, accesses its registers and passes the program counters on. This
target joins the frame with the result theorems of [AddSub](../AddSub/README.md),
[Alu](../Alu/README.md) and [Integer](../Integer/README.md). For the register and immediate
forms of the ALU, for the conditional branches and for the jumps it proves that a satisfying row agrees with
one step of the [pinned executable ISA](../ZirenDet/lean4/ZirenDet/Spec/Isa.lean) on the program
counters, the destination register and every other register, with the memory unchanged.

## Reproduction

Run these targets with the [VM prerequisites](../README.md#reproduction).

```sh
make check-vm-step
make check-vm-step-negative
```

The first target is part of `make check-vm`. [check.py](check.py) verifies the Ziren archive,
runs the pinned Picus extractor on AddSub, on Jump and on the chips of the Alu and Integer checks
and compares the digest of each output. The Jump output has the digest and the slices of the
[CPU check](../CPU/README.md). The [driver](src/driver.rs) is compiled into the temporary copy of the extractor as an
example. It prints the Program, State and Memory interactions that `Chip::sends` and
`Chip::receives` record for each row relation after the specialization of the extractor, and
the interaction of the Program chip. [interactions.py](interactions.py) renders them in
[Extraction.lean](Extraction.lean). The check regenerates and compares that file, compiles the
proofs and audits all 98 public theorems. It also compiles the modules of the
[decoder component](../Decode/README.md), which [Program.lean](Program.lean) imports. Use
`--write` when reviewing an update.

The second target is part of `make check-all`. [negative.py](negative.py) changes twenty-one
generated interactions the way a changed frame would and nineteen definitions or claims. It
requires a proof to fail after each change.

## What a row sends and receives

| Bus | Direction | Tuple |
|---|---|---|
| Program | send | `pc`, opcode, `op_a`, four limbs of `op_b`, four limbs of `op_c`, `op_a_0`, `imm_b`, `imm_c` |
| State | receive | shard, clock, `pc`, `next_pc` |
| State | send | shard, clock + 5, `next_pc`, `next_pc + 4` |
| Memory | send, for each register access | shard, previous clock, register index, previous value |
| Memory | receive, for each register access | shard, clock of the access, register index, value |
| Byte | send | range checks and byte operations, treated in the chip components |

The register frame accesses `op_b`, `op_c` and `op_a`. It sends one limb of each register
operand with three zero limbs, and both immediate flags as zero. The immediate frame accesses
`op_b` and `op_a` and sends `imm_b = 0` and `imm_c = 1` with the four limbs of the immediate.
The shift frame sends one limb of the shift amount. The branch frame accesses `op_b` and `op_a`,
returns both unchanged, sends `imm_b = 0` and `imm_c = 1` with the four limbs of the offset, and
takes its program counters from its own columns: it receives `pc` and the delay slot `next_pc`
and sends `next_pc` and the address after it. The jump frame is the full frame: it accesses
`op_b` with multiplicity `1 - imm_b`, `op_c` with multiplicity `1 - imm_c` and `op_a`, and it
takes its program counters from its own columns like the branch frame. The opcode is the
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
| `encode_eq`, `padding_eq`, `table_iff` ([Program](Program.lean)) | `encode`, `padding` and `Table` are the definitions of the [decoder component](../Decode/README.md) at the KoalaBear field. |
| `generated_table`, `generated_context` | The trace that the model of the Program chip's generator writes from the executor's decoding of the words of `p` satisfies `Table p`, if no word of `p` is in the classes `Modulo` or `LinkBranch` of the decoder component. With the other four premises it gives `Context`. |
| `generated_mem` | Each row of that trace is a padding row or encodes the executor's decoding of a word of `p` at its address, for every program. |

Each `*_step` theorem takes a satisfying row `w` and the premises of the next section and
concludes `RegisterStep` or `ImmediateStep`:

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

The executor lowers LUI, the moves from and to LO and HI and the no-operation words to ADD with
an immediate. The ISA model has no instruction that lowers to SUB with an immediate, so the
`AddSubImm_is_sub` relation has no step theorem.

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
  [`generate_preprocessed_trace`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/core/machine/src/program/mod.rs#L63-L88)
  and
  [`InstructionCols::populate`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/core/machine/src/instruction.rs#L37-L46).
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
  has in `s`, as four canonical bytes. This is the conclusion of the memory argument for the
  accesses of the row, with register zero holding zero. It has the form of the conclusion of
  a last-write theorem of offline memory checking: the value that an access consumes is the
  value that the last write to its address left, and that write left the register of `s`.
  The theorems do not derive it. The
  row theorems of the chips use the byte bounds that Picus attaches to register reads.
- **Delay slot.** The branch and jump theorems assume `s.nextPc = s.pc + 4`.
- **Region.** The J and JAL theorem assumes that the delay slot lies in the first 256 MiB,
  `(s.pc + 4) &&& 0xf0000000 = 0`.
- **ISA step.** `Isa.step p s = some s'`. The theorems say nothing when the ISA model does not
  decode the word at `s.pc`.
- Picus is trusted to specialize the AIR to one selector and to translate the constraints. The
  interactions come from the lookups that the Rust builder records, with the same
  specialization. That a satisfying row of the specialized relation is a row of the chip with
  that selector, and that the interactions of the chip are those of its rows, is trusted.
- The theorems concern one row. The clock, the shard, the order of rows, the other instruction
  classes, the public values and the existence of a trace are outside this target.
