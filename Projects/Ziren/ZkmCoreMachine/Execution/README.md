# Execution adapters

From a prepared checkout with the pinned VM sources, run

```sh
lake build +Composition.Ziren.Execution.Root +Claims.Memory +Lib.ReadView +Projects.Ziren.ZkmCoreMachine.Balance.Proofs +Lib.Chain +Lib.StateMachine
lake env python3 Projects/Ziren/ZkmCoreMachine/Execution/replay.py
```

Each component regenerates its own relations. The adapters share the typed
`Lib.Memory.Supplies` interface across these separate Lean environments.
The audit checks the exact declarations expected in each environment.

* `History` derives the interface from the public initial and latest read theorems.
  `Bus` proves it for a checked machine bus and provides provenance for a sent tuple.
* `Operands` derives `Holds` for registers below 34 and `Stores` for aligned data
  words. `Linux` derives `Registers` for slots 6, 7, 34 and 35.

The caller must match active sends to actual touches and relate **initial**
cells and **produced** words at the latest preceding write to the ISA state
at the read. These hypotheses do not assert the value of a consumed word.
Time uses the shard and clock of the memory bus. A single read theorem does
not establish preservation of the state interpretation over a whole run.

## ISA successor

The same command also checks `Successor.lean` and the 63 row specializations.
`ZirenDet.Step.successor` uses the generated program trace to recover the
actual word at the PC. The nonzero PC excludes padding. The fetched opcode
excludes both SYSCALL (30) and the decoder fallback (255). This gives a
successful ISA decode. The witness is the ISA interpreter's `exec` result.
Neither an execution witness nor a successful decode at this PC is an input.

For each existing `*_step` statement, `wrappers.py` retains its postcondition
and specializes the proof to that witness. The generated `*_exists` statement
also requires the row constraints, active tuple origins, program lookup,
state link, and the following conditions.

* The program fits in the field, excludes the Modulo and LinkBranch classes,
  and has the generated table for its decoded words. The input is live,
  the PC is nonzero and next PC has room for four more bytes.
* Branches and jumps require sequential incoming PCs. Jumpi retains its
  high-region bound. The 14 memory forms use both register and word origins.

| Row group | Checked specializations |
| --- | --- |
| Register | add, sub, and, or, xor, nor, slt, sltu, sll, srl, sra, ror |
| Immediate | add, and, or, xor, slt, sltu, sll, srl, sra, ror |
| Control | beq, bne, bltz, bgez, blez, bgtz, jump, jumpi, jumpdirect |
| Memory | lw, ll, lb, lbu, lh, lhu, lwl, lwr, sw, sc, sb, sh, swl, swr |
| Other | mul, mult, multu, div, divu, movn, movz, wsbh, clz, clo, sext, ext, ins, madd, maddu, msub, msubu, teq |

The generator only assembles statements and applications in the temporary
Step directory. Lean checks every application and the audit requires the
exact row inventory. Source-to-statement selection remains reviewed Python.
The memory interpretation after a write and the readiness of the next row
remain separate obligations.

## Instruction shards

The Step and receiver checkers generate different subsets of the machine.
The execution check keeps their temporary directories alive, checks the common
sources in the required import closure for equality, then compiles the missing
Syscall dependencies in Step. All 63 row constructors use the actual staged
row types. Each `RowInputs` constructor carries its constraints, lookup and
operand provenance. The proof of `row_successor` dispatches by cases on this
evidence and projects the outgoing PC pair from that row's postcondition.

`instruction_shard` applies `ZirenDet.Syscall.shard_run` to balanced, growing
State interactions. The ordering is a permutation of the given rows. The
intermediate witness in each `Run.cons` is a single `Isa.State`, including
the register file, HI, LO, byte memory, trap flag and both PCs. `run_executes`
equates the final state with iteration of the interpreter for exactly the
length of the order, stopping on a previously trapped state.

This result covers ordinary instruction shards. The initial interpretation,
availability of row inputs at represented states and preservation of the
interpretation after writes are explicit. No step existence premise remains.

## Mixed shards

The execution audit also compiles the receiver closure with the instruction
proofs. `receiver_sound` uses the memory interpretation for SysLinux slots.
`response` distinguishes Linux, non-Linux table calls and other local calls.
It keeps the unique receiver and modeled result for Linux and the exact
routing facts for table calls. `mixed_shard` combines these with the ordinary
instruction cases, retaining a single ISA state between rows.

A syscall input must be a live state at a fetched SYSCALL word and match an
actual call in the checked network. Local and global bus balance and unique
call times remain explicit. The instruction sets the PCs and register 2.
The receiver supplies memory and, on Linux, register 7. The interpretation
must track BRK and HEAP separately. `Environment.permits` is the caller's
policy for receiver effects and host results. Proving it for every routed
response, including memory writes, remains necessary for a concrete host.

## Normalize, Compress and Shrink

`tests/Execution/Join.lean` instantiates the fragment lemma with the staged
mixed-shard theorem. For the selected start, the final interpretation must
identify the *whole* stop state. Two equal PC fields are insufficient.
CPU-free fragments need a run as well, possibly the empty run.

`Composition.Ziren.Execution.execution_root` uses the proof behind
`Formal.normalized_chain_root` (and hence `Formal.normalized_tree`) at arbitrary
tree depth. Its machine concatenates row lists through equal states.
The first-shard and leaf-membership facts come from the tree. The application
key and 32 committed fields survive Shrink by two list cancellations.
The terminal core observation is pinned to the last fragment of that same run.

The caller still binds the image and entry PC to an initial state, relates
the last core observation to the terminal state and output encoder, and
provides the Normalize and recursion evidence, full-state seam agreement
and digest binding. The 32 fields are the commitment to public values. A
separate relation to plaintext output and a binding premise are required
to infer plaintext equality.
