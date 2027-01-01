# Execution adapters

From a prepared checkout with the pinned VM sources, run

```sh
lake build +Claims.Memory +Lib.ReadView +Projects.Ziren.ZkmCoreMachine.Balance.Proofs +Lib.Chain +Lib.StateMachine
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
