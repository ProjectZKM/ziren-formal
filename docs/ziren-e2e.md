# From verifier acceptance to an execution

The target for a fixed program and its verification key is an existential statement. Outside the specified bad challenge events, an accepted proof must admit a continuous legal execution from the prescribed initial state to a terminal state. Encoding the execution's public output must give the published words. The starting revision is `ffcd5ffadcf53e46f3c17366885f1d3b2f4bc100` with Lean 4.35.0.

## Composition plan

Each stage discharges a premise of the next. Items in the last column remain obligations of the caller unless discharged explicitly.

| Stage | Existing declarations and sources | Premise to discharge | Required evidence |
| --- | --- | --- | --- |
| 1. Memory | [Formal.memory_initial, Formal.memory_read](../Claims/Memory.lean), [ZirenDet.Bridge.Memory.first_read, ZirenDet.Bridge.Memory.last_write](../Projects/Ziren/ZkmCoreMachine/Memory/Bus.lean), [ZirenDet.Step.stores_of_last](../Projects/Ziren/ZkmCoreMachine/Step/Memory.lean) | Derive `ZirenDet.Step.Holds`, `ZirenDet.Step.Stores` and `ZirenDet.Receivers.Registers` for consumed tuples. | Checked history, tuple provenance, initial values and the link between writes and the ISA state. Linux slots 34 and 35 need separate evidence. |
| 2. Shards | [ZirenDet.Step.add_step](../Projects/Ziren/ZkmCoreMachine/Step/Rows.lean), [ZirenDet.Step.lw_step](../Projects/Ziren/ZkmCoreMachine/Step/MemoryRows.lean), [ZirenDet.Syscall.shard_run](../Projects/Ziren/ZkmCoreMachine/Syscall/Shard.lean) | Construct an ordered run using the State bus and strictly increasing clocks. Carry registers, memory and both PCs. | Program table, bounds, initial state and total row refinement. `Step.Context.step` already assumes a successful ISA step. Existence of that step needs justification for each supported row. |
| 3. System calls | [ZirenDet.Receivers.linux_call, ZirenDet.Receivers.table_call](../Projects/Ziren/ZkmCoreMachine/Receivers/Compose.lean) | Tie active calls to their unique receiver and, for Linux, the modeled response. | Local and global balance, distinct call times, checked receiver rows, environmental results and the semantics of non-Linux receivers. |
| 4. Recursion | [Formal.normalized_tree, Formal.normalized_chain_root](../Claims/Normalize.lean), [Composition.Ziren.Statement.published](../Composition/Ziren/Root.lean) | Supply shard runs, compose across ordered boundaries and transfer the root words through Shrink. | Normalize checks, full state agreement at seams, key authorization, digest binding, initial and terminal interpretation and a binding from output events to public values. |
| 5. Acceptance | [Formal.shard_sound](../Claims/ShardLevel.lean), [Formal.balance_sound](../Claims/Balance.lean), [Formal.native_logup](../Claims/Conformance.lean) | Connect accepted openings to the row and bus obligations. State the exceptional challenge sets and their bounds explicitly. | Degree, reconstruction, evaluation and no-wrap hypotheses. A bound on bad challenges alone cannot establish correctness for an arbitrary fixed transcript. |

## Evidence boundary

Use generic composition lemmas for execution, ordering and public observations. Instantiate each VM interface in a staged check alongside the generated relations. The normal Claims library cannot import those staged modules. Audit the composed declarations and each concrete adapter with `#print axioms`. Row replay is a separate finite regression.

The conditional result retains named assumptions for correspondence of instruction and recursion constraints, WHIR and PCS soundness, the jagged opening interface, layered Keccak rounds, Fiat–Shamir challenge generation and hash binding. Honest key selection and binding of the public output to the same execution are explicit. The target excludes upstream changes, compiler upgrades and independent PCS work.
