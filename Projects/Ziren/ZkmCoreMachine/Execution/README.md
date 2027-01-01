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
