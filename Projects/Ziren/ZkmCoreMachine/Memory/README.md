# Memory AIR

Run the following command from the repository root with the pinned Lean toolchain.

```sh
lake env python3 Projects/Ziren/ZkmCoreMachine/Memory/check.py
```

The check verifies the source archive of ProjectZKM/Ziren at
`72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e` and builds `zkm-picus` under
the upstream Cargo lock. It extracts six chips with an empty snippet directory
and checks each generated Lean file against its SHA-256 digest. The proof
modules import those generated rows, constraints and interfaces.

## Results

The audit checks 31 theorems, including supporting arithmetic facts, against
the repository axiom list. Each statement quantifies over the generated
witness type or the field operations used in its constraints.

| Relation | Established property |
| --- | --- |
| MemoryGlobalInit | A zero index with zero predecessor forces address zero and a zero word. Any nonzero word has address in `[0x6b000000, 0x7aff0000)`. The four payload limbs are bytes. |
| MemoryGlobalInit and MemoryGlobalFinalize | Address packing is exact over the naturals. The guard band `[0x7aff0000, 0x7b000000)` is excluded. Equal port inputs imply equal outputs. Comparison with a bounded predecessor is strictly increasing when the index and predecessor are not all zero. |
| MemoryLocal | Each of four gated seven-element records passes unchanged between the global and local ports, in both directions. Equal inputs imply equal outputs. |
| MemoryBump | The shadow read preserves the register address and value. Its address is below 36. Its shard and clock satisfy the 16-bit and 26-bit bounds. The access follows its predecessor in lexicographic order. |
| LoadWord, LW branch | The memory address and payload are preserved. The destination receives the word for `op_a_0 = 0` and zero for `op_a_0 = 1`. |
| StoreWord, SW branch | The write targets the read address, copies the source register word and preserves both register payloads. |

The order lemmas use a bounded positive gap to lift field subtraction to a
strict inequality over natural numbers. The predecessor shard and clock must
fit in 16 and 26 bits respectively. For a matched SW to LW transition,
`sw_lw_edge` derives the predecessor clock bound from SW. It assumes the
store shard bound, matching shard, time, address and payload on the memory
edge, and a nonzero destination register. It then proves strict order,
address preservation and equality of the loaded and stored register words.

`init_exists` constructs the first row with initial control input
`[0,0,0,1]`. `bump_exists` constructs a same-shard first tick for every
register and four-byte value. These are local existence statements.
Completeness for arbitrary traces and for the remaining chips is open.

## Scope and source correspondence

The Rust definitions are in `crates/core/machine/src/memory`. The global
control boundaries are in `crates/pcs/src/air/public_values_air.rs`. In
the Initialize relation the column named `shard` is the Boolean permission
for a nonzero value. The field `v17` records whether the address comparison
is active. The step theorems assume adjacent control tuples match and the
successor index is nonzero. The `above` theorems also apply at index zero
with a nonzero bounded predecessor.

The extractor specializes active rows and opcode branches. The build keeps
the generated declarations verbatim and omits the auto-generated tactic
proofs. In a separate run, `picus_safe` admitted both global determinism
goals. The proofs here derive both results directly from the constraints.
The check uses the original field and tactic library with a reduced Mathlib
import list and does not invoke the fallback tactic.

The correspondence boundary includes the Rust AIR, Picus extraction,
specialization, port labels and the abstract byte-AND relation. None of
the results require a byte-AND determinism premise. The proofs leave
effective address computation, LL and SC semantics, selector dispatch,
padding, lookup balance, public-value anchoring and construction of a global
memory trace open. In particular they assume a matched edge when composing
two accesses. They do not establish that the machine supplies every edge.
