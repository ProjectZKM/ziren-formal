# Memory AIR

Run the following command from the repository root with the pinned Lean toolchain.

```sh
lake env python3 Projects/Ziren/ZkmCoreMachine/Memory/check.py
```

The check verifies the source archive of ProjectZKM/Ziren at
`0d7c47dcfb833e0b526dcb24a2374244f17e2d16` and builds `zkm-picus` under
the upstream Cargo lock. It extracts six chips with an empty snippet directory
and checks each generated Lean file against its SHA-256 digest. The proof
modules import those generated rows, constraints and interfaces.

## Results

The audit checks 46 theorems, including supporting arithmetic facts, against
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
| Memory bus | On a [checked bus](#memory-consistency) every access finds the shard, the clock and the value left by the latest earlier access to its address, or an initial tuple. |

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

## Memory consistency

[Bus.lean](Bus.lean) applies the offline memory checking theorem of
[Lib/Memory.lean](../../../../Lib/Memory.lean) to the Memory bus. An access sends the
tuple `[prev_shard, prev_clk, addr] ++ prev_value` and receives
`[shard, clk, addr] ++ value`. `Checked` collects the premises for a list of accesses,
a list of initial tuples and a list of final tuples:

| Premise | Content | Source |
| --- | --- | --- |
| `balance` | The sent messages and the final tuples are a permutation of the received messages and the initial tuples. | Assumed. A LogUp check gives it when every tuple count is below the characteristic. |
| `distinct` | The final tuples have distinct addresses. | `final_distinct` proves it for a `MemoryGlobalFinalize` table whose rows are linked by the control bus with nonzero indices. Within one shard no constraint gives it. |
| `stamped` | Every access has a 16-bit shard and a 26-bit clock. | `bump_touch` for MemoryBump. `lw_touch` and `sw_touch` for LW and SW, given a 16-bit shard. Assumed for the other chips. |
| `boundary` | Every initial tuple has a shard and a clock in range. | Assumed. `MemoryGlobalInit` and `MemoryImage` send shard 0 and clock 0. |
| `ordered` | An access is later than its predecessor when the predecessor is in range. | `bump_touch`, `lw_touch` and `sw_touch`. Assumed for the other chips. |

| Theorem | Statement |
| --- | --- |
| `consistent` | The accesses of a checked bus are a read and write history of one memory in the order of shard and clock. Accesses to one address have distinct times, and each final tuple is the last tuple of its address. |
| `last_write` | If `y` is the latest access before `x` to the address of `x`, then `x` carries the shard, the clock and the value of `y` as its predecessor. |
| `first_read` | The first access to an address carries an initial tuple as its predecessor. |
| `global_checked` | If every shard balances its accesses against its `MemoryLocal` tuples and the global bus balances the `MemoryLocal` tuples of all shards against the initial and the final tuples of the execution, then the accesses of all shards form one checked bus. Only the final tuples of the execution need distinct addresses. |
| `sw_lw_last` | The conclusion of `sw_lw_edge` on a checked bus, for an SW row that is the latest access before an LW row to the address it reads. The matched shard, clock and payload of `sw_lw_edge` are derived, and its store shard bound comes from `stamped`. |

A single shard is the case of `consistent` with the `MemoryLocal` tuples as initial
and final tuples. Its `distinct` premise is then an assumption, because the
`MemoryLocal` rows of one shard are not sorted by address. `global_checked` removes
that assumption. It applies to the accesses of all shards at once, so the latest
earlier access of `last_write` may lie in an earlier shard.

`Touch` and `Entry` are a hand model of the tuples. [check.py](check.py) pins the
source lines that build them by digest: `air/memory.rs` 87 to 109 and 150 to 170,
`memory/local.rs` 234 to 256, `memory/global.rs` 421 to 434 and `memory/image.rs`
133 to 138. [test_reviewed.py](test_reviewed.py) requires the digest check to reject
an edited or shifted range. The extraction keeps the address and the value of a
Memory interaction as ports. `bumpTouch`, `lwTouch` and `swTouch` take these from the
ports and name the shard and clock columns by hand. `finalEntry` reads the whole tuple
from the extracted port of `MemoryGlobalFinalize`. `local_bus` shows that a
`MemoryLocal` row offers the same tuples to the local and the global bus.

The theorems do not establish the premises. The balance of either bus, the relation
between the global digest and the multiset of global messages, the count bound of the
LogUp argument, the correspondence between the rows of a proof and the list of
accesses, and the range and order premises of register accesses, narrow loads and
stores and precompiles are open. The statement is about the memory tuples. It does not
relate a register or a memory word to an instruction other than LW and SW.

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
padding, lookup balance and public-value anchoring open. `sw_lw_edge` assumes a
matched edge when composing two accesses. `sw_lw_last` derives that edge from the
premises of a checked bus, which remain assumptions.
