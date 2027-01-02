# Shard chaining

This page follows the public values of a Core shard proof from the trace of the shard, through the Normalize program, to the Compose fold and the completion check at the root. The pinned revision is Ziren [`bf38a7e`](https://github.com/ProjectZKM/Ziren/tree/bf38a7e3c4427674ecac294372bd715228900a91). The Lean results are in [Chain.lean](../Composition/Ziren/Normalize/Chain.lean) and, with the assertions of Normalize in place of a premise, in [Checked.lean](../Composition/Ziren/Normalize/Checked.lean). They are exported by [Claims/Normalize.lean](../Claims/Normalize.lean).

Status marks:

* **proved here**: a theorem in `Chain.lean`, `Accepted.lean` or `Checked.lean`.
* **proved in repo**: an earlier theorem, named in the entry.
* **premise**: an explicit hypothesis of the theorems here.
* **open**: not modelled.

## The three layers

1. Inside a shard, the [public-values AIR](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/pcs/src/air/public_values_air.rs#L27-L168) closes the local control buses with endpoints read from the [`PublicValues`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/pcs/src/air/public_values.rs#L21-L90) of the shard. The CPU `State` chain starts at `(execution_shard, initial_timestamp, start_pc, start_next_pc)` and ends at `(execution_shard, last_timestamp, next_pc, next_next_pc)`. The `MemoryGlobalInitControl` and `MemoryGlobalFinalizeControl` chains start at `(0, previous_addr, 1)` and end at `(count, last_addr, 1)`, where each address is the pair of 16-bit limbs spelled by 32 public elements. Nothing asserts these elements Boolean.
2. [`verify_core_jagged`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/circuit/src/machine/core_jagged.rs#L112-L558) (Normalize) verifies one shard, asserts conditions on its public values, and commits a 248-element `RecursionPublicValues` row.
3. The [Compose fold](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/circuit/src/machine/compress_jagged.rs#L402-L690) checks adjacent child rows and accumulates them. [`assert_complete`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/circuit/src/machine/complete.rs#L19-L73) checks the result when the completion flag is one.

The Compose fold is extracted ([Generated/Compose.lean](../Projects/Ziren/ZkmRecursionCircuit/Generated/Compose.lean)) and characterized by `Adjacent`, `beginSegment` and `joinSegments` in [Spec/Compose.lean](../Projects/Ziren/ZkmRecursionCircuit/Spec/Compose.lean). The completion check is extracted ([Generated/AssertComplete.lean](../Projects/Ziren/ZkmRecursionCircuit/Generated/AssertComplete.lean)) and characterized by `Complete` in [Spec/Complete.lean](../Projects/Ziren/ZkmRecursionCircuit/Spec/Complete.lean). The Normalize commit is extracted as a projection ([Projected.lean](../Composition/Ziren/Normalize/Projected.lean)). The assertions Normalize makes before its completion checks are extracted from the same run ([Assertions.lean](../Composition/Ziren/Normalize/Assertions.lean)) and proved equivalent to `Accepted` in [Accepted.lean](../Composition/Ziren/Normalize/Accepted.lean). The theorems here use the extracted fold, completion check and assertions directly.

## Fields

Core slots are indices into `PublicValues`, as checked by the Normalize probe in [Interface.lean](../Composition/Ziren/Normalize/Interface.lean). Lines refer to `core_jagged.rs` (N), `compress_jagged.rs` (C) and `complete.rs` (R).

| Field | Inside the shard | Normalize | Compose and completion | Status |
| --- | --- | --- | --- | --- |
| `start_pc`, `next_pc` (slots 40, 41) | Endpoints of the `State` bus. `is_halt` forces `next_pc = 0` in the syscall chip ([air.rs L445](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/core/machine/src/syscall/instructions/air.rs#L445)). | Copied to the row. A CPU shard has `start_pc ≠ 0` (N396). A shard without CPU has `start_pc = next_pc` (N394). | `a.nextPC = b.startPC` (C490). Completion requires `next_pc = 0`. | Fold and completion: proved in repo (`compose_iff`, `assert_complete_iff`), used here. The `State` bus balance: open. |
| entry PC | | `is_first_shard · (start_pc − pc_start) = 0` (N352), with `is_first_shard` Boolean, `is_first_shard · (shard − 1) = 0` and `(1 − is_first_shard) · shard ≠ 1` (N348-350). So shard one starts at `pc_start`. The key digest is `poseidon2(commitment ‖ pc_start)`. | Completion requires `start_shard = 1`. The program key is equal in adjacent rows (C). | The Normalize implication: proved here (`assertions_iff`, `first_shard`). Its use at the root: proved here. That the key digest determines `pc_start`: open (hash binding). |
| `start_next_pc`, `next_next_pc` | Fourth elements of the `State` endpoints, the delay-slot lookahead. | A CPU shard has `start_next_pc = start_pc + 4` and `next_next_pc = next_pc + 4` (N402-403). Otherwise the two are equal (N405). | Not in the row. | Proved here: `cpu_chain`. The PC determines the pair at every boundary of a CPU shard, and consecutive CPU shards join both. |
| `shard` (slot 43) | | Next shard is `shard + 1`. 16-bit range check (N513). | `a.nextShard = b.startShard`, completion `start_shard = 1`. | Proved in repo: `normalize_count` gives final shard `1 + number of fragments`. |
| `execution_shard` (slot 44) | Shard field of the `State` bus. | Advances for a CPU shard only. | Conditional link when both rows contain CPU. Completion requires start execution shard one and a CPU shard. | Proved in repo (`compose_iff`). Not used here. |
| `exit_code` (slot 42) | At halt, equal to the operand of the halt syscall. | Asserted zero (N408, N518). | Copied from the last child. Not checked. | Zero in every shard and in the row: proved here (`assertions_iff`, `tree_exit`). The syscall constraint: open. |
| `committed_value_digest` (slots 0-31) | A `COMMIT` syscall asserts the indexed digest word equal to its operand ([air.rs L307-357](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/core/machine/src/syscall/instructions/air.rs#L307-L357)). | Copied. | Once the accumulated digest has a nonzero element, the next child must carry the same digest (C588). A child after the first without an execution shard must carry it in any case (C572-581). The row keeps the last child's digest. | Proved here: `tree_pinned`, `tree_execution`. In the shard: [`commit_row`, `halt_digests`](../Projects/Ziren/ZkmCoreMachine/Syscall/README.md#theorems). |
| `deferred_proofs_digest` (slots 32-39) | Same, for `COMMIT_DEFERRED_PROOFS`. | Copied. Start and end reconstruction digests are zero. | Stable and kept like the committed digest. Completion: start reconstruction zero, end equal to the deferred digest. | Fold: proved in repo, used here in `tree_execution`. In the shard: `commit_deferred_row`, `halt_digests`. |
| `previous/last_init_addr_bits` (slots 45-108) | Endpoints of the init control chain. | Shard one: previous bits zero (N368). Without an init chip: previous equals last (N427). | `a.lastInit = b.prevInit` (C555). | Link: proved in repo (`connected`), used here. Shard one and N427: proved here (`assertions_iff`). |
| `previous/last_finalize_addr_bits` (slots 109-172) | Endpoints of the finalize control chain. | Shard one: previous bits zero (N371). Without a finalize chip: previous equals last (N436). | `a.lastFinalize = b.prevFinalize` (C561). | As above, with N436. Cross-shard distinctness: proved here (`normalized_finalize`), from premises listed in the memory section. |
| global sum (5 elements) | The shard's global LogUp sum, from shard verification. | Copied. | Added over children (joinSegments). Completion requires zero. | Proved here: `tree_summed` and the zero sum in `chained_tree`. Balance from a zero sum: open. |
| global chain start and end | | From the global round. | `a.chainEnd = b.chainStart`. Completion: start equals end. | Link: proved in repo. Not used here. |

## Execution

`walk_path` turns the walk of a certified tree (`tree_walk`, proved in repo) into a `Path`: the fragments in order, where the exit point of each fragment equals the entry point of the next. A point holds the PC, shard, program key, deferred digest, both address vectors and the global chain digest.

`chained_tree` takes a machine `M` whose run relation composes, and for each fragment a start and a stop state. Its premises are:

* `tree`: a certified tree of Normalize leaves with validity predicate `valid`.
* `done`: `Complete` holds for the row, as checked by `assert_complete` with flag one.
* `runs`: every valid fragment runs from its start to its stop state. This is what the Core AIR branches are to establish.
* `firstShard`: the Normalize assertions N348-371 for a shard numbered one, in the form `FirstShard`.
* `glued` and `seam`: a relation `Glue` holds between consecutive fragments, and a stop state equals the next start state when the two Core endpoints agree and `Glue` holds. The public values at a seam carry the PC and the address vectors. Registers and memory are not in them. `Glue` stands for the agreement that the memory argument provides.

The theorem concludes that the first fragment starts at `entryOf programKey`, the last fragment stops at PC zero, and the fragments form one run from the first start state to the last stop state. It also gives the pinned digest, the zero global sum, zero previous address vectors at the root and the linked endpoints. `chained_root` states the same at the linked Shrink root of `normalized_root`.

`normalized_tree` and `normalized_chain_root` have the premise `calls` instead of `firstShard`. It says that every valid fragment comes from an accepted Normalize call: the extracted assertions hold for its public values, and its key digest is the hash of a commitment and the entry PC that the call reads. The conclusion then names the entry PC directly. The first fragment has a CPU chip and starts at a PC that, next to a commitment, hashes to the program key of the root. No binding of the hash is assumed. Each fragment satisfies `Accepted`, the CPU fragments join both PCs, and the exit code of the row is zero.

## Committed values

`tree_pinned` proves that the digest of every fragment with a nonzero element equals the final digest, and that the final digest is the digest of the last fragment. `tree_execution` ([Digests.lean](../Composition/Ziren/Normalize/Digests.lean)) proves for both digests, zero digests included, that the final ones are those of the last fragment that executes. It uses the rule that a Compose child without an execution shard keeps both digests. `normalized_digests` applies this to a completed root of accepted Normalize calls: some fragment executes and stops at PC zero, the fragments after it execute nothing and stay at PC zero, and both digests of the row are those of this fragment.

Inside a shard, [`halt_digests`](../Projects/Ziren/ZkmCoreMachine/Syscall/README.md#theorems) proves that a shard with a halting SYSCALL row commits every word of both digests: each word of the public digests is the argument of a `COMMIT` or `COMMIT_DEFERRED_PROOFS` row of that shard. Its premises are the row premises of the SYSCALL theorems and the balance of the CommitChain bus.

Two steps between these results are open here. That the last executing shard, which stops at PC zero, has a halting row needs the row theorems of the branches and jumps, which exclude the target zero, and the Program table. The recursion programs do not hash the committed values: the guest computes the digest, and that the words it commits are the hash of its output is a property of the guest library.

## Cross-shard memory

The memory branch (`Projects/Ziren/ZkmCoreMachine/Memory/Bus.lean`, not on this branch) proves `global_checked`: the accesses of all shards form one checked bus. Two of its premises concern more than one shard.

* `distinct`: the final tuples of the execution have distinct addresses. `final_distinct` gives this for one `MemoryGlobalFinalize` table whose rows are linked by the control bus with nonzero indices. Across shards each table starts from the public previous address of its shard. `finalize_distinct` here proves that the finalized addresses of all shards are distinct if, for each shard, the addresses increase, lie strictly above the packed previous finalize vector, are at most the packed last vector, and the previous vector is at most the last. `normalized_finalize` asks this only of the shards that hold the finalize chip. The others finalize no address, and the Normalize assertions keep their vectors. The link between shards comes from the Compose fold through `chained_tree`. The per-shard bounds follow from the control chain closed by the public-values AIR together with the comparison theorems of the memory branch. That derivation needs the balance of the local control bus and is open. The strict lower bound does not hold for a row with index zero and a zero predecessor, which the memory branch allows with address zero. Such a row is excluded by the premise.
* `global`: the `MemoryLocal` tuples of all shards balance against the initial and final tuples. The recursion check gives a zero sum of the shard global sums (`chained_tree`). That a zero sum implies the multiset equality requires the global LogUp argument: the relation between the global sum and the messages, the count bound and a soundness argument for the random point. This is open.

The shard-one conditions on the address vectors (N368, N371) are part of `Accepted`. Neither premise of `global_checked` is discharged by the recursion checks alone.

## Limits

* The extracted assertions are those on the public values of an already verified shard. The verification of the shard proof, the global chain and the origin of the public values are not part of them. Whether a shard has a chip is a parameter of the model, as it is of the program.
* `runs`, `Glue` and `seam` are parameters. No Core AIR result is connected to them here.
* That the key digest determines `pc_start` is a hash binding assumption and is not used: `chained_tree` states the entry PC as `entryOf programKey`, and `normalized_tree` as part of a preimage of the program key.
* The results concern certified trees. Obtaining a certified tree from an accepted proof needs the verifier and protocol soundness obligations listed in [TRUST.md](../TRUST.md).
