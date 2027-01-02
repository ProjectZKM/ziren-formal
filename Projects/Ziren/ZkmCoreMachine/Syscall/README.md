# The SYSCALL row and the State bus of a shard

The [SyscallInstrs chip](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/core/machine/src/syscall/instructions/air.rs#L22-L105)
of the pinned core machine holds one row for each executed SYSCALL. This target proves what a
satisfying row does to the program counters and the registers, what it sends on the Syscall
and SyscallResult buses, and which public values it fixes. It proves that a shard with a halting
row commits every word of both public digests. It also proves that the State bus
orders the instruction rows of a shard into one run between the program counters in the public
values, for any per-row step theorems.

The [vendored ISA model](../ZirenDet/lean4/ZirenDet/Spec/Isa.lean) has no SYSCALL.
[Model.lean](Model.lean) is therefore a reviewed hand model of the part of the executor
transition that the row constrains. It is not extracted, and the check pins the digests of the
Rust sources it transcribes.

## Reproduction

Run these targets with the [VM prerequisites](../README.md#reproduction).

```sh
make check-vm-syscall
make check-vm-syscall-negative
```

The first target is part of `make check-vm`. [check.py](check.py) verifies the Ziren archive,
compares the digests of the model sources, runs the pinned Picus extractor on SyscallInstrs
and compares the digest of its output with the [Forms inventory](../Forms/inventory.json). The
[driver](src/driver.rs) is compiled into the temporary copy of the extractor as an example. It
prints the Program, State, Memory, SyscallHalves, SyscallResult and CommitChain interactions that `Chip::sends`
and `Chip::receives` record for the row after the specialization of the extractor, the State
interactions of
[`eval_public_values`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/pcs/src/air/public_values_air.rs#L150-L168)
and the positions of the fields of `PublicValues`. [interactions.py](interactions.py) renders
them in [Extraction.lean](Extraction.lean). The check regenerates and compares that file,
compiles the proofs and audits all 54 public theorems. Use `--write` when reviewing an update.

The second target is part of `make check-all`. [negative.py](negative.py) changes twenty
generated definitions the way a changed AIR or a changed layout of the public values would,
and eighteen definitions or claims. It requires a proof to fail after each change.

## What a row sends and receives

| Bus | Direction | Tuple |
|---|---|---|
| Program | send | `pc`, opcode 30, `op_a`, `op_b`, three zeros, `op_c`, three zeros, `op_a_0`, two zero immediate flags |
| State | receive | shard, clock, `pc`, received `next_pc` |
| State | send | shard, clock + 5 + cycle byte, `next_pc`, `next_pc + 4` |
| Memory | send and receive, for `op_b`, `op_c` and `op_a` | as in the [register frame](../Step/README.md#what-a-row-sends-and-receives) |
| Syscall, as the kind SyscallHalves | send, when the call is a Linux call or has the table byte set | shard, clock, identifier plus 2^16 times the cycle byte, two halves of `op_b`, two halves of `op_c`, Linux flag |
| SyscallResult | send, when the call is a Linux call | shard, clock, two halves of the value written to `op_a`, two halves of `op_b`, two halves of `op_c` |

| CommitChain | send and receive, when the call halts or the row is counted | send 0 and receive 16 for a halt, send `i + 1` and receive `i` for a counted row that commits word `i` |

The driver skips the Byte bus, whose checks are part of the extracted constraints, and stops
on an interaction of any other kind or scope. The public values send the State tuple
`execution_shard`, `initial_timestamp`, `start_pc`, `start_next_pc` and receive
`execution_shard`, `last_timestamp`, `next_pc`, `next_next_pc`. The field `shard` is not on the
State bus.

## The model

The executor
[decodes](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/core/executor/src/instruction.rs#L486)
SYSCALL to the opcode 30 with the registers `$v0`, `$a0` and `$a1` as operands. Its
[syscall branch](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/core/executor/src/executor.rs#L2266-L2352)
reads the code from `$v0` and the arguments from `$a0` and `$a1`, writes `$v0`, and continues
at the pending next program counter, which is `pc + 4` outside a delay slot, or at zero after a halt. The
[code](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/core/executor/src/syscalls/code.rs#L8-L19)
has two identifier bytes, a table byte and a cycle byte.

- `ident`, `tableByte` and `cycles` are these fields of a code. `Linux c` holds when the
  second identifier byte is not zero, and `Halts c` when the identifier is 0 or 4246.
- `lookupId c` is the identifier plus 2^16 times the cycle byte, the value that the Syscall tuple
  carries for a code (`SyscallCode::lookup_id`).
- `after s result` is the state with the program counter `target s`, the next program counter
  `target s + 4` and `result` in `$v0`. `target s` is zero when the code in `$v0` halts and
  `s.pc + 4` otherwise.
  The model does not say which `result` a call returns. `syscall_row` states which values
  the row admits. The handlers of HALT, COMMIT and COMMIT_DEFERRED_PROOFS return no value, and
  the executor then writes the code back.
- `Performs s s'` states that the row sends the program counters of `s'`, returns `$a0` and
  `$a1` unchanged, leaves in `$v0` the value it has in `s'`, and that every other register, the
  memory and the trap flag of `s'` are those of `s`.

The model describes the executor for the codes of the
[`SyscallCode`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/core/executor/src/syscalls/code.rs#L27-L261)
enumeration. The theorems are stated for every 32-bit value in `$v0`. `code_row` and, with the
receiving chips, [`accepted_code`](../Receivers/README.md#theorems) state that a row accepts no
value outside the enumeration. The memory that a
call reads or writes belongs to the chip that receives the Syscall tuple and is not part of
`after`.

## Theorems

Every row theorem takes [`Premises T s w`](Row.lean) for a row `w`, a Program table `T` and a
state `s`. The theorems on public values also take `Reads pv w`, which identifies the public
variables of the row with the public values `pv`.

| Theorem | Statement |
|---|---|
| `syscall_row` ([Calls](Calls.lean)) | For some `result`, `Performs s (after s result)` holds with the State and Memory tuples of the row. `result` is zero when the identifier is 3, and it is the code unless the identifier is 3 or 240 or the call is a Linux call. The SyscallResult tuple has multiplicity one exactly for a Linux call and holds the shard, the clock, the halves of `result` and the halves of both arguments. |
| `kept_row` | A call that is not a Linux call and whose identifier is neither 3 nor 240 leaves every register unchanged. |
| `dispatch_row` | The table byte is 0 or 1, a Linux call has the table byte 0, and the Syscall tuple has multiplicity one when the call is a Linux call or has the table byte 1 and zero otherwise. The tuple is the shard, the clock, `lookupId` of the code, the halves of `$a0`, the halves of `$a1` and the Linux flag. |
| `table_row` | A call with the table byte 1 changes the program counters only, sends that one Syscall tuple with a zero Linux flag, sends no SyscallResult tuple, and both arguments are below the KoalaBear modulus. |
| `local_row` | A call that sends no Syscall tuple has one of the identifiers 0, 2, 3, 4, 16, 26, 27, 240, 241 and 242. |
| `code_row` | The 32-bit code is one of the numbers 0, 2, 3, 4, 16, 26, 27, 240, 241 and 242, or the 16-bit number of a Linux call, or it has the table byte 1 and an identifier that is neither one of these ten nor that of a Linux call. Without the table byte the cycle byte is zero. |
| `halt_row` | With the code 0 the row sends the program counters zero and four, leaves every register unchanged, sends no Syscall tuple, and the public `exit_code` is the value of `$a0`, which is below the modulus. |
| `exit_group_row` | With the code 4246 the row sends the program counters zero and four, the public `exit_code` is the value of `$a0`, and the row sends one Syscall tuple and one SyscallResult tuple. |
| `exit_code` | The statement on `exit_code` for every halting code. |
| `commit_row` | With the code 16 the row changes the program counters only, `$a0` is an index below eight, and the four public bytes of that word of `committed_value_digest` are the bytes of `$a1`. |
| `commit_deferred_row` | With the code 26 the row changes the program counters only, `$a0` is an index below eight, `$a1` is below the modulus and the public element of `deferred_proofs_digest` at that index is its value. |
| `halt_commits` ([Commit](Commit.lean)) | If the CommitChain bus of a shard balances and one of its SYSCALL rows halts, then for each of the eight words of `committed_value_digest` and each of the eight elements of `deferred_proofs_digest` some row of the shard commits it. |
| `halt_digests` | In such a shard every word of the public `committed_value_digest` is the second argument of a COMMIT of the shard, and every element of the public `deferred_proofs_digest` is the second argument of a COMMIT_DEFERRED_PROOFS of the shard. |
| `syscall_clock` | The clock of the received State tuple is a natural number below 2^26, and the clock of the sent tuple is that number plus five plus the cycle byte. |
| `shard_boundary` ([Shard](Shard.lean)) | A state is at the State tuple that the public values send exactly when `start_pc` and `start_next_pc` are its program counters, and at the tuple that they receive exactly when `next_pc` and `next_next_pc` are. |
| `shard_run` | The interface for the shards of an execution, described below. |
| `shard_rows` | Under the same balance and growth premises, when every row sends the shard it receives, every row receives `execution_shard` at a timestamp not before `initial_timestamp`, and `last_timestamp` is not before `initial_timestamp`. |
| `syscall_passes` | A SyscallInstrs row sends the shard it receives and its timestamp grows, which are the two premises that `shard_run` and `shard_rows` ask of a row. |

The remaining audited theorems are supporting lemmas and the tests below.

### A shard is a run

`shard_run` is stated for rows of any type with two functions `receive` and `send` that give
the State tuples of a row, a relation `represents` between states and State tuples, and a step
relation. Its premises are

- **balance:** `Ziren.Lookup.Balanced` between the tuple that the public values send together
  with the tuples that the rows send, and the tuple that the public values receive together
  with the tuples that the rows receive,
- **growth:** the timestamp of the tuple a row sends is larger, as a natural number, than the
  timestamp of the tuple it receives,
- **steps:** for every row and every state represented by the tuple it receives, the row
  performs a step to a state represented by the tuple it sends.

It concludes that the rows have an order that is a permutation of the list, in which each row
receives the tuple that the previous one sent, the first receives `initial pv` and the last
sends `final pv`, and that from every state represented by `initial pv` the rows perform, in
that order, a run that ends in a state represented by `final pv`. With `At` for `represents`,
`shard_boundary` reads the two ends as the program counters in the public values. The
underlying statement about any bus is [`Lib.Chain`](../../../../Lib/Chain.lean), exported as
the claims `bus_order` and `bus_run`.

### Tests

[Examples.lean](Examples.lean) holds four concrete rows, for HALT, COMMIT,
COMMIT_DEFERRED_PROOFS and a call with the table byte set. The kernel checks that each
satisfies the constraints and that `Premises` and `Reads` hold for a concrete state, table and
public values. A fifth test does the same for the seventeen SYSCALL rows of a shard that commits
sixteen zero words and halts, and checks that their CommitChain bus balances. These are tests:
they show that the premises of the theorems do not contradict each other for these rows and say
nothing about other rows.

## Premises and scope

- **Row.** `w` satisfies the extracted constraints of the chip with `is_real = 1`.
- **Program lookup and table.** The Program tuple of the row is a member of `T`, and `Table T`
  states that every tuple of `T` with the opcode 30 is the encoding of the executor form of
  SYSCALL at some address. The membership follows from balance of the Program bus as in the
  [step theorems](../Step/README.md#premises-and-scope). The table premise is the statement
  that the decoder lowers SYSCALL to this form, which is one line of the pinned decoder.
- **Program counter.** The State tuple that the row receives carries `pc` and `nextPc` of `s`
  as canonical field elements, and `s.nextPc + 4` is below the modulus.
- **No delay slot.** A call that does not halt has `s.nextPc = s.pc + 4`. The theorems say
  nothing about a call in the delay slot of a taken branch. The executor continues such a call at
  the target of the branch, where the model has `pc + 4`, and refuses a halt there.
- **Registers.** Every Memory tuple that the row consumes carries the value that its register
  has in `s`, as four canonical bytes. The theorems do not derive this.
- **Public values.** `Reads pv w` identifies the 41 public variables that the constraints of
  the row mention with the values at their positions. That every row of every chip sees the
  same public values is a property of the proof system.
- The theorems on `exit_code` and on one word of a digest concern a row that executes the call.
  `halt_digests` covers all words in a shard that halts. In a shard that does not halt, a word
  without a COMMIT is left to the other constraints on public values. Which shard gives the digests
  of a program is the subject of [Committed values](../../../../docs/shard-chaining.md#committed-values).
- **Commit chain.** `halt_commits` takes the balance of the CommitChain bus over the real rows of
  the chip as a premise. [`chain_checked`](../Receivers/README.md#theorems) derives it from the
  lookup check, and its driver stops when another chip uses this bus. That a row with
  `is_real = 0` has multiplicity zero on it is the `quiet` theorem of the
  [exported chip](../Agreement/README.md#theorems), which is not composed with these theorems.
- The row leaves the value of `$v0` after the call with the identifier 240 and after a Linux
  call to the prover, subject to the SyscallResult tuple for a Linux call. The chips that
  receive the Syscall and SyscallResult tuples, and the balance of these buses, are the subject
  of the [receiver target](../Receivers/README.md). The memory effects of a call are outside this
  target.
- The order of the rows in `shard_run` is derived, and no premise names a first or a last row.
  Whether the last row of an execution is a halting row, and how the public values of
  consecutive shards connect, are outside this target.
- Picus is trusted to specialize the AIR and to translate the constraints, and the interactions
  come from the lookups that the Rust builder records, as for the
  [step theorems](../Step/README.md#premises-and-scope).
