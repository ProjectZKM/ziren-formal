# The rows that receive a system call

A [SYSCALL row](../Syscall/README.md) sends its call on the Syscall bus and, for a Linux call,
the value that it leaves in `$v0` on the SyscallResult bus. This target proves the other side of
both buses at the pinned revision. A row of the
[SyscallCore and SyscallPrecompile chips](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/core/machine/src/syscall/chip.rs#L248-L400)
passes one call unchanged between the buses of its shard and the buses between the shards. A row
of the [SysLinux chip](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/core/machine/src/syscall/precompiles/sys_linux/air.rs#L28-L235)
performs one Linux call of a reviewed model of the executor. When the buses balance, each call
reaches exactly one row with its own arguments, each Linux call returns the value of the model, and
every call has a 32-bit code that the executor accepts.

## Reproduction

Run these targets with the [VM prerequisites](../README.md#reproduction).

```sh
make check-vm-receivers
make check-vm-receivers-negative
```

The first target is part of `make check-vm`. [check.py](check.py) verifies the Ziren archive,
compares the digests of the model sources, runs the pinned Picus extractor on the four chips and
compares the digests of its output with the [Forms inventory](../Forms/inventory.json). The
[driver](src/driver.rs) prints the interactions that `Chip::sends` and `Chip::receives` record for
the three chips outside the Byte bus, with their scopes. [interactions.py](interactions.py)
renders them in [Extraction.lean](Extraction.lean). The check regenerates and compares that file,
compiles the proofs and audits all 82 public theorems. Use `--write` when reviewing an update.

The second target is part of `make check-all`. [negative.py](negative.py) changes twelve generated
definitions the way a changed AIR would, and nineteen definitions or claims. It requires a proof
to fail after each change.

## The buses

| Bus | Scope | Sent by | Received by | Values |
|---|---|---|---|---|
| Syscall, kind SyscallHalves | shard | SyscallInstrs | SyscallCore and the nine 256-bit word chips | shard, clock, identifier, two halves of each argument, Linux flag |
| Syscall | between shards | SyscallCore | SyscallPrecompile | shard, clock, identifier, two halves of each argument |
| Syscall | shard | SyscallPrecompile | SysLinux and the chips of the other calls | shard, clock, identifier, both arguments as field elements |
| SyscallResult | shard | SyscallInstrs, and SyscallPrecompile for a Linux call | SyscallCore for a Linux call, and SysLinux | shard, clock, two halves of the result and of each argument |
| SyscallResult | between shards | SyscallCore | SyscallPrecompile | shard, clock, identifier, two halves of the result |

In these tuples the identifier stands for the value `SyscallCode::lookup_id` of the code: its two
identifier bytes plus 2^16 times its cycle byte.

The driver also lists every other chip that receives a call, and it stops when another chip uses
these buses in any other way. The check requires nine receivers of eight values, all with the
constant zero as Linux flag, and 25 receivers of five values. It evaluates the identifier of each
receiver for every call that the chip can select, and requires the result to be the list of values
that the executor assigns to its codes with a table, each once. `tableCodes` in
[Extraction.lean](Extraction.lean) is the list of these codes.

The tuples with eight values and those with five values have kinds of their own, as have the
SyscallResult tuples and the CommitChain tuples of the [commit chain](../Syscall/README.md#theorems).
Each kind has one number of values in its scope. The [lookup check](../Balance/README.md) of a shard
therefore gives the balance of each format with no premise on the rows that the shard holds
together (`local_checked`, `chain_checked`), and the check between the shards gives `Global`
(`global_checked`).

## The model

[Model.lean](Model.lean) is a reviewed hand model of the
[Linux handlers](https://github.com/ProjectZKM/Ziren/tree/bf38a7e3c4427674ecac294372bd715228900a91/crates/core/executor/src/syscalls/precompiles/sys_linux)
of the pinned executor. It is not extracted. The check pins the digests of the handlers, of the
map from calls to handlers, of the register numbers and of the constants.

`call id a0 a1 r` is the outcome of the call with the identifier `id` when register `n` holds
`r n`. It gives the value of `$v0`, the value left in `$a3` and the other register accesses, or
`none` when the executor refuses the call.

| Call | `$v0` | `$a3` | Other accesses |
|---|---|---|---|
| `mmap`, `mmap2` with `a0` zero | HEAP | 0 | HEAP moves by `a1` rounded up to 4096 bytes |
| `mmap`, `mmap2` otherwise | `a0` | 0 | none |
| `brk` | the larger of `a0` and BRK | 0 | reads BRK |
| `clone` | 1 | 0 | none |
| `exit_group` | 0 | 0 | none |
| `fcntl` with command 3 | 0 for descriptor 0, 1 for 1 and 2 | 0 | none |
| `fcntl` with command 1 | the descriptor, for 0, 1 and 2 | 0 | none |
| `read` of descriptor 0 | 0 | 0 | none |
| `fcntl` and `read` otherwise | `0xFFFFFFFF` | 9 | none |
| `write` | `$a2` | 0 | reads `$a2` |
| seventeen calls without effect | 0 | 0 | none |

The model refuses a mapping whose start, size or end is not below `INPUT_FLOOR`, which is
`0x6B000000`, and a break that is not below it. It refuses every other identifier.

## Theorems

| Theorem | Statement |
|---|---|
| `core_row` ([Tables](Tables.lean)) | A SyscallCore row receives the eight values of one call and sends its first seven values between the shards. Both arguments are words given by their halves. It sends a result with the identifier of the call. For a Linux call it receives that result with the same arguments. For any other call it receives no result and the result that it sends is zero. |
| `table_row` | A SyscallPrecompile row receives the seven values and sends the same shard, clock and identifier with each argument joined to the field element of its word. It receives a result with the identifier of the call. When its Linux flag is set it sends that result with the halves of both arguments, and otherwise it sends none and the result is zero. |
| `linux_row` ([Linux](Linux.lean)) | A SysLinux row performs one call of the model. The model accepts the call with the identifier and the arguments of the row. The row receives the call on the Syscall bus, and the value of the model with the halves of both arguments on the SyscallResult bus. Its active Memory tuples are the register accesses of the model at the shard and the clock of the call, with the value of the model for `$a3`, HEAP, BRK and `$a2`. |
| `delivered` ([Compose](Compose.lean)) | The calls that the word chips, the SysLinux chip and the other chips of all shards receive are a permutation of the calls that the SYSCALL rows send. Each has the shard, the clock, the identifier and both arguments of its SYSCALL row. |
| `linux_call` | For the SYSCALL row of a Linux call there is exactly one SysLinux row with its shard and clock. The model accepts the call with the identifier in `$v0` and the arguments in `$a0` and `$a1`, the SYSCALL row leaves in `$v0` the value of the model, and the SysLinux row makes the register accesses of the model, among them the write of `$a3`. |
| `table_call` | A call with the table byte set that is not a Linux call is received exactly once, by a word chip or by the chip of another call. No SysLinux row and no other received call has its shard and clock. |
| `accepted_code` | The 32-bit code of every SYSCALL row is one of the ten codes that the SyscallInstrs chip handles, or the number of a Linux call that the model accepts with the arguments of the row, or a member of `tableCodes`. It has one more premise than `linux_call`, that the word chips and the other chips receive values of `tableCodes` only. |
| `distinct_calls` | No two SYSCALL rows have the same shard and clock. The premises are those of [`shard_run`](../Syscall/README.md#a-shard-is-a-run) on the State bus of every shard, that each row sends the shard that it receives, and that two shards with instruction rows have different execution shards. |
| `local_checked`, `chain_checked`, `global_checked` ([Checked](Checked.lean)) | The balance premises from the lookup checks, as described above. |

The joined argument determines the word only below the field modulus. A call with the table byte
set has both arguments below it by [`table_row`](../Syscall/README.md#theorems) of the SYSCALL
row. For a Linux call the SyscallResult tuple carries the halves, and `linux_call` is stated for
all 32-bit arguments.

### Tests

[Examples.lean](Examples.lean) holds twelve concrete SysLinux rows with the values that the model
returns, and two shards with three calls, an `mmap`, a SHA-256 extend call and a 256-bit addition.
The kernel checks that the twelve rows satisfy the premises of `linux_row` and that the two shards
satisfy every premise of `linux_call`, `table_call` and `accepted_code`. These are tests. They show that the
premises do not contradict each other for these rows and say nothing about other rows.

## Premises and scope

`linux_call` and `table_call` take these premises.

- **Rows.** `Shard.Sound` states that every row satisfies the extracted constraints of its chip
  with `is_real = 1`, and that every SYSCALL row has the
  [premises of its row theorem](../Syscall/README.md#premises-and-scope).
- **Registers.** The active Memory tuples that a SysLinux row consumes carry the values `regs` of
  `$a2`, `$a3`, BRK and HEAP as four canonical bytes. That these are the values which the registers
  have when the SYSCALL row executes is a statement about the Memory bus and is not derived.
- **Other receivers.** The word chips receive a zero Linux flag, and the other chips receive an
  identifier whose second byte is zero. For `accepted_code` both receive values of `tableCodes`.
  The check reads this from the extracted interactions, for rows that select one call. That the
  flags in some of these identifiers are 0 or 1 and that exactly one is set follows from constraints
  of those chips that are not used here.
- **Balance.** `Shard.Local` holds for every shard and `Global` holds for all shards together. The
  counts of every tuple are below the field characteristic.
- **Clocks.** No two SYSCALL rows have the same shard and clock.

Not covered:

- Rows with `is_real = 0`. That their multiplicities vanish was read from the AIR and is not
  proved here.
- What the word chips and the chips of the other calls compute, and the memory that these calls
  read or write.
- The agreement of the model with the executor, which is reviewed. The executor also refuses a
  break more than `MAX_HEAP_SIZE` above the initial one. This limit protects the prover and is
  neither in the model nor in the row. The bytes of a `write` go to the host and are not part of
  the model.
- The timestamps of the previous accesses in the Memory tuples, and the consistency of the Memory
  bus.
- Picus is trusted to specialize the AIR and to translate the constraints, and the interactions
  come from the lookups that the Rust builder records, as for the
  [step theorems](../Step/README.md#premises-and-scope).
