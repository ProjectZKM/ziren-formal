# VM circuit verification

The default `make check` requires `make check-vm`. Each target below also runs independently. Every audit checks the dependencies of the Lean theorems against the project axiom list.

| Target | Checked scope | Declarations |
|---|---|---:|
| `check-vm-addsub` | [AddSub](AddSub/README.md) determinism, ISA arithmetic and local witnesses | 11 |
| `check-vm-alu` | [SLT, SLTU, AND, OR, XOR, NOR and SLL](Alu/README.md) results, opcodes, table lookups and local witnesses | 41 |
| `check-vm-integer` | [Immediate forms, right shifts, counting, conditional moves, branches, products, division and the remaining integer instructions](Integer/README.md) with results, fetches, table lookups and local witnesses, and the results of loads, stores and jumps | 370 |
| `check-vm-step` | [Program fetch, register selection and the next program counter](Step/README.md) of the register and immediate ALU rows, the conditional branch and jump rows, the load and store rows and the multiply, divide, move, count and miscellaneous rows against one step of the ISA model | 186 |
| `check-vm-syscall` | [The SYSCALL row](Syscall/README.md) against a reviewed model of the executor: program counters, registers, the Syscall tuple, the exit code and the two digests in the public values, and the State bus of a shard as a run between the program counters in the public values | 37 |
| `check-vm-precompile` | [256-bit word precompiles](Precompile/README.md): addition, subtraction, bitwise operations, comparisons, copy, reversed copy, swap and set on the Memory messages of the row | 73 |
| `check-vm-precompile-fields` | [Base field addition and multiplication and quadratic extension addition, subtraction and multiplication](Precompile/README.md#field-operations) of the BN254 and BLS12-381 precompiles modulo the field prime. Part of `make check-all`. | 85 |
| `check-vm-receivers` | [The rows that receive a system call](Receivers/README.md): the SyscallCore and SyscallPrecompile rows, the SysLinux row against a reviewed model of the Linux calls, and the path of a call from its SYSCALL row to the one row that receives it, with the value that a Linux call returns | 88 |
| `check-vm-precompile-tower` | [Base field addition, subtraction and multiplication and quadratic extension addition, subtraction and multiplication](Precompile/README.md#field-tower-rows-on-their-messages) of the BN254 and BLS12-381 precompiles on the Memory messages of the row, with the accesses and determinism. Part of `make check-all`. | 120 |
| `check-vm-precompile-shifts` | [256-bit left, logical right and arithmetic right shift](Precompile/README.md#256-bit-shifts) by a 256-bit amount on the Memory messages of the row. Part of `make check-all`. | 98 |
| `check-vm-precompile-curves` | [256-bit modular product, 256 by 2048-bit product, Weierstrass addition, doubling and decompression and Ed25519 addition and decompression](Precompile/README.md#256-bit-products-and-curve-rows) on the Memory messages of the row. Part of `make check-all`. | 124 |
| `check-vm-cpu` | [Jump](CPU/README.md) selection, delayed PC and state transitions | 5 |
| `check-vm-memory` | [Memory](Memory/README.md) initialization, ordering, matched local accesses and consistency of reads under a balanced Memory bus | 46 |
| `check-vm-lookup` | [Lookup](Lookup/README.md) byte and range tables, registers and selected interactions, and their balance premises from the lookup check | 35 |
| `check-vm-forms` | [Readable constraints](Forms/README.md) of all extracted chips, their links to the raw extraction and the AddSub and ALU theorems on named columns | 22 |

`make check-vm-agreement` derives the [extracted relations](Agreement/README.md) from the constraints and lookups that the recursive and the native verifier evaluate. It covers 96 modules of the instruction, system call and memory chips, the ports of these modules and the messages that the step, system call and receiver theorems read, with 655 audited theorems. It also lists the cases of a row by its selector columns and proves that a row that is not real takes part in no lookup. `make check-vm-agreement-all` covers all 161 modules. The general statement is in [Claims/Agreement.lean](../../../Claims/Agreement.lean).

`make check-core-balance` extracts the shapes of all lookups of the machine and proves that [unbalanced lookups](Balance/README.md) pass the local and the cross-shard lookup check on few challenges. Its claims are in [Claims/CoreBalance.lean](../../../Claims/CoreBalance.lean).

`check-vm-decode` checks the [executor decoder and the Program table](Decode/README.md). The decoder is extracted with Hax and proved against the decoder of the MIPS model on all 2^32 words, with the two classes of words on which they differ. A model of the Program chip's trace generator then gives the table premise of single-step theorems. Its six claims are exported in [Claims/Decode.lean](../../../Claims/Decode.lean), and the check audits 138 declarations. These modules are part of the Lake build.

`check-vm-zirendet` checks the [vendored ZirenDet sources](ZirenDet/README.md) against their manifest and the pinned Ziren tree. It proves no theorem.

`check-vm-isa` is the [ISA conformance test](Isa/README.md). The kernel evaluates the vendored MIPS model on the 770 programs and 2275 instruction words of the pinned Ziren vector suite and rejects eight altered entries. It also decodes the words again with the pinned executor and compares with the committed dump. It is a test and has no declarations.

`make check-all` also runs `check-vm-rows`, a [row test](Trace/README.md) that compares the extracted Lean constraints with the Rust `eval` of every chip on real and perturbed rows. It is a test and has no declarations.

`make check-poseidon2-precompile` covers the [Poseidon2 precompile chip](Poseidon2/README.md): a real row writes the permutation of the sixteen words it reads. It does not use the Picus extraction. Lake builds it together with the recursion hash proof it reuses, and its three claims are registered in `claims.toml`, so it is a target of `make check` beside `check-vm`.

`make check-hash-precompiles` covers the [SHA-256 and Keccak precompile chips](Hash/README.md): a complete call of each syscall leaves the output of the hash function in memory, with the Keccak rounds as a premise. It does not use the Picus extraction, and its nine claims are registered in `claims.toml`.

The [legacy check](Legacy/README.md) also compares source inventories and audits three chips at two revisions. We report those results separately to avoid double counting.

These counts include supporting lemmas. The step theorems take the program lookup, the received state and the register values as premises. [`generated_table`](Step/Program.lean) derives their table premise, which contains the agreement of the decoders, from [Decode](Decode/README.md) for the generated Program trace of a program without words of the two classes named there. The syscall theorems take the same premises, and the run of a shard takes the balance of the State bus and a step theorem for every row. The receiver theorems take the constraints of the rows, the register values and the balance of the Syscall and SyscallResult buses as premises, and they derive the balance from the lookup check under a premise on the local Syscall tuples. The machine proof still requires the step of the other instruction classes, the chips of the calls other than the Linux calls, the binding of the Program table to the verifying key, cross-table consistency, the connection of consecutive shards and full trace construction. The balance of the Byte and register buses and the Program lookup follow from the lookup check. The step theorems are not restated with it, and the other row theorems are not yet composed with it.

The [shared checker](vm.py) validates import changes and theorem dependencies for
the Picus-based components. It also verifies the vendored library before any check reads it
and removes `crates/fv/lean4` from each staged Ziren checkout before the extractor runs. The standalone `make proof` target checks the Lean
libraries without invoking the Rust extractor.

## Reproduction

Use the [repository prerequisites](../../../README.md#reproduction), including the native Ziren
build dependencies. The VM target requires Cargo and the pinned Lean environment.
The legacy suite fetches the digest-pinned proof archive on its first run.

```sh
lake exe cache get
export RUSTUP_TOOLCHAIN=nightly-2026-09-17
make check-vm
python3 Projects/Ziren/ZkmCoreMachine/test_vm_gate.py
```

The regression test places a deliberately invalid VM archive in a temporary project. It requires the default check to stop at the VM digest error. The original checkout and its source cache remain intact.
