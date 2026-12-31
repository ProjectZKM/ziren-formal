# VM circuit verification

The default `make check` requires `make check-vm`. Each target below also runs independently. Every audit checks the dependencies of the Lean theorems against the project axiom list.

| Target | Checked scope | Declarations |
|---|---|---:|
| `check-vm-addsub` | [AddSub](Audit.lean) determinism, ISA arithmetic and local witnesses | 11 |
| `check-vm-cpu` | [Jump](Ziren/ZkmCoreMachine/CPU/README.md) selection, delayed PC and state transitions | 5 |
| `check-vm-memory` | [Memory](Ziren/ZkmCoreMachine/Memory/README.md) initialization, ordering and matched local accesses | 31 |
| `check-vm-lookup` | [Lookup](Ziren/ZkmCoreMachine/Lookup/README.md) byte and range tables, registers and selected interactions | 24 |

These counts include supporting lemmas. The machine proof still requires program fetch, cross-table consistency, boundary conditions and full trace construction.

## AddSub row verification

The [VM target](../scripts/vm.py) checks the ADD and SUB specializations of
[AddSubChip::eval](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/core/machine/src/alu/add_sub/mod.rs#L196-L239).
The standalone `make proof` target checks the Lean libraries without invoking the Rust extractor.

## Reproduction

Use the [repository prerequisites](../README.md#reproduction), including the native Ziren
build dependencies. The VM target requires Cargo and the pinned Lean environment.
It has no Hax or external snippet dependency.

```sh
lake exe cache get
export RUSTUP_TOOLCHAIN=nightly-2026-09-17
make check-vm
python3 scripts/test_vm_gate.py
```

The regression test places a deliberately invalid VM archive in a temporary project. It requires the default check to stop at the VM digest error. The original checkout and its source cache remain intact.

The VM target verifies the Ziren archive against [sources.json](../sources.json), unpacks it into a
fresh directory and runs the following command there with an empty `PICUS_SNIPPET_DIR`.

```sh
cargo run --locked -p zkm-picus -- --chip AddSub --format lean --lean-out-dir "$out"
```

The raw output is checked against a reviewed SHA-256 digest and retained at
`.work/AddSub.lean`. The build uses Lean and Mathlib 4.35, the upstream ISA, field
definitions, lifting lemmas and Picus tactics. Two import lists are narrowed in the
temporary build. The field imports its required Mathlib modules and AddSub imports
`Basic` and `Tactic.Safe`. The emitted declarations and proofs are unchanged.

## Theorems

| Property | Scope |
|---|---|
| Determinism | For each opcode, two satisfying rows with equal inputs have equal outputs. Both generated `assumed` lists are empty. The selector theorem proves that both bits and their sum have the required shape. |
| [ISA agreement](Ziren/ZkmCoreMachine/AddSub.lean) | With `op_a_0 = 0`, the four output bytes encode the result of [Isa.alu](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/fv/lean4/ZirenDet/Spec/Isa.lean#L282-L288) modulo 2³². [Carry.lean](Ziren/ZkmCoreMachine/Carry.lean) lifts the constrained carries from the field to the integers. |
| [Local completeness](Ziren/ZkmCoreMachine/Existence.lean) | For every pair of 32-bit operands, each opcode admits a satisfying row with `op_a_0 = 0` and the specified result. The remaining frame fields are existentially quantified. |
| [Zero register](Ziren/ZkmCoreMachine/Zero.lean) | With `op_a_0 = 1`, all four output bytes are zero. For any two operands each opcode admits a satisfying row with this flag and destination address zero. |

The target audits all eleven results against the [repository axiom policy](../claims.toml).
The upstream `picus_safe` tactic can admit an unfinished obligation. The audit detects
that dependency even when Lean exits successfully. A negative control elaborates the
[upstream bridge](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/fv/lean4/ZirenDet/Bridge/AddSub.lean)
in a separate process and checks that both placeholder proofs depend on `sorryAx`.

## Scope and trust

The theorem statements concern generated row relations. They rely on Picus for selector
specialization, port provenance and the translation of the Rust AIR. In particular,
[the memory interface](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/fv/picus/src/picus_builder.rs#L648-L658)
adds byte bounds to register reads. Machine-level verification must justify these bounds
through the register bus and relate the destination flag to the fetched instruction.
The existence proofs choose one frame per operand pair. Arbitrary execution contexts,
trace generation and cross-chip consistency remain open.
