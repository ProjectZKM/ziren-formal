# Comparison, bitwise and left-shift rows

This target proves that SLT, SLTU, AND, OR, XOR, NOR and SLL rows write the
MIPS result. It covers the register forms on
[LtChip](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/core/machine/src/alu/lt/mod.rs),
[BitwiseChip](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/core/machine/src/alu/bitwise/mod.rs) and
[ShiftLeft](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/core/machine/src/alu/sll/mod.rs).

## Reproduction

Run these targets with the [VM prerequisites](../README.md#reproduction).

```sh
make check-vm-alu
make check-vm-alu-negative
```

The first target is part of `make check-vm`. [check.py](check.py) verifies the
Ziren archive, runs the pinned Picus extractor for the three chips and compares
the SHA-256 digest of each output. It keeps every generated declaration and
drops the generated determinism and selector proofs. The four opaque byte
relations receive the definition described below. The check also regenerates the
[source projection](Extraction.lean) and the Lookup projection, then compiles the
proofs and audits all 41 public theorems. Use `--write` when reviewing an update
of the projection.

The second target is part of `make check-all`. [negative.py](negative.py) edits
the Rust AIR at four sites, reruns the extractor and requires the named theorem to
fail. It then alters six claims or witnesses and requires an error in that theorem only.

## Theorems

`Encodes l x` states that the four limbs of `l` are bytes and that their
little-endian value is the 32-bit word `x`.

| Theorems | Statement |
|---|---|
| `slt_computes_alu`, `sltu_computes_alu` ([Lt](Lt.lean)) | Every satisfying row writes the signed or unsigned comparison of its two register operands when `op_a_0 = 0`. It writes zero for any other value of `op_a_0`. |
| `and_computes_alu`, `or_computes_alu`, `xor_computes_alu`, `nor_computes_alu` ([Bitwise](Bitwise.lean)) | The same statement for the four bitwise operations. |
| `sll_computes_alu` ([ShiftLeft](ShiftLeft.lean)) | The same statement for the shift of the first operand by the low five bits of the second. |
| `*_exists` ([Existence](Existence.lean)) | For every pair of 32-bit operands and both values of the register-zero flag, each of the seven instructions has a satisfying row with that result. |
| `bitwise_opcode`, `lt_opcode`, `sll_opcode` ([Source](Source.lean)) | A Bitwise or Lt row is padding or has one active selector. The opcode expression of its instruction frame equals the ISA number of the selected instruction. A real shift row sends the SLL number. |
| `limb_weights` | `toWord` uses the weights of the Rust `Word::reduce`. |
| `lt_sends`, `sll_sends`, `*_lookups` | The byte messages of comparison and shift rows belong to the extracted table exactly when the arithmetic conditions in the generated rows hold. Every satisfying row therefore sends table members. |
| `semantics` | The [pinned ISA](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/fv/lean4/ZirenDet/Spec/Isa.lean#L282-L307) functions equal integer comparison, multiplication by a power of two modulo 2³² and the four Boolean operations on each bit. |

The other 17 theorems are supporting lemmas in [Word](Word.lean),
[Tables](Tables.lean) and the three proof modules. `clock_table` and
`word_table` relate the remaining timestamp, register-gap and byte-range
bounds to the table in the same way.

## Lookup meaning

Picus leaves the AND, OR, XOR and NOR table relations opaque. The staged copy
defines each one as membership of the message `(operation, a, 0, b, c)` in the
[Lookup](../Lookup/README.md) table extracted from the Rust source. The proof uses
`bitwise_iff` from that component. No property of a helper relation is assumed.
A row with a suppressed write reads the table at `(0, 0)`, following the Picus
convention for a lookup with multiplicity zero.

Picus replaces the LTU lookups and the AND lookups with mask 127 by arithmetic
conditions. `lt_sends` proves that this replacement is equivalent to table
membership of the messages projected from `LtChip::eval`.

## Premises and scope

- Picus is trusted to specialize the AIR to one selector, to identify the
  ports and to translate the Rust constraints. The opcode theorems use the
  separate selector module.
- [The memory interface](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/fv/picus/src/picus_builder.rs#L648-L658)
  adds byte bounds on the register reads to the generated constraints. The comparison and shift proofs
  need them for limbs that the chip does not look up. The bitwise proofs
  take the operand bounds from the table. `register_words` in
  [Lookup](../Lookup/README.md) derives such bounds for a balanced register history.
- Table membership of each active send assumes a sound lookup argument.
- Program fetch must relate the opcode, register indices and `op_a_0` of the row
  to the instruction. A row result says nothing about which registers the program named.
- The existence theorems fix the clock, program counter, register indices and
  previous values. They do not show that the trace generator produces the row or
  that a complete trace balances its buses.
- The immediate forms use other chips and remain open, as do the right shifts.
