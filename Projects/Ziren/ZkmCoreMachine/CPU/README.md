# Jump instruction rows

Run `make check-vm-cpu` with the [VM prerequisites](../README.md#reproduction). The target builds the locked `zkm-picus` on [Ziren at 0d7c47d](https://github.com/ProjectZKM/Ziren/tree/0d7c47dcfb833e0b526dcb24a2374244f17e2d16). The [checker](check.py) verifies the digest of the full Jump output. It imports the witness, constraint, relation and port declarations directly with the upstream KoalaBear field. The slices exclude the generated proof scripts. Five independent [theorems](Jump.lean) are checked against the project axiom list.

## Instruction selection

The [syntax projection](src/main.rs) reads the opcode argument passed to [the instruction frame](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/core/machine/src/control_flow/jump/air.rs#L25-L53) and resolves the [executor discriminants](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/core/executor/src/opcode.rs#L56-L58). The selector labels in the pinned Picus output correspond to columns 46–48. The top constraints imply exactly one of these cases.

| Jump | Jumpi | JumpDirect | Frame opcode |
|---|---|---|---|
| 0 | 0 | 0 | 0 (padding) |
| 1 | 0 | 0 | 27 |
| 0 | 1 | 0 | 28 |
| 0 | 0 | 1 | 29 |

## State transitions

Each specialization receives a shard, clock and delayed PC. Its sent state preserves the shard, increments the field clock by five, advances to the delayed PC and supplies a nonzero target. For Jump and Jumpi the target equals the packed B operand. For JumpDirect the theorem identifies the target with the packed result columns. The integer carry relation to the PC-relative offset is a separate obligation.

The projections trust Rust name resolution, the selector-to-witness mapping and the Picus lowering. The top and specialized rows are checked independently. Program fetch, raw instruction decoding, the relation between a selected specialization and the top witness, register bus matching, time across rows and full trace existence remain machine obligations.
