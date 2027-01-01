# Poseidon2 precompile

The chip `Poseidon2Permute` of the core machine serves the syscall that permutes
sixteen memory words in place. This component extracts the chip at
[Ziren 0d7c47dc](https://github.com/ProjectZKM/Ziren/tree/0d7c47dcfb833e0b526dcb24a2374244f17e2d16)
and proves that a real row writes the permutation of what it reads.

```sh
make check-poseidon2-precompile
make check-poseidon2-precompile-negative
```

The first target is part of `make check`. [check.py](check.py) compiles the
[driver](extractor/permute.rs) into a temporary copy of the pinned
`zkm-core-machine`, runs it and compares [Generated.lean](Generated.lean) byte for
byte. Use `--write` when reviewing an update. The second target is part of
`make check-all`. [negative.py](negative.py) changes a round constant, the order
of the output columns and the syscall code in the Rust, and three statements in
Lean, and requires the intended theorem to fail.

## Extraction

The driver takes the chip from `MipsAir::chips()` and runs its `eval` with the
symbolic builders that the machine itself uses for its
[constraints](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/pcs/src/air/machine.rs#L19-L33)
and [lookups](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/pcs/src/chip.rs#L133-L166).
It prints the 553 constraints over the 585 main columns and every lookup with its
kind, values and multiplicity. The printer is shared with the
[recursion chip probe](../../ZkmRecursionCore/extractor/chips.rs). The driver
requires that the chip has no preprocessed columns, no extension constraints, no
lookup of global scope and no lookup deferred to a global proof.

The [readable form](../Forms/Constraints/Poseidon2Permute.lean) of the Picus
extraction names the column ranges and has no constraints for this chip, because
its raw module exceeds the size of a Lean structure. The columns used below are
`is_real` at 584, the input state at 0 to 15, the output state at 163 to 178,
and for word `i` the four limbs of the previous value at `344 + 13 i` and of the
new value at `348 + 13 i`.

## Theorems

| Claim | Result |
| --- | --- |
| [`poseidon2_precompile_memory`](../../../../Claims/Poseidon2.lean) | The memory lookups of a row are sixteen sends of the previous words with their earlier times and sixteen receives of the new words at the time of the row, at the addresses `state_addr + 4 i`. The row also receives its syscall with code 48. |
| [`poseidon2_precompile_row`](../../../../Claims/Poseidon2.lean) | On a row with `is_real = 1` that satisfies every constraint, the sixteen new words are, as field elements `l0 + 256 l1 + 65536 l2 + 16777216 l3`, the permutation of the sixteen previous words. |
| [`poseidon2_precompile_words`](../../../../Claims/Poseidon2.lean) | If in addition every byte lookup of the row with nonzero multiplicity is a row of the byte table, all thirty-two words are integers below the characteristic, and each new word is the canonical value of the permutation of the previous words. |

The permutation is the [reference](../../ZkmRecursionCore/Spec/Hash.lean) of the
recursion hash chip with the same extracted constants. Both AIRs read the table
`RC_16_30_U32`. The comparison of that reference with the host permutation is the
[test on seven inputs](../../../../TRUST.md#recursion-machine-rows).

## Premises and scope

- **Byte table.** The premise of the third claim is stated as `ByteFacts`: a
  range lookup `[4, 0, 0, b, c]` has operands below 256, and a comparison
  `[6, 1, 0, b, c]` has `b` below `c`. Both hold for the rows of the
  [byte table](../Lookup/README.md). That the lookups of a row are table rows is
  the soundness of the byte bus and is not proved here.
- **Memory.** The claims describe the messages of one row. That the previous
  words are the current content of memory, and that later reads see the new
  words, is the memory argument of the core machine and is not composed here.
- **Syscall.** The row receives the syscall message with its address. That the
  CPU sends this message for the instruction, and that the address is aligned
  and in range, is not used and not proved here. The constraints on the address
  words, the timestamps and the pointer range are extracted and not modelled.
- **Rows that are not real.** Nothing is claimed for `is_real = 0`. The round
  constraints are not gated by `is_real`, so the output columns of such a row are
  still the permutation of its input columns.
- The extraction trusts the Rust printer and the symbolic builders. The C++
  trace path behind the `sys` feature and trace generation are not covered.
