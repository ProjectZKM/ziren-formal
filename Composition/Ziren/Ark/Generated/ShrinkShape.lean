module

/-!
# Generated: the frozen shrink shape of the pinned Ziren

Do not edit. `python3 tools/ark_stripes.py --write` regenerates this file: the rows are
the table of `shrink_shape()` in `crates/prover/src/wrap.rs`, the widths are printed by
`tools/ark/dump_shrink_widths.rs` run against `zkm-recursion-core` at the pin.
Ziren `bf38a7e3c4427674ecac294372bd715228900a91`, source digest `42b47acdee49a34cf0c9eb07a4de09d43fb86679113e24d21ddb6aea683d39e2`.

```json
{"main": 1, "name": "MemoryConst", "prep": 14, "rows": 524288}
{"main": 10, "name": "MemoryVar", "prep": 4, "rows": 262144}
{"main": 12, "name": "BaseAlu", "prep": 40, "rows": 262144}
{"main": 60, "name": "ExtAlu", "prep": 40, "rows": 262144}
{"main": 179, "name": "Poseidon2WideDeg3", "prep": 49, "rows": 262144}
{"main": 5, "name": "Select", "prep": 8, "rows": 524288}
{"main": 1, "name": "PublicValues", "prep": 10, "rows": 16}
```
-/

@[expose] public section
namespace Composition.Ziren.Ark.Generated

/-- The chips of the shrink machine: name, frozen row count, preprocessed width and main
    width. -/
def shrinkChips : List (String × Nat × Nat × Nat) := [
  ("MemoryConst", 524288, 14, 1),
  ("MemoryVar", 262144, 4, 10),
  ("BaseAlu", 262144, 40, 12),
  ("ExtAlu", 262144, 40, 60),
  ("Poseidon2WideDeg3", 262144, 49, 179),
  ("Select", 524288, 8, 5),
  ("PublicValues", 16, 10, 1)]

end Composition.Ziren.Ark.Generated
