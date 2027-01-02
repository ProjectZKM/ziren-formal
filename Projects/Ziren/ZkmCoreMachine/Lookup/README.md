# Local byte and register interactions

This target projects the Rust tables and selected AIR interactions at
[Ziren bf38a7e3](https://github.com/ProjectZKM/Ziren/tree/bf38a7e3c4427674ecac294372bd715228900a91).
In this revision Picus emits opaque relations for Byte and Range.
The [extractor](src/main.rs) reads the Rust AST directly with syn.
The Lean library uses the [generated projection](Extraction.lean) and
does not assume the Picus relations.

From the repository root with the pinned Lean and Rust toolchains run

```sh
lake env python3 Projects/Ziren/ZkmCoreMachine/Lookup/check.py
```

The check verifies the archive digest, compares the generated module,
compiles the proofs and audits every public theorem. `Checked` imports the
balance theorems, so `lake build` has to run first, as `make check-vm-lookup` does. Use `--write` when
reviewing an update to the pinned source.

## Theorems

| Module | Result |
| --- | --- |
| [Bytes](Bytes.lean) | The byte pair index is a bijection onto 65,536 slots. The U16 column agrees with that index. SLL, ShrCarry, LTU and MSB satisfy their arithmetic specifications. |
| [Proofs](Proofs.lean) | Range has exactly one slot per legal pair at indices 1 through 2,047. Row zero duplicates the legal pair (0,0). Range, U8Range, U16Range and four bitwise operations satisfy both directions of the table membership specification. |
| [Interactions](Interactions.lean) | Bounded modular counts imply exact multiset balance. Active sends inherit table membership. This yields the 26-bit timestamp bound, the selected bitwise result and byte bounds for checked destination words. A matched register predecessor has the same shard, address and four limbs, with a strictly earlier clock. Induction on the clock propagates byte bounds from valid boundary values and checked writes through reads. |
| [Checked](Checked.lean) | The balance premise of the Byte bus and of the register history follows from the [lookup check](../Balance/README.md) of the shard: `byte_checked` and `registers_checked`. `supported_checked`, `predecessor_checked` and `register_words_checked` are the theorems above with the check in place of balance. `fields_checked` is the premise for messages of field elements, and `program_checked` is the Program lookup of the [step theorems](../Step/README.md) from the check. |

The parameterized Range table uses the executable `MAX_RANGE_BITS = 10`.
A separate U16Range operation handles 16-bit limbs. The [sender projection](src/senders.rs)
checks the Byte tuple order and scope in `crates/pcs/src/air/builder.rs`.
It reads the timestamp and register messages from `air/memory.rs`, the
pair loop from `air/word.rs`, the R-type frame and the Bitwise send site
under `crates/core/machine/src`. Both table receivers and the selector
weights use the discriminants from `crates/core/executor/src/opcode.rs`.

## Premises and scope

- Each list represents the active interactions within one shard, expanded by
  natural multiplicity. The exact tuple counts on each side must agree
  modulo KoalaBear and each must be smaller than its modulus. The count
  bounds and the binding of preprocessed rows are protocol obligations.
- The checked theorems replace the agreement modulo KoalaBear by the premise
  that the lookup check of the shard passes on more pairs of a challenge and
  a seed than the [bound](../../../../docs/lookup-balance.md#core-machine)
  for unbalanced lookups. The check is stated on the Byte or Memory messages
  with multiplicity one next to the other entries of the shard, which must
  have other kinds, over any finite field of characteristic KoalaBear. The
  values must be canonical, and the count bounds stay premises. That the
  verifier's accepted outputs are the sums of these fractions is assumed.
- The bitwise theorem assumes a real row and one active selector. Its
  nonzero destination contributes the specified send. The zero case uses
  the separate assertion on the R-type frame. The theorem concerns one limb.
- The register theorem takes a history with bounded clocks, the field gap
  equation and its U16 send. External Memory matches supply valid words.
  An access either preserves its prior word or sends both byte-pair checks.
  This condition must be discharged for each participating writer.
  Balance alone gives neither uniqueness of a writer nor a global execution
  order across shards.
- The Rust syntax translation, finite-field lifting, trace layout, CPU gate
  activation and correspondence of emitted messages to the lists remain
  trusted. The target covers a projection of the named senders and tables.
