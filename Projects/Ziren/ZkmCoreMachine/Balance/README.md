# Lookup balance of the core machine

The row theorems of the core machine take the balance of a bus as a premise. This target
states the lookup checks of the core machine at
[Ziren bf38a7e3](https://github.com/ProjectZKM/Ziren/tree/bf38a7e3c4427674ecac294372bd715228900a91)
and proves that lookups which do not balance pass them on few challenges. The general
statement and its limits are in [Lookup balance](../../../../docs/lookup-balance.md#core-machine).

```sh
make check-core-balance
```

The target needs Cargo and the pinned Lean environment. It is part of `make check`.

## Extraction

The [probe](src/probe.rs) runs as an example of the pinned `zkm-picus` crate. It builds
`MipsAir::machine` and prints the kind, scope, direction and number of values of each of
the 23,462 lookups of the 72 chips. It also drives `eval_public_values` with a recording
builder and prints the six lookups of the public values of a shard. It asserts that no
shard proof holds a global lookup and that every deferred lookup is global.

The [check](check.py) renders [Shape.lean](Shape.lean) from this output and compares it
with the committed file:

- `uniform` lists each pair of a scope and a kind in which every lookup has one number of
  values. Fourteen of the fifteen pairs in use are listed. The other one is the local kind
  PrecompileChain of the hash chips.
- `publicLookups` lists the lookups of the public values.
- `globalSeedDim` is the value of `global_beta_seed_dim`.

The per-chip output is not committed.

## Model

[Model.lean](Model.lean) is written by hand from the pinned sources. The check compares
the SHA-256 digest of eleven source texts: the two fraction functions, the fraction and
the accumulation of the public lookups, the computation of both seed dimensions, the
local and global sums of the shard verifier, the deferral of global lookups and the
three places where the recursion adds the global sums and requires zero.

- A shard holds the local lookups of its rows and of its public values. The seed has
  `⌈log2 (widest + 1)⌉` coordinates for the widest lookup that its chips declare.
  `LocalAccepts` requires the table to hold the public lookups, nonzero denominators and a
  zero sum over all of them.
- `GlobalAccepts` takes the global lookups of each global proof. It requires nonzero
  denominators and the sums of the proofs to add up to zero, at one challenge with
  `globalSeedDim` coordinates.

## Theorems

| Claim | Result |
| --- | --- |
| [`core_local_padded`](../../../../Claims/CoreBalance.lean) | With no premise on the lookups, a shard whose messages, padded with zeros to the table, do not balance is accepted on at most `(n - 1) · (d + 1) · |E|^d` of the `|E|^(d+1)` pairs of a challenge and a seed. |
| [`core_local`](../../../../Claims/CoreBalance.lean) | A shard with lookups of the extracted shapes that is accepted on more pairs is balanced on every message whose kind is in `uniform`. |
| [`core_union`](../../../../Claims/CoreBalance.lean) | Adding the sums of the global proofs and requiring zero is the check on the lookups of all proofs together. |
| [`core_global_padded`](../../../../Claims/CoreBalance.lean), [`core_global`](../../../../Claims/CoreBalance.lean) | The same two statements for the global lookups of all proofs. Every global kind is in `uniform`, so `core_global` covers every global message. |
| [`core_global_shape`](../../../../Claims/CoreBalance.lean) | The cross-shard table is sized for the widest global lookup and holds every global kind. |
| [`core_bound`](../../../../Claims/CoreBalance.lean) | For `|E| = p^5`, at most `2^40` lookups and at most seven seed coordinates the bound is below a `2^-110` fraction. |

[Checked.lean](../Lookup/Checked.lean) derives the balance premises of the
[Byte and register theorems](../Lookup/README.md) from the check.

[negative.py](negative.py) applies fourteen changes to the library, the model and the
shapes, and three to the probe output. Each must break the named theorem or drop the kind
from the table.

## Premises and limits

- **Shapes of the lookups.** `Shard.Valid` and `GlobalFormed` state that the lookups of
  the rows have a kind below the characteristic and the extracted number of values. The
  probe establishes this for the lookups that the chips declare. That the fractions of a
  proof are those of declared lookups is part of the assumption on the sum.
- **Kinds with several lengths.** The fingerprint reads a missing value as zero. For a
  kind that is not in `uniform` the check enforces the balance of the padded messages
  only. The messages of PrecompileChain start with a constant that fixes their number of values,
  which these theorems do not use. [`balance_kind`](../../../../Claims/Balance.lean) gives the balance of a message
  under the premise that every entry of its kind in the check has its number of values.
- **The sum.** The theorems concern the fractions of all rows. That the outputs accepted
  by the verifier are their sums is assumed, as is the equality of the cross-shard
  challenge in all global proofs, which the hash chain over the global rounds provides.
- **The challenges.** The bound counts challenges for fixed lookups. It is not a bound on
  a prover who retries, and the proof-of-work checks are not modelled.
- **Multiplicities.** Balance is an equality in the field. The bound on the number of
  times a message is sent or received stays a premise of the theorems that need exact
  counts. The recursion counts the global lookups of a proof against the characteristic.
  That count is not modelled.
- **The values of the public lookups** are not modelled. The theorems hold for any values.
