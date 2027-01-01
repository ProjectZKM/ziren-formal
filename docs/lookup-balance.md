# Lookup balance

The row theorems about the Ziren machines assume that their buses balance: for every message, the multiplicities
sent and received sum to the same value in the field. The verifier does not check this equality. It checks a sum of
fractions at sampled challenges. This page states what the pinned verifier checks, what is proved about the step from
that check to balance, and what is still assumed.

All source references are to Ziren
[72bd054c](https://github.com/ProjectZKM/Ziren/tree/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e).

## What the verifier checks

A lookup has a kind, a list of values, a multiplicity and a scope. For one row, the
[fraction](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/pcs/src/shard_level/row_gkr/first_layer.rs#L29-L54)
of a lookup is

```text
numerator   = multiplicity                 negated for a receive
denominator = α + β[0]·kind + Σ_k β[k+1]·values[k]
```

`α` and the seed of `β` are extension field elements sampled after the traces are committed and after a
proof-of-work check. `β` is the
[equality table](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/pcs/src/zerocheck_prover.rs#L68-L89)
of the seed: entry `i` is the product over the coordinates `k` of `seed[k]` if bit `k` of `i` is set and of
`1 - seed[k]` otherwise. The seed has `⌈log2 (widest lookup + 1)⌉` coordinates. The fingerprint is therefore a
multilinear polynomial in the seed and not a sum of powers of one challenge.

The LogUp-GKR protocol reduces the sum of all fractions of a shard to one fraction for each lookup column and half.
The [verifier](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/pcs/src/shard_level/verifier.rs#L2292-L2397)
and its [recursive form](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/logup_gkr.rs#L549-L578)

1. reject a zero denominator among these outputs,
2. require the local-scope outputs to sum to minus the digest of the public-values lookups, which is zero for the
   recursion machine,
3. return the sum of the global-scope outputs.

The remaining rounds reduce the outputs to evaluations of the trace columns. Rows past the height of a chip count as
the fraction `0 / 1`.

### Lookups across shards

The pinned revision has no elliptic-curve digest. A global-scope lookup uses the same fraction with a second pair
`(α_g, β_g)`, the
[global challenge](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/pcs/src/logup_gkr.rs#L100-L123).
It is derived, after its own proof-of-work check, from a digest `h_star` that binds the global-round commitment of
every shard through a hash chain, so it is the same in every shard and is fixed after all of them are committed.
Each shard proof exposes its global sum as five base field coefficients. Compress
[adds](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/machine/compress_jagged.rs#L647-L649)
the sums of its children and the completion check
[requires](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/machine/complete.rs#L70-L72)
the total to be zero. The proofs also
[count](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/pcs/src/logup_gkr.rs#L198-L222)
the global lookups of each direction in units of 1024 and reject a count that could reach the characteristic.

The check is again a sum of fractions that must vanish at one sampled challenge, over all shards instead of one.

## What is proved

[`Lib/LogUp.lean`](../Lib/LogUp.lean) is generic in the field and in the type of messages.

- [`balance_fractions`](../Claims/Balance.lean): for fixed keys, if some key has a nonzero total multiplicity, the
  sum `Σ m / (α + key)` vanishes with nonzero denominators for fewer `α` than there are distinct keys. The sum times
  the product of the distinct denominators is a nonzero polynomial of smaller degree.
- [`balance_fingerprint`](../Claims/Balance.lean): a message with a nonzero slot below `2^d` has a zero fingerprint
  on at most `d · |F|^(d-1)` of the `|F|^d` seeds. Two distinct messages therefore collide on at most that many.
- [`balance_sound`](../Claims/Balance.lean): if some message has a nonzero total multiplicity, the check passes on
  at most `(n - 1) · (d + 1) · |F|^d` of the `|F|^(d+1)` pairs of a challenge and a seed, for `n` entries. The proof
  fixes one unbalanced message. Away from the seeds on which another message collides with it, its key stays
  unbalanced and the first bound applies.
- [`balance_complete`](../Claims/Balance.lean): entries whose totals all vanish pass wherever the denominators are
  nonzero. The check is not stronger than balance.
- [`balance_table`](../Claims/Balance.lean): the doubling loop of the equality table produces the weights used in
  the fingerprint.
- [`balance_counts`](../Claims/Balance.lean) and [`balance_exact`](../Claims/Balance.lean): multiplicities are
  field elements. For entries of multiplicity one, a vanishing total means that the message is sent and received
  equally often modulo the characteristic. If every count is below the characteristic, the sent and received lists
  are permutations of each other (`Lib.LogUp.perm_of_counts`).

Messages must be distinguished by their first `2^d` slots. A message is a kind followed by its values, and the
pinned fingerprint pads with zeros, so two lookups of one kind that differ only in trailing zero values have equal
fingerprints at every seed. The theorems take the distinction as a premise.

### Recursion machine

Every lookup of the nine recursion chips has kind `Memory`, local scope and six values, which the
[chip probe](../Projects/Ziren/ZkmRecursionCore/extractor/chips.rs) asserts. The
[model](../Projects/Ziren/ZkmRecursionCore/Model/LogUp.lean) states the check on the extracted sends and receives
of all rows, with a seed of three coordinates. It is written by hand from the sources above.

- [`machine_logup`](../Claims/Machine.lean): rows whose memory argument does not balance pass on at most
  `(n - 1) · 4 · |E|^3` of the `|E|^4` challenges, for `n` lookups and any finite field `E` with a homomorphism from
  KoalaBear. [`machine_logup_quintic`](../Claims/Machine.lean) evaluates this for `|E| = p^5` and at most `2^32`
  lookups: less than a `2^-120` fraction.
- [`machine_logup_complete`](../Claims/Machine.lean): balanced rows pass wherever the denominators are nonzero.
- [`machine_checked`](../Claims/Machine.lean) and [`lowering_checked`](../Claims/Lowering.lean) are
  `machine_memory` and `lowering_memory` with the balance premise replaced: satisfying rows that pass on more
  challenges than unbalanced rows can execute the program on one memory.

`make check-balance` builds these claims and runs [ten changes](../Projects/Ziren/ZkmRecursionCore/balance.py) of
the fingerprint weights, the signs, the slots of a message, the seed dimension and the bounds. Each must break the
named theorem.

## What remains assumed

- **The sum.** The theorems concern the sum of the fractions of all rows. That the outputs accepted by the verifier
  are these sums is the soundness of the GKR reduction, of its sumchecks and of the openings of the trace columns.
  The [shard claims](../Claims/Shard.lean) characterize the equations the recursive verifier checks and do not prove
  this. The nonzero denominators of the rows follow from the nonzero outputs only through the same reduction.
- **The challenges.** The bound counts challenges for fixed rows. That the sampled challenge is independent of the
  rows is the Fiat–Shamir step, with the committed traces absorbed before sampling. The proof-of-work bits are not
  modelled. The count is a statement about a uniform challenge and is not a bound on an adversary who retries.
- **The model.** The fractions, the kind `1`, the order of the slots and the seed dimension are read from the
  pinned sources and are not extracted. Padding rows are taken to contribute nothing.
- **The characteristic.** Balance is an equality in the field. The recursion theorems keep their premise that the
  program reads fewer times than the characteristic. For buses of unit multiplicities the premise is the bound on
  each count in `balance_exact`.
- **Other buses.** The composition is proved for the memory bus of the recursion machine. The buses of the core
  machine, the public-values lookups and the global sum across shards are instances of the same check and have no
  theorem here. Their row theorems still take balance as a premise.
