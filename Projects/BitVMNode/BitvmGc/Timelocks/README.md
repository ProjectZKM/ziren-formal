# BitVM timelock policy

Run `lake env python3 Projects/BitVMNode/BitvmGc/Timelocks/check.py` from the repository root with Cargo and
the pinned Lean environment. The check rebuilds the extractor, compares its output
byte for byte with [Generated.lean](Generated.lean), then compiles and audits thirteen
[theorems](Audit.lean) in a fresh directory.

## Extraction

The [extractor](src/main.rs) traverses the Rust syntax trees of
[TimelockConfig](https://github.com/GOATNetwork/bitvm-node/blob/06a5c0159df2d94c66c72f1e8696365521c96aee/crates/goat/src/constants.rs#L7-L16)
and the [validator](https://github.com/GOATNetwork/bitvm-node/blob/06a5c0159df2d94c66c72f1e8696365521c96aee/crates/bitvm-gc/src/timelocks.rs#L191-L304).
It extracts network dispatch, defaults, timing budgets, arithmetic, accessor functions
and successful returns. The literal loop is unrolled. Fallible calls require success
and branches that exit with `bail!` exclude their conditions. Input fields are
`Fin (2^32)`. Saturating operations and the BIP68 mask use natural-number operations
with explicit 32-bit bounds. Rust type resolution, macro semantics, the source
translation and diagnostic erasure are trusted.

## Claims and assumptions

[Policy.lean](Policy.lean) gives necessary and sufficient inequalities for acceptance
on all five networks. Every default satisfies the validator. All eight delays are
positive block counts below 65536. A zero settlement budget reserves no time.

[Maturity.lean](Maturity.lean) interprets the D and F delays under the
[Take-2 input layout](https://github.com/GOATNetwork/bitvm-node/blob/06a5c0159df2d94c66c72f1e8696365521c96aee/crates/goat/src/transactions/take2.rs#L65-L105)
and the [transaction graph model](https://github.com/GOATNetwork/bitvm-node/blob/06a5c0159df2d94c66c72f1e8696365521c96aee/audit/tla/TransactionGraph.tla#L24-L51).
The earliest joint maturity is the maximum of the two funding heights plus their
respective delays. The funding heights may occur in either order.

- After Assert, observation within one block and both responses within their action
  budgets imply that Disprove-X confirms strictly before joint maturity.
- For a commit strictly before T6 the same conclusion follows given one reaction,
  two inclusions, the prover CSV and one safety allowance.
- With a positive settlement allowance, bounded inclusion and confirmation depth
  leave the safety margin before the commit deadline. This allowance also implies
  ACK precedes commit. The timeout theorem takes phase ordering explicitly and
  checks it separately for all defaults, including Regtest.

These are arithmetic bounds on confirmation heights. Actual transaction wiring,
broadcast latency, chain inclusion, reorganization behavior and protocol liveness
are external obligations.
