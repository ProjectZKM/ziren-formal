# BitVM transaction graph and timelocks

The input is [bitvm-node at 06a5c015](https://github.com/GOATNetwork/bitvm-node/tree/06a5c0159df2d94c66c72f1e8696365521c96aee). The [manifest](../../../sources.json) pins the archive and the source files. Two independent Rust syntax tree traversals produce the [graph](Graph/Extraction.lean) and the [timing model](Timelocks/Generated.lean).

## Results

- [Graph](Graph/README.md) identifies the ordered graph inputs of each role and classifies all direct competitors of Take1 and Take2 for arbitrary verifier and watchtower counts. A single confirmed history cannot contain two spends of one outpoint.
- [Timelocks](Timelocks/README.md) characterizes validator acceptance, proves the eight relative delays fit the block height mask and derives bounds on confirmation times. Each of the five network defaults is accepted.
- [Take1](Take1/README.md) extracts the relative lock of the happy path. A competing spend confirmed before that lock matures [excludes Take1](../../../Claims/Take1.lean). The upstream reaction and inclusion budget meets this deadline for every accepted configuration on networks with a safety block and for every default.
- [Composition](../../../Claims/BitVM.lean) uses both projections. Assume that a spend of connector D confirms within either response budget and that Take2 respects the relative locks on D and F. Then the spend precedes the earliest possible Take2 height. The shared D input excludes Take2 in that history.

The result assumes successful construction, consistent counts and outpoint identities, single spending, correct enforcement of relative locks and the specified response and inclusion bounds. It makes no claim about signatures, script execution, transaction fees, reorganizations or eventual inclusion. The syntax translations, Rust name resolution and links to confirmation heights remain trusted.

## Reproduction

Run from the repository root with the [project tools](../../../README.md#reproduction).

```sh
make check-bitvm
make proof
make check-bitvm-rust
make check-bitvm-tla
```

The first target rebuilds the projections, audits their local theorems and checks that changing the Take2 input, the BIP68 mask or the Take1 lock invalidates the corresponding proof. The second checks the public claims and their axiom dependencies.

The Rust target uses the upstream lockfile, nightly-2026-09-17 and the Ziren guest toolchain registered as `zkm`. It runs the original transaction constructors, validator tests and the comparison between shipped Rust parameters and TLA+ constants. Each run builds in its own temporary directory because the fixture test embeds the checkout path. For offline runs, the same `CARGO_HOME` must contain the locked registry and Git dependencies of both the workspace and the nested guest build.

The TLA+ target requires Java and uses TLC 1.8.0 with the original `TransactionGraph` and `BridgeSafety` configurations. TLC checks finite instances. The Lean results quantify over the projected graph sizes and accepted configurations.
