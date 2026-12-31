# Take2 withdrawal settlement

The first composition relates [bitvm-node at 06a5c015](https://github.com/GOATNetwork/bitvm-node/tree/06a5c0159df2d94c66c72f1e8696365521c96aee)
to [bitvm-L2-contracts at 3fff0bc2](https://github.com/GOATNetwork/bitvm-L2-contracts/tree/3fff0bc2aa2bf791a91fca0a3c4f0a695eee0a24).
A generated graph supplies **both** the transaction and its posted identifiers.
GraphData alone does not specify the transaction bytes.

## Results

[The public claims](../../Claims/Settlement.lean) quantify over graph size,
transaction identifiers and the digest function.

| Claim | Result and premises |
| --- | --- |
| `settlement_boundary` | For a successful projected call on the same posted graph, the withdrawal refers to its nonzero peg-in. The computed identifier and the SPV argument equal the graph's Take2 identifier. The call writes Claimed and Complete. The four projected outpoints agree with posted parent identifiers and the graph's slot indices. |
| `settlement_excludes` | With SPV soundness, confirmation, finality and correspondence to one single-spend history, that history contains Take2 and excludes all direct rivals classified by `bitvm_competitors`. |
| `settlement_timing` | Under those assumptions, the relative-lock and response premises of `bitvm_take2` exclude successful settlement after a timely confirmed competing spend of connector D in that history. |

The [domain](Domain.lean) interprets a successful trace of guards and writes.
[Posted and Chain](Proofs.lean) separate storage correspondence from inclusion,
depth, finality and transaction identity in the history. Authorization, SPV
acceptance and successful reward payment are external predicates. The result
assumes stable storage through external calls. It provides no guarantee of
transaction delivery, signatures, honest committee behavior, actual confirmations
or reorganization resistance.

## Source correspondence

- [build.rs](build.rs) selects the original Rust declarations via syn and
  syn-solidity. It follows the txid producers in `node/src/utils/goat_chain.rs`
  through the client GraphData conversion and checks the transaction projection,
  including the zero-locktime precondition in `crates/goat/src/transactions/take2.rs`.
- [extract.py](extract.py) follows the solc AST for the GraphData store, the
  selection in `finishWithdrawUnhappyPath`, the guards and writes in
  `_finalizeWithdraw` and the byte order in `BitvmTxParser._computeTxid`.
  The [generated data](Extraction.lean) use seven scalar field bindings,
  four transaction components and eight actions.
- [packed_eq](Proofs.lean) uses already serialized transaction components.
  Rust serialization, ABI codecs, input parsing, digest implementation,
  storage references, syntax translation and execution of external calls
  remain trusted. The scope is the zero-locktime Take2 constructor.
  The state projection omits events, gas, token balances and rollback details.

The independent interoperability test exercises two graph sizes on each of
Bitcoin, Testnet4, Signet and Regtest. The native mode regenerates all eight
[fixtures](vectors.json) from the upstream transaction graph tests and
`build_graph_data`. Each row contains GraphData and the unsigned serialized
transaction. The client [probe](src/main.rs) executes `tx_reconstruct` and
the Alloy conversions and encodes both calls. The [harness](Harness.sol)
decodes the post arguments, preloads storage and invokes the original
`finishWithdrawUnhappyPath` via its calldata. The test checks the txid and
each outpoint in Rust and Solidity. The extra outpoint checks are harness
observations. The contract itself compares the txid.

The committee, header provider and token are test doubles. A synthetic
single-leaf header exercises the actual Merkle verification path.
The harness skips posting authorization and withdraw initialization.
The raised Forge code size limit accommodates embedded calldata and
the test harness. No live chain or deployment is used.

## Reproduction

Use the project Lean and Rust toolchains, Python 3.11+, and Forge 1.5.0
at the [pinned revision](../../Projects/BitVML2Contracts/sources.py). The source staging
code checks archive and compiler digests. From the repository root run

```sh
lake env python3 Composition/BitVM/check.py
lake env python3 Composition/BitVM/check.py --native
```

Both runs compare the extracted Lean data, replay eight transactions, build
the claims and audit six theorem dependencies. The second also requires
the [BitVM native prerequisites](../../Projects/BitVMNode/BitvmGc/README.md#reproduction). Use
`--write` to regenerate the projection when reviewing a source update.
