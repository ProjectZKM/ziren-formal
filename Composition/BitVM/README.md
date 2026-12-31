# Withdrawal settlement

The composition relates [bitvm-node at 06a5c015](https://github.com/GOATNetwork/bitvm-node/tree/06a5c0159df2d94c66c72f1e8696365521c96aee)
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

The [happy path](../../Claims/HappySettlement.lean) has the matching claims for Take1.

| Claim | Result and premises |
| --- | --- |
| `happy_boundary` | As `settlement_boundary` with the posted Take1 identifier. The five projected outpoints are output 0 of the peg-in and outputs 0 to 3 of the posted Kickoff. |
| `happy_excludes` | Under the premises of `settlement_excludes`, the history contains Take1 and none of its direct rivals. |
| `happy_timing` | With BIP68 enforced on the [extracted sequences](../../Projects/BitVMNode/BitvmGc/Take1/README.md), a confirmed spend of any Take1 input before the connector A delay ends excludes successful happy settlement. |
| `settlement_exclusive` | If both calls satisfy the chain and correspondence premises for one single-spend history, they cannot both succeed. |

The last claim concerns one graph and rests on the Bitcoin premises. It does not
use the contract state. In the contract a second call is also rejected because
the first one leaves the Processing state, which the replay below exercises.
Two graphs that share a peg-in are outside the claim.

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
  including the zero-locktime precondition in `crates/goat/src/transactions/take1.rs` and `take2.rs`.
- [extract.py](extract.py) follows the solc AST for the GraphData store, the
  selection in `finishWithdrawUnhappyPath` and `finishWithdrawHappyPath`, the guards and writes in
  `_finalizeWithdraw` and the byte order in `BitvmTxParser._computeTxid`.
  The [generated data](Extraction.lean) use seven scalar field bindings,
  four transaction components and eight actions. The [happy-path module](Happy/Extraction.lean)
  adds the field that this entry passes to the same `_finalizeWithdraw`.
- [packed_eq](Proofs.lean) uses already serialized transaction components.
  Rust serialization, ABI codecs, input parsing, digest implementation,
  storage references, syntax translation and execution of external calls
  remain trusted. The scope is the zero-locktime Take1 and Take2 constructors.
  The state projection omits events, gas, token balances and rollback details.

The independent interoperability test exercises two graph sizes on each of
Bitcoin, Testnet4, Signet and Regtest. The native mode regenerates all eight
[Take2 fixtures](vectors.json) and eight [Take1 fixtures](Happy/vectors.json) from the upstream transaction graph tests and
`build_graph_data`. Each row contains GraphData and the unsigned serialized
transaction. The client [probe](src/main.rs) executes `tx_reconstruct` and
the Alloy conversions and encodes both calls. The [harness](Harness.sol)
decodes the post arguments, preloads storage and invokes the original
`finishWithdrawUnhappyPath` or `finishWithdrawHappyPath` via its calldata. It also
checks that the other entry rejects the transaction and that both entries reject
a settled graph. The test checks the txid and each outpoint in Rust and Solidity. The extra outpoint checks are harness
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
lake env python3 Composition/BitVM/Happy/negative.py
```

The first two runs compare the extracted Lean data, replay sixteen transactions, build
the claims and audit twelve theorem dependencies. The last one changes the pinned
Gateway source. Passing the Take2 field to the happy path must break `success_iff`,
and removing a guard or a state write must stop the extraction. The `--native` run also requires
the [BitVM native prerequisites](../../Projects/BitVMNode/BitvmGc/README.md#reproduction). Use
`--write` to regenerate the projection when reviewing a source update.
