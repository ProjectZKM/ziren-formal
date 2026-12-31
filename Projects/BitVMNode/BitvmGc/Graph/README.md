# Transaction graph and competing spends

The [Lean proofs](Proofs.lean) characterize direct conflicts among the 17 transaction roles in [`BitvmGcGraph`](https://github.com/GOATNetwork/bitvm-node/blob/06a5c0159df2d94c66c72f1e8696365521c96aee/crates/bitvm-gc/src/types.rs#L603-L629) and the separate [PubinDisprove input](https://github.com/GOATNetwork/bitvm-node/blob/06a5c0159df2d94c66c72f1e8696365521c96aee/crates/bitvm-gc/src/verifier/api.rs#L369-L381). The parameters $w$ and $v$ count watchtowers and verifiers. Their indexed transactions range over `Fin w` and `Fin v`.

## Results

A symbolic outpoint is a producer role paired with its output index. A direct conflict means that two distinct roles consume the same symbolic outpoint. The following table lists all direct conflicts involving Take1 or Take2 in the projection.

| Spend | Other spend | Shared outpoint |
|---|---|---|
| Take1 | Take2 | PegInConfirm 0 and Kickoff 3 |
| Take1 | Challenge | Kickoff 0 |
| Take1 | WatchtowerChallengeInit | Kickoff 1 |
| Take1 | OperatorAssert | Kickoff 2 |
| Take1, Take2 | QuickChallenge, ChallengeIncompleteKickoff | Kickoff 3 |
| Take2 | Disprove for any verifier, PubinDisprove | OperatorAssert $v$ |
| Take2 | OperatorCommitTimeout, OperatorChallengeNack for any watchtower | WatchtowerChallengeInit $2w+1$ |

The input theorems fix the order of graph-owned inputs. `unique_inputs` proves that each projected list has distinct symbolic outpoints. `take1_conflicts` and `take2_conflicts` prove the two classifications in both directions.

For a history of roles and a consistent assignment of transaction identifiers to producers, `SingleSpend` requires that no resolved outpoint occur twice across all projected inputs. Under this assumption `take1_excludes` and `take2_excludes` prohibit each pair above from appearing together in either order. This implication holds for any identifier assignment. The converse classification applies only to symbolic outpoints.

## Source correspondence

The [extractor](src/main.rs) uses `syn` to follow bindings, enumerated loops and returned fields in [`generate_bitvm_graph`](https://github.com/GOATNetwork/bitvm-node/blob/06a5c0159df2d94c66c72f1e8696365521c96aee/crates/bitvm-gc/src/operator/api.rs#L69-L325). It maps constructor arguments through the input primitives to the final `tx.input` vectors. The [index extractor](src/topology.rs) follows each output accessor into [`output_topology`](https://github.com/GOATNetwork/bitvm-node/blob/06a5c0159df2d94c66c72f1e8696365521c96aee/crates/goat/src/transactions/base.rs#L135-L317) and expands the index arithmetic. The [generated module](Extraction.lean) contains only the role type and the projected input lists.

The proof assumes successful construction, agreement of the loop counts with the counts recovered from parent outputs, in-range integer arithmetic, and preservation of outpoints through the input primitives and subsequent signing. The Rust projection and these assumptions lie outside the Lean proof. PegInConfirm and the current Prekickoff are graph roots. External funding, fee replenishment and later additions to partially assembled transactions are outside the projection. PubinDisprove denotes a spend containing the extracted input.

These results complement the [upstream wiring tests](https://github.com/GOATNetwork/bitvm-node/blob/06a5c0159df2d94c66c72f1e8696365521c96aee/crates/bitvm-gc/tests/transaction_graph_invariants.rs#L31-L139). They cover neither transaction admission nor timelocks, relay, script validity or eventual settlement.

## Reproduction

Run the following from the repository root with the pinned Lean toolchain and Cargo.

```sh
lake env python3 Projects/BitVMNode/BitvmGc/Graph/check.py
```

The checker verifies the source archive, tests constructor binding and topology resolution, compares fresh extraction with the stored module, and builds and [audits](Audit.lean) the twelve theorems in an isolated directory. Use `--write` to regenerate the module after a reviewed source update.
