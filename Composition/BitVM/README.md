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
use the contract state. The sections on the disprove path and on call sequences
extend it to the third outcome and to several graphs.

The [domain](Domain.lean) interprets a successful trace of guards and writes.
[Posted and Chain](Proofs.lean) separate storage correspondence from inclusion,
depth, finality and transaction identity in the history. Authorization, SPV
acceptance and successful reward payment are external predicates. The result
assumes stable storage through external calls. It provides no guarantee of
transaction delivery, signatures, honest committee behavior, actual confirmations
or reorganization resistance.

## Disprove path

`finishWithdrawDisproved` identifies most dispute transactions by the outpoints
they spend, because the broadcaster chooses part of them. The [claims](../../Claims/DisproveSettlement.lean)
therefore use a [ledger](Ledger.lean) of complete transactions in place of a list
of graph roles. On graph roles alone, single spending is the existing premise
(`single_record`).

| Type | Transaction that a successful call must supply |
| --- | --- |
| Disprove | Input 0 is output 0 of the indexed verifier assert and input 1 is connector D of the posted Assert. The challenge is mandatory. |
| QuickChallenge, ChallengeIncompleteKickoff | Input 0 is the guardian output 3 of the posted Kickoff. The two types have the same checks. |
| PubinDisprove | Some input is connector D and the identifier differs from the posted Take2. |
| OperatorChallengeNack | The identifier equals the indexed posted nack. |
| OperatorCommitTimeout | The identifier equals the posted commit timeout. |

A supplied challenge must spend connector A of the posted Kickoff in input 0.
The call writes Disproved for its withdrawal and leaves the peg-in record alone.

| Claim | Result and premises |
| --- | --- |
| `disprove_boundary`, `disprove_roles` | The table above, the acceptance of the identifier by the light client and the correspondence of each outpoint to a graph role. No Bitcoin premise. |
| `disprove_excludes` | Neither Take of the graph is on the ledger. This uses SPV soundness, confirmation, finality, single spending and the two parts of `Covers`. |
| `disprove_exclusive` | Neither Take call succeeds under its own `Chain` premise for a history that the ledger records. |
| `disprove_challenged` | With a supplied challenge, Take1 is excluded without the premise on parents. |
| `disprove_needs_parents` | Without a challenge that premise is needed, since Take1 shares no outpoint with the transactions of the last three types. |

`Covers.owned` states that a graph identifier fixes the graph-owned inputs in
order. `Covers.parents` states that an output of a graph transaction is spent
only after that transaction confirms. `OnGraph` relates the posted scalars and
arrays to one graph. It also requires fewer than 2^32 verifiers and verifier
assert identifiers that differ from the peg-in, both visible in the posted data.

## Call sequences

The [state machine](Machine/Domain.lean) keeps both status maps, the peg-in
identifiers, the posted data and a log of pegBTC movements and outcomes. Its
[programs](Machine/Extraction.lean) are extracted for the eight entries that do
not settle a withdrawal. The three settling entries reuse the extracted routes
above. `Reachable` admits any sequence of successful calls with any arguments.
The [claims](../../Claims/Gateway.lean) hold in every reachable state.

| Claim | Result and premises |
| --- | --- |
| `gateway_paid_once` | An instance is settled at most once over all of its graphs, and only after a burn. Storage alone. |
| `gateway_exclusive_lock` | At most one graph of an instance is Initialized or Processing, and the peg-in is Locked meanwhile. Storage alone. |
| `gateway_shared_pegin` | Two graphs posted for one Bitcoin peg-in are never both settled. A peg-in identifier must determine the instance that `_parsePegin` reads. |
| `gateway_stable`, `gateway_disprove_state` | Disproved is absorbing, posted data do not change, and a dispute writes a single status. |
| `gateway_one_outcome` | A withdrawal has at most one outcome among Take1, Take2 and Disproved. This needs the ledger premises for every posted graph. |
| `gateway_needs_ledger` | Storage alone does not give that bound. The disprove entry excludes only the Disproved status, in line with the upstream [settlement model](https://github.com/GOATNetwork/bitvm-node/blob/06a5c0159df2d94c66c72f1e8696365521c96aee/audit/tla/DisproveSettlement.tla). |
| `shared_pegin_ledger` | At most one Take among all graphs of a peg-in confirms on a single-spend ledger. |

An example in the claims file satisfies all premises together. One graph of a
shared peg-in is canceled and then disproved, and the other one settles by Take1.
Disproving a graph that does not hold the peg-in leaves it to the others.

The projection omits amounts, fees, stake, committee membership, response windows
and Bitcoin heights. Omitted guards only admit more calls. Contract upgrades,
reentrancy and progress are outside the claims.

The [GOAT bridge adapter](Bridge.md) connects these log events to the shared
settlement predicates, the ledger view and supported StakeManagement traces.

## Operator proof

The claims above say which transactions exclude which. They do not say what
the operator proved. [Operator.lean](Operator.lean) and
[the public claims](../../Claims/OperatorSettlement.lean) connect the
[assertion scripts](../../Projects/BitVMNode/Assert/README.md) with the
[operator theorems](../../Projects/BitVMNode/Circuits/README.md).

| Claim | Result and premises |
| --- | --- |
| `operator_undisputed` | With `Challengers`, `Garbled` and the relative-lock premises of `bitvm_take2`: if Take2 is in the history, the assertion extends to an accepted proof and the pubin-disprove leaf is not satisfiable with the values on Bitcoin. |
| `operator_disputed` | Under the same premises an assertion that does not extend to an accepted proof, or that the leaf can contest, meets a spend of connector D within a response budget. Take2 is not in the history, and no unhappy-path settlement succeeds under `Chain` and `Posted`. |
| `operator_assertion` | Adds `Operator.Sound` and the sizes of the setup. The signed guest public input is the committed output of a run of the operator model whose graph id, genesis, Gateway, challenge-init transaction and watchtower keys are those of the graph. The bitmap of the run has the bit of every watchtower whose acknowledgement preimage is on Bitcoin. Alternatives: a collision of SHA-256 or of the commitment. |
| `operator_settlement` | Adds the premises of `settlement_excludes` and of `circuit_operator`. A successful settlement then has the attested chain claim for the graph's genesis, the signed best block hash as its tip, the verified withdrawal leaf of the graph's Gateway and graph id, and an answered challenge for every acknowledged watchtower. |
| `operator_settlement_withdrawal` | Adds the premises of `circuit_operator_withdrawal`. The settled graph has the status Processing in a block of the EVM history that the attested state output summarizes. |

The assumptions, by name:

* **`Operator.Sound`.** An assertion that the proof system accepts comes from a
  run of the operator model with typed inputs, and its `x_d` is the
  commitment to the 96 bytes that run commits. This covers Ziren, the Groth16
  wrapper, the agreement of the operator model with the guest, and the
  correspondence between `x_d` and the committed bytes.
* **`Garbled`.** After a verifier published the labels of the asserted bits,
  a preimage of a hashlock of its final messages appears on Bitcoin only if
  the assertion extends to an accepted proof. This is soundness of the
  garbled-circuit verifier of bitvm-gc, including its setup. Nothing of it
  is modelled.
* **`Challengers`.** Two liveness assumptions. A satisfiable pubin-disprove
  leaf is spent within a response budget. Some verifier publishes its labels,
  and unless the operator opens a hashlock of that verifier, connector D is
  spent within a response budget. The second part also covers the committee's
  pre-signed Disprove and the prover-connector lock, which the claims do not
  derive from the timelock configuration.
* **Timelocks.** `validate_timelock_config`, `SingleSpend` and the BIP68
  premise `csv` on the Take2 height, as in `bitvm_take2`.
* **Setup.** The graph was built with the validated constant and with one
  acknowledgement hashlock per watchtower (`Setup`, `Sized`).

`Operator.Toy` and `operator_premises` give values for which the premises of
`operator_assertion` hold together. The results do not cover the happy path,
which involves no proof. They do not derive that a challenged watchtower is
acknowledged or answered with a nack, and bitmap bits beyond the number of
watchtowers are unconstrained. Unforgeability of the Winternitz signatures is
not used. The theorems speak about the two signed messages that are on
Bitcoin, whoever produced them.

## Gateway verifier

[GatewaySpv.lean](GatewaySpv.lean) instantiates the `verified` predicate,
the identifier and the parser of the claims above with the
[Gateway's own code](../../Projects/BitVML2Contracts/Spv/README.md).
`gateway_spv_listed` and `gateway_parsed_premise` replace the premises `spv`
and `parsed` by an oracle that tracks a list of headers (`Tracks`) and a
ledger of serialized transactions (`Serialized`), up to collisions of
SHA-256. `gateway_spv_disprove` restates `disprove_excludes` on these
premises.

Inclusion here means that the id is a transaction id of a block (`Listed`).
This needs a premise that the contract does not establish: the ids that the
call verified were accepted with a proof as long as the tree of the block is
deep (`own`, `Exact`). A Merkle path of any length is not enough. The root of
every block has the empty path, so a `depth` premise over all values with a
path would require a ledger entry whose id is a Merkle root
(`circuit_inclusion_root`). An earlier form of `gateway_spv_disprove` and of
the two `view` constructions had that premise and could not be applied to a
block of two or more transactions. The `depth` premise now speaks about the
transaction ids of the blocks that the call verified. It is not asked of
every id of every block, because the ledger spends each outpoint once and
the coinbase transactions of two blocks have the same input.
`gateway_spv_premises` exhibits a block with two transactions, a ledger of
three serialized transactions and a QuickChallenge call for which all
premises hold together, and `gateway_spv_length` shows that the root of that
block is excluded by the length premise.

The premises `depth`, `finality`, `single`, `named` and `represented`
remain. The Gateway checks no confirmation count, and the correspondence
between the ledger and Bitcoin is not something a contract observes.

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

- [entries.py](entries.py) covers the remaining entries. It resolves storage aliases
  and parser results, translates every guard and write on a projected field and
  rejects unknown writes and calls. It also checks that the eleven entries and
  `initialize` are the only functions that can write storage. The generated
  [dispute checks](Disprove/Extraction.lean) and [programs](Machine/Extraction.lean)
  are compared byte for byte.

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

A second [harness](Machine/Replay.sol) runs the production Gateway, committee, stake
and token contracts behind their proxies. Only the header provider is a double.
The [dispute fixtures](Disprove/vectors.json) come from the upstream builders with
presigned graphs, reward outputs and funding inputs. They add a second graph on the
same peg-in. Each run posts a real peg-in and both graphs. The harness then

- cancels one graph, settles the other one and disproves the canceled one,
- submits all 56 dispute transactions under each of the six types, with and without
  the challenge, and compares the result with the table above,
- presets every pair of withdraw and peg-in status, calls every entry and compares
  success and both statuses with [a table evaluated in Lean](../../tests/GatewayTable.lean).

In the first harness the committee, header provider and token are test doubles. A synthetic
single-leaf header exercises the actual Merkle verification path.
It skips posting authorization and withdraw initialization.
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
lake env python3 Composition/BitVM/Machine/negative.py
```

`make check-operator-settlement` builds the operator and Gateway verifier
claims and runs the checks of the two reviewed models.

The first two runs compare the extracted Lean data, replay the transactions, build
the claims and audit their theorem dependencies. The other two change the pinned
Gateway source. Passing the Take2 field to the happy path must break `success_iff`.
Weaker dispute checks must break `finish_refers`, and changed locks or status guards
must break `entry_inv`. Removing other guards or writes, or adding an entry, must stop
the extraction. The `--native` run also requires
the [BitVM native prerequisites](../../Projects/BitVMNode/BitvmGc/README.md#reproduction). Use
`--write` to regenerate the projection when reviewing a source update.
