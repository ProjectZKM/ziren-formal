# End-to-end bridge roadmap

The two projects share [settlement predicates](../Lib/Bridge.lean), [atomic execution](../Lib/Execution.lean) and [finite traces](../Lib/StateMachine.lean). Each adapter chooses an identity, defines its event selectors and supplies a source authorization relation. The [claim registry](../STATUS.md) records theorem statements. Protocol premises are listed in [TRUST](../TRUST.md#bridge-composition).

## Shared proof obligations

1. Preserve the transfer or checkpoint identity at every representation boundary. Include chain, direction, deployment and asset when they affect uniqueness.
2. Prove the source record is authentic and precedes the terminal action. Verify counts at each committed prefix. Equal totals at the end alone allow an unauthorized early payout.
3. Count all applicable terminal events under one identity. Prove exclusive outcomes and at most one settlement. A repeated identical event also consumes a second authorization.
4. Relate individual event counts to actual amounts in a single normalized asset. Reconcile outstanding liabilities with custody before stating solvency. A unit-weighted bound alone cannot establish reserve backing.

The shared check is `make check-bridge-core`. It builds the library, audits every theorem and checks repeated delivery, refund after delivery, mismatched identity, temporal ordering and amount examples. Protocol adapters must preserve the same observations on a rejected transaction.

## GOAT Native Bridge

The [receipt audit](../Composition/GOATNative/README.md) reconciles
withdrawal 5030 across the native GOAT contract and Bitcoin.
The 52,000 satoshi debit covers 51,643 delivered, 305 in miner fees and
52 credited to the foundation. Gas is separate. Run `make check-goat-mainnet`.
Extending this result to a period requires complete transaction coverage,
unique assignments of outputs and fees, and authenticated chain data.

## GOAT BitVM Bridge

**Path.** A Bitcoin peg-in is posted to Gateway. A withdrawal escrows pegBTC and can be canceled before processing. Processing burns the escrow. Take1, Take2 and dispute outcomes depend on the Bitcoin transaction graph and submission of the relevant proofs.

**Established.** [Graph and timing claims](../Claims/BitVM.lean) describe competing spends and response windows. [Gateway](../Claims/Gateway.lean) bounds settlement events by burns using storage invariants. A single final outcome for a withdrawal additionally requires the ledger and graph premises. [SPV](../Claims/GatewaySpv.lean) and [operator settlement](../Claims/OperatorSettlement.lean) isolate proof-depth, parsing and assertion conditions. [Stake accounting](../Projects/BitVML2Contracts/Lifecycle/Accounting.lean) concerns operator collateral.

| Stage | Acceptance criterion |
|---|---|
| Settlement safety | Instantiate the shared counts for each peg-in and graph. Connect Take and dispute events to the same ledger view and retain the storage-only counterexample. |
| Principal | Bind escrow, refund, burn, destination output and fees to actual amounts and beneficiaries. Reconcile collateral separately. Check cancellations and retries in the pinned proxies. |
| Conditional progress | Prove the outcome under explicit response, fee, inclusion and finality bounds. Exhibit the assumptions needed to exclude indefinite delay. |

Run `make check-bitvm check-settlement check-operator-settlement check-contract-proofs` for the component evidence. Local proxy and header fixtures cannot attest to production inclusion or finality.

## Metis Bridge

**Path.** An Ethereum transfer is authenticated on Metis against an Applied origin. A Metis transfer reaches Ethereum through an Accepted range and its Outbox checkpoint. A transfer may terminate by delivery or by a source refund after authenticated cancellation.

**Established.** The [settlement claims](../Claims/MetisBridge.lean) connect the typed 28 + 4 words to the Accepted checkpoint. The [verifier claims](../Claims/MetisVerifier.lean) cover the direct Groth16 and Plonk wrappers, their three public inputs and rollback at the last verification guard. The [release comparison](../Projects/ZkmContracts/README.md) shows matching verifier hashes but distinct recursion roots in the two pinned releases. An issued journal remains conditional on backend verification under the selected contract root.

| Stage | Acceptance criterion |
|---|---|
| Range and checkpoint | Pin the Rust dependencies and both Solidity consumers. Check all 28 public words and four appended program words, the configuration and selected Outbox commitment. Reject drift in field order or width. |
| Release and deployment | Establish one recursion root across the active circuit artifacts, application configuration and deployed verifier. Replay an actual aggregation proof against that deployment. |
| Delivery and cancellation | Bind each direction to the correct origin or settlement proof. Cover standard ERC20 debit, delivery, replay rejection, retirement and refund. Exclude simultaneous delivery and refund for a message. |
| Accounting | Connect message amounts to actual balance changes, custody and pending claims per asset. State unit conversion, fee, token, initialization and upgrade assumptions. Check the upstream ERC20 fixtures. |

Use `make proof` for the two encoding claims. Inspect the [upstream protocol](https://github.com/metisl2/metis/blob/78c17d3428dbe4d914fc4533866397822b3a49d2/spec/protocol/bridge.json) and [ERC20 tests](https://github.com/metisl2/metis/blob/78c17d3428dbe4d914fc4533866397822b3a49d2/contracts/test/FreshERC20Bridge.t.sol) when checking the deployed revision. ETH, native METIS, legacy routes and generic calls require separate arguments.

### Metis component checks

Run `make check-metis-bridge` for the [settlement layout and checkpoints](../Composition/Metis/README.md) and `make check-metis-erc20` for the [standard token model](../Composition/Metis/ERC20/README.md). The latter checks delivery and refund exclusivity and a conditional reserve bound. A proof that the concrete authenticated storage slots encode the same transfer identity remains open.

Run `make check-zkm-contracts check-zkm-contracts-native` for the [release comparison](../Projects/ZkmContracts/README.md) and [native contract tests](../Projects/ZkmContracts/NATIVE.md).
