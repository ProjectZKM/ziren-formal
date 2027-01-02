# Standard ERC20 transfers on Metis

The [public claims](../../../Claims/MetisERC20.lean) concern a single pair of
standard ERC20 tokens with a common precision. The model uses the original
integer amount on both chains. There is no conversion to an 18-decimal
quantity. The fixture registers a six-decimal pair and transfers 30 units.
The fees of 17 and 13 go to the operations vaults separately.

## Source correspondence

The [staging script](../../../Projects/Metis/ERC20/stage.py) verifies the
archives for [metisl2/metis at 78c17d34](https://github.com/metisl2/metis/tree/78c17d3428dbe4d914fc4533866397822b3a49d2)
and [felicityin/metis at 3a67f147](https://github.com/felicityin/metis/tree/3a67f1470f8d76902b03a809a5cacabb3b6d36b9).
It requires identical contents for the contracts tree, the bridge protocol
and the bridge test vectors. The latter revision is the Metis dependency
of ProjectZKM/ziren-metis at `f7505ad2`. The check uses the three revisions
in `contracts/soldeer.lock`, solc 0.8.39 and the Amsterdam profile.

[extract.py](../../../Projects/Metis/ERC20/extract.py) reads the solc AST
with `test/FreshERC20Bridge.t.sol` as the compilation root. It checks enum
order against `spec/protocol/bridge.json` and emits
[Generated.lean](../../../Projects/Metis/ERC20/Generated.lean). The table
separates the extracted fragments from the correspondence assumptions.

| Solidity location under `contracts/contracts` | Evidence |
| --- | --- |
| `shared/bridge/Bridge.sol` and `BridgeCodec.messageID` | Extracted domain, transfer and route fields. Structural check of the message-ID preimage including the sender and payload. The message type is fixed to AssetTransfer. |
| `GenericDelivery._pending`, `_verify`, `OutboxStorage.checkCancellation` | Extracted pending, pause and route predicates, both cancellation words, source closure and the strict cutoff comparison. |
| `L1BridgeDispatcher`, `L2BridgeDispatcher`, `L1BridgeHub`, `L2Outbox` | Direction and proof class obtained from constructors and the authentication or refund calls. The requested identifiers and retained or accepted identifiers are compared in the model. |
| `Principal.payee`, `L1BridgeEscrow`, `BridgeAssetToken` | Extracted nonzero and payee expressions. AST checks of the amount arguments to mint, burn and exact transfer, and the signs and amounts of the locked counter updates. |
| `GenericDelivery._deliver`, `cancelAsset`, `GenericOutbox._refundable`, `_consume` | The [model](../../../Projects/Metis/ERC20/Model.lean) specifies the successful effects and skipping policy manually. The refunded identity reconstruction is checked structurally. The real contract tests exercise selected paths. |

The model treats addresses, unsigned integers and decoded identifiers as
natural numbers. Applying it to chain data requires canonical values within
their Solidity widths, valid deployments, unambiguous message IDs, unique
outbox nonces and stable registry bindings. The extracted shift and bitwise
OR fit a Solidity word for every uint64 cutoff. Native ETH, native METIS,
legacy assets and generic calls are outside the scope.

## Direction and ordering

| Transfer | Delivery or cancellation on the destination | Result opening for a source refund |
| --- | --- | --- |
| Ethereum to Metis | Applied L1 origin on Metis | Accepted L2 record on Ethereum |
| Metis to Ethereum | Accepted L2 record on Ethereum | Applied L1 origin on Metis |

A verified opening must bind the full transfer, including both recipients,
and the requested proof identity. For Applied the model checks the retained
origin ID and Ethereum network identity. For Accepted it checks nonzero
consensus height and record ID against the requested pair. The external
`verified` input covers finality, trusted deployments, proof validity,
root authentication or cache provenance and range membership or the
dispatcher result slot. In particular, a historical Accepted opening
requires a valid stored checkpoint. Connecting these decoded fields to
byte-level settlement proofs remains a separate obligation.

The event list stores the newest committed effect first. The send, receive
and refund observations must describe one consistent history beginning
before any tracked sends. Source admission, administrative flags, route
snapshots, dispatcher authorization and actual token calls are external.
A refund uses the authenticated result word compatible with that history.
The [trace proofs](Trace.lean) show that only a matching cancellation
can authorize a refund while the source debit remains recorded. A
recipient may cancel on a prepared route. Retirement uses a half-open
nonce window. In strict execution automatic retirement cancellation
rolls back. In non-strict execution it persists even while paused or
disabled. Replaying a delivery in non-strict mode skips the payout.

Every observed execution from an empty history satisfies the per-key path
invariant. A payout requires a prior debit. Delivery and cancellation
are exclusive. A refund follows cancellation and excludes both delivery
and another refund. Atomic execution restores the pre-transaction log
when any subcall fails.

## Accounting

[Accounting.lean](Accounting.lean) uses the shared volume theorem to
derive, for each direction,

```text
principal = delivered + refunded + outstanding
```

The outstanding amount includes cancelled transfers until payment of
their refund. To interpret the totals as the whole pair, supply a
duplicate-free and complete key list and select every equivalent
commitment of the same binding. A physical reconciliation further
requires exact transfers and supply changes over the same interval,
no unaccounted issuance, rebasing, fees or upgrades, and a consistent
allocation of any shared escrow. The two equations in `ExactFlows`
explicitly state the required changes in L1 locked units and L2 supply.
Under those equations conservation gives

```text
closing locked + opening supply
  = opening locked + closing supply + outstanding deposits + outstanding withdrawals
```

With opening supply covered by the opening counter and a closing balance
covering the closing counter, the last three liabilities fit within
`lockedPrincipal`, the minimum of the closing counter and actual balance.
A counter of 30 and a balance of 25 illustrate the need for a separate
reserve premise. This is a conditional solvency bound for an ordinary
underlying distinct from the METIS token. It supplies no attestation of
live balances, eventual delivery or availability of refund proofs.

## Reproduction

Run on Linux x86-64 with the repository Lean toolchain, Python 3.12 and curl.

```sh
make check-imports check-metis-erc20
```

Inputs are cached by digest in `.work/sources`. The check audits 24
declarations, permitting only `propext`, `Quot.sound` and
`Classical.choice` (on Lean v4.37.0 the `Nat` bit operations of the model
depend on it through `WellFounded.fix`), runs the
[examples](Examples.lean), compares regenerated Lean and exercises five
AST mutations. Foundry 1.11.0 runs offline in a fresh temporary project.
It runs the two upstream Standard tests for the round trip and retired
deposit refund. [Standard.t.sol](Standard.t.sol) adds the reverse case
with a burn, recipient cancellation, Applied opening, remint and replay.
These tests use the upstream fixture records and synthetic origins.

For a focused audit of the checked-in projection use

```sh
lake build +Claims.MetisERC20
lake env python3 Composition/Metis/ERC20/verify.py --lean-only
```

Use `python3 Composition/Metis/ERC20/verify.py --write` to regenerate
the extracted file after reviewing a pin update, then rerun the full check.
