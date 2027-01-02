# Standard ERC20 principal evidence

The [checker](Model.lean) reconciles independently observed transfers and
account balances with the [existing bridge](../../../Projects/Metis/ERC20/Model.lean).
It covers one ordinary ERC20 binding with common integer token units on
Ethereum and Metis. An input is a chronological list of atomic batches.
The bridge commits a whole batch or restores its pre-state.

## Observation interface

Call `Metis.ERC20.Principal.check scope batches receipts`. Supply the
following inputs independently of the expected effects.

- `Scope` identifies both source domains, the mapping commitment and
  addresses of both tokens, L1 escrow and both operations vaults. It
  includes the opening accounts, the full list of transfer keys and the
  applicable native fee for each key. The source domain and nonce must
  identify one key. Opposite directions can reuse a nonce.
- `batches` contains decoded [commands](../ERC20/README.md). Start before
  all tracked sends. A single transaction may contain several commands.
- `receipts` supplies exactly one `some Receipt` for every attempted
  transaction. Supply `none` if the observation is missing. The result,
  binding, ordered committed effects and post-transaction accounts are
  all checked. Reverts and successful skips have no committed movements.
- Every `Reading` includes the full key and effect. A transfer carries
  the token, sender, recipient and gross amount, plus independent account
  readings immediately before and after that leg. Debit observations
  measure the sender. Credits measure the actual payee. Cancellation has
  no movement. A debit also records a separate native fee and vault.

The [generated payee function](../../../Projects/Metis/ERC20/Generated.lean)
selects the delivery or refund beneficiary. Zero addresses denote mint
and burn in ERC20 transfer logs.

| Direction | Send | Delivery | Refund |
| --- | --- | --- | --- |
| Ethereum to Metis | Sender to escrow | Mint to recipient | Escrow to refund recipient |
| Metis to Ethereum | Burn from sender | Escrow to recipient | Mint to refund recipient |

## Prefix guarantees

For any accepted input and any decomposition into earlier batches,
one batch and later batches, [the public theorem](../../../Claims/MetisPrincipal.lean)
identifies the receipt at exactly that index. Its entries match all new
committed effects in order. The [account proofs](Proofs.lean) connect
the observed sender debit and beneficiary credit to the full token
amount. The fee does not reduce principal.

At each boundary the recorded locked counter and the actual underlying
balance independently reconcile to opening reserves plus deposits sent,
less withdrawals delivered and deposits refunded. Representation supply
reconciles to opening supply plus delivered deposits and refunded
withdrawals, less withdrawals sent. The checker also reconciles each
operations vault to its own opening balance and the fees on that side.

The [accounting theorem](../ERC20/Accounting.lean) then yields
the following bound at every observed prefix.

```text
supply + outstanding deposits + outstanding withdrawals
  ≤ min(locked counter, actual escrow balance)
```

The opening supply must fit under the opening locked counter, which
must fit under the opening balance. Outstanding units include cancelled
transfers awaiting refunds. The [trace invariant](../ERC20/Trace.lean)
bounds the sum of deliveries and refunds per key by one.

## Evidence and limits

`make check-metis-principal` checks 22 declarations, including nine
[kernel regression groups](Tests.lean). The [audit](check.py) permits
`propext`, `Quot.sound` and `Classical.choice`. Lean v4.37.0 defines well-founded
recursion with the last one, and the model's `|||` is built on it. `bound_identity`
does not mention that operation and is held to the first two. The tests exercise a mixed batch,
rollback, pending cancellations, altered amounts, identities, assets,
beneficiaries, fees and missing evidence.

`make check-metis-principal-native` additionally stages the pinned
[Metis contracts and toolchain](../ERC20/README.md). The
[Foundry harness](Principal.t.sol) executes a round trip, a deposit
refund and a withdrawal refund. It checks message IDs with the upstream
codec and extracts protocol and ERC20 events. The Amsterdam system
address also emits native value transfers. Native bridge fees are
measured through the appended message and the two vault balances.
The [Lean adapter](Fixture.lean) consumes three opening snapshots and
12 post-call receipts from these deployments. [Ten mutations](native.py)
of those readings must fail. Calls within one Foundry test serve as
transaction boundaries for this comparison.

The result is conditional on authenticated, complete, consistently
ordered inputs. Production use requires independently trusted message
decoding, finality, bindings, fee schedules, account observations and
proof openings. Missing receipts for supplied batches are rejected.
Omissions from both input streams require external detection. The
fixture uses installed records and origins with synthetic verification
inputs. Neither production balances nor unconditional progress follows.
The scope assumes no unrelated flows through the measured accounts,
no opening unresolved transfers, no token rebasing or transfer taxes,
and no other claims on the allocated reserve. Gas and unrelated native
payments are outside the fee ledger.
