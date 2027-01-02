# Standard ERC20 settlement schedules

This experiment asks how transaction order affects one prepared transfer
on each side of the Metis bridge. It uses the [existing deposit and
withdrawal](../ERC20/Examples.lean), each for 30 base units. The
[model](Model.lean) submits one action per transaction to the existing
[ERC20 adapter](../../../Projects/Metis/ERC20/Model.lean).

## Experiment

Begin after a successful send. Permute strict execution, non-strict
execution, recipient cancellation and two identical refund attempts.
There are 60 distinct orders per direction. Both executions use the
prepared route with delivery enabled. Cancellation is requested by the
asset recipient. Refunds use result word 2 on an enabled send route.
The simulated opening becomes available immediately after a cancellation
for the same key. Authentication and external payments are assumed to
succeed when applicable.

| Transfer | Delivery or cancellation | Refund |
| --- | --- | --- |
| Deposit | Applied origin | Accepted record |
| Withdrawal | Accepted record | Applied origin |

[Lib.Simulation](../../../Lib/Simulation.lean) generates all distinct
orders and records the post-state of every attempted transaction.
Each five-action replay then continues from its final state with two
more refund attempts. The table counts terminal transfer outcomes.
These schedules are alternatives for a single transfer.

| Observation point | Schedules | States observed since previous point | Delivered | Refunded | Cancelled and outstanding |
| --- | ---: | ---: | ---: | ---: | ---: |
| After five attempts | 120 | 600 | 80 | 36 | 4 |
| After two further refunds | 120 | 240 | 80 | 40 | 0 |

In the four pending cases both refunds preceded cancellation. The two
executions followed cancellation in either order, for each direction.
An additional refund pays once in each case. The second additional
refund always fails. Among the original 600 actions, 80 successful
non-strict skips left the projected event history unchanged. A new
cancellation changes that history without immediately moving tokens.

## Evidence

**Lean.** [Proofs.lean](Proofs.lean) relates every adapter call to one
transaction of the existing bridge. For every finite action list, every
observed prefix reconciles principal with delivered, refunded and
outstanding units. The sum of delivery and refund counts is at most one.
The proof also covers resumed schedules. For a pending recipient
cancellation on either fixture key the next successful payment consumes
the debit, and repeating the refund fails with rollback. Kernel reduction
checks the cardinality and the per-direction counts for the exact five-
and seven-action experiments. The audit covers all 13 declarations.
It permits `propext`, `Quot.sound` and `Classical.choice`. On Lean v4.37.0
the model's `Nat` bit operations depend on `Classical.choice` through
`WellFounded.fix`, so the audit no longer separates the schedule inventory.

**Contracts.** [Settlement.t.sol](Settlement.t.sol) uses the same pinned
[upstream fixture](../ERC20/README.md) as the standard transfer tests.
Foundry deploys a fresh fixture for each order. The test receives only
direction and ordered action codes. A withdrawal starts by depositing
and delivering 30 units, then burning those units. Refund attempts before
a cancellation use empty evidence. After cancellation the harness opens
the actual result slot against the synthetic anchor. Each attempted
external call records success or revert. Revert reasons are outside this
comparison. Separate external calls within one Foundry test represent
the individual attempts, without independent mined transactions.

**Balances.** The native run reads the debit, destination result, locked
counter, actual escrow token balance, representation supply and three
recipient balances. The [comparison](verify.py) independently derives
the expected readings from the Lean principal effects. The initial
observation follows the send. The seven subsequent observations include
failed attempts. Across the fixtures the comparison covers 120 initial
readings and 840 post-states. Each checks

```text
min(locked counter, escrow balance) = representation supply + outstanding
```

This equality uses an isolated standard token pair and zero unrelated
liabilities. The synthetic deployments, installed Accepted records and
Applied origins provide no evidence of production balances, finality,
timely proof availability or progress over an unbounded execution.

## Reproduction

```sh
make check-metis-settlement
make check-metis-settlement-native
```

The first command builds the Lean proofs, checks axiom reports, exports
the model and runs regression controls. The second also stages the
pinned Metis Solidity dependencies, compiling with solc 0.8.39 and
Foundry 1.11.0 on Amsterdam. The initial staging may download public
inputs. Contract execution runs offline.

The reports are `.work/metis-settlement.json` and
`.work/metis-settlement-native.json`. A source archive needs
`VERIFICATION_REVISION` set to the full commit. To select a custom
path after building the proofs, run

```sh
lake env python3 Composition/Metis/Settlement/verify.py --native --output .work/settlement.json
```

The JSON includes `verification_revision`, pinned `sources`, `summary`,
`after_retries`, `evidence` and `traces`. Each trace records its
`direction`, five `actions`, five `frames`, two `retries` and the
`expected` contract readings. Native reports also include `native`
readings. Both reading sets use `send`, `frames` and `retries` in
the same order. The model-only report marks contracts and balances
unverified. In a frame `cancelled` remains true after repayment.
`refund_verified` indicates that the current refund attempt used
the cancellation opening. The summary counts pending transfers by the
remaining outstanding amount.
