# GOAT BitVM settlement safety

[Bridge.lean](Bridge.lean) instantiates the [shared bridge predicates](../../Lib/Bridge.lean)
for [Gateway events](Machine/Domain.lean). The [claims](../../Claims/GoatBridge.lean)
separate conclusions about a reachable contract state from conclusions that
require Bitcoin evidence.

## Event counts

A peg-in instance identifies the burn and operator reward counters. A withdrawal
graph identifies the escrow, refund and outcome counters. Both keys are local to
one modeled deployment.

| Claim | Conclusion |
|---|---|
| `goat_bridge_rewards` | For each instance, rewards ≤ burns ≤ 1. Two rewards for that instance must agree on graph and Take path. |
| `goat_bridge_prior_burn` | Whenever the latest event of a reachable prefix is a reward, an earlier event burned pegBTC for the same instance. |
| `goat_bridge_escrow` | For each graph, burns + refunds ≤ escrows. Cancellation permits another initialization on the same graph. |
| `goat_bridge_observed` | For every supported transaction trace from a valid initial state, the reward bound holds and every operator's locked stake is bounded by recorded stake. |
| `goat_bridge_distinct_bounds` | The existing storage witness has valid reward counts and two closing events on one graph. |

The escrow proof reserves one event while the withdrawal is Initialized.
Initialization records an escrow. Canceling consumes that reservation with a
refund, and proceeding consumes it with a burn. A dispute can close the graph
without returning the escrow. The inequality allows this case.

The [product executor](Execution/Proofs.lean) groups calls into atomic
transactions. The trace premise pairs each transaction with its model observation
and requires external execution evidence at each attempted command. A successful
finish flag alone cannot supply a settlement proof. Rollback restores the Gateway
and stake projections together.

## Bitcoin evidence

| Claim | Additional premises and conclusion |
|---|---|
| `goat_bridge_outcomes` | With a [ledger view](Ledger.lean) and graph coverage, each graph closes at most once across Take1, Take2 and Disproved. Every reward names the unique confirmed spend of output zero of the instance's peg-in. |
| `goat_bridge_spv` | Instantiates the view with [Gateway inclusion and parsing](GatewaySpv.lean), retaining the existing SHA-256 collision alternative. |
| `goat_bridge_response` | A confirmed competing spend of connector D within either modeled response window excludes a Take2 reward for the covered graph. |

The ledger supplies confirmation, finality, single spending and a transaction
record for each finalized identifier. The graph binds posted fields to
transaction roles and constrains inputs and parents. The SPV specialization
also needs the header oracle, byte loading, serialized transactions, rooted
blocks and proofs of the exact tree depth. The Gateway does not check that depth.
The timing result requires a [validated configuration](../../Projects/BitVMNode/BitvmGc/Timelocks/README.md),
confirmation heights, Take2 maturity enforcement and an actual confirmed
response within the stated bounds. It leaves timely inclusion and progress open.

A settlement event records an operator reward. A burn records removal of
escrowed pegBTC. StakeManagement records operator collateral. None supplies
the value or beneficiary of the Bitcoin output. Principal accounting requires
amounts, fees, destination outputs and custody reconciliation. Relating the
numeric identifiers of the executable fixture to the byte identifiers of the
SPV specialization is also a separate obligation.

## Reproduction

Run the focused examples and axiom inspection with Lean v4.37.0.

```sh
lake build +Claims.GoatBridge +Composition.BitVM.Execution.Fixture
lake env lean -DwarningAsError=true tests/GoatBridge.lean
PYTHONPATH=Composition/BitVM lake env python3 -c 'from Composition.BitVM.check import audit; audit()'
```

The [regressions](../../tests/GoatBridge.lean) include cancellation and retry,
a burn without a reward, and rollback of both contracts after a repeated proceed.
The settlement audit checks the complete declaration list and rejects extra
axioms and missing or duplicate reports. It also runs in `make check-settlement`.

## Take2 settlement history

For a reachable prefix ending in a Take2 reward, `Formal.goat_take2_history`
links the preceding Gateway events to the transaction graph and the two
response windows. A burn for this instance implies strictly more escrows
than refunds on the **burn** graph. That graph remains existential.
Cancellation followed by a new escrow is permitted. The theorem gives a
unique confirmed spender of peg-in output zero, excludes a Take1 reward
for this instance and a dispute closure on the **rewarded** graph, and
excludes any timely confirmed spend of connector D.

The ledger view, input coverage, graph bindings, valid timelock parameters
and CSV enforcement at the supplied heights are hypotheses. The theorem
neither guarantees a timely response nor assigns a BTC amount. The
protocol uses no native withdrawal observations or deployment inputs.
Run `make check-settlement` for the audit and Gateway replays and
`make check-goat-transitions-native` for the generated Foundry traces.
