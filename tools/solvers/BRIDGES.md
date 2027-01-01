# Bridge transition obligations

[Bridge queries](bridge_queries.py) consume one finite rule table from
an executor at a time. Each normal query selects an arbitrary source and
action, applies the exported transition relation, and applies it again
from the resulting state with the same action. The solver searches for
a violation of the balance equations, status changes, acceptance conditions
or retry behavior. The table must contain exactly one row for every
source and action. The two profiles fix the indexing, observation names
and action arguments used by the arithmetic specification.

| Projection | Input | Source and action pairs | Normal | Deliberate changes |
| --- | --- | ---: | ---: | ---: |
| GOAT | [Gateway table](../../Composition/BitVM/Transitions/rules.json) | 12 | 1 UNSAT | 5 SAT |
| Metis | [ERC20 table](../../Composition/Metis/Transitions/rules.json) | 16 | 1 UNSAT | 6 SAT |

## GOAT

The opening for graph 0 has 10,000 satoshis at the Gateway, 100,000,000
at the operator and pegBTC supply of 101,000,000. The difference of
990,000 between supply and the sum of those two balances stays fixed.

- Init moves 1,000,000 satoshis from the operator to the Gateway and
  binds the peg-in. A canceled withdrawal may initialize again.
- Cancel returns the full amount and releases the binding.
- Proceed removes the escrowed amount and reduces supply by the same
  amount. Processing retains the peg-in binding.

A rejected action preserves the state. An immediate identical retry
always rejects in this profile. The changes transfer one satoshi too
little while preserving the balance sum, swap Cancel or Proceed outcomes
individually, change state on rejection, or accept a second Proceed.

## Metis

Each direction starts after one successful send of 30 standard token
units. The underlying adapter checks that both directions have the same
projection. Delivered, refunded and outstanding units sum to 30, and
delivery and refund are mutually exclusive. Cancellation keeps all
principal outstanding until a refund succeeds. Both execution modes can
deliver a pending transfer. Non-strict execution also succeeds without
changing state after cancellation or settlement. Every immediate retry
preserves the state. Only non-strict retries succeed.

The changes deliver 29 units while retaining one outstanding, pay on
cancellation, permit a refund before cancellation, change state on
rejection, reject a non-strict skip, or accept a second refund.

## Evidence

Use the [solver environment](README.md). Pass a decoded table to
`cases(rules)` and bind that same table to `replay(rules, case, values)`
when calling `runner.linear`. The normal cases cover all cells. Each
deliberate change restricts the starting pair to a path exhibiting that
fault. A SAT witness records the source, action, two verdicts, intermediate
and final states, and all five observations at each of the three states.
Replay checks every integer against the supplied relation and reconstructs
the fixture balances and permitted outcomes independently in Python.

The obligations cover the exported profiles and one immediate retry.
An UNSAT answer applies to the encoded disagreement. It supplies no
independent proof of source correspondence, chain observations, hidden
state equivalence, payout finality or liveness. A SAT result for an
intentional change tests the checker and its witness handling.
