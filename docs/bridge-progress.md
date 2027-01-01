# Conditional bridge progress

The [public claims](../Claims/BridgeProgress.lean) bound the time from a given state to a principal outcome **when a specific route is available and scheduled**. Each route supplies a live network and execution evidence. Neither theorem asserts that every transfer has such a route.

## Time and finality

[Lib.BridgeProgress](../Lib/BridgeProgress.lean) uses a separate feed per request and chain. A submission tick identifies a particular attempt within that feed. A transaction mined at tick `b` updates the state at `b + 1`. Chain height is measured in blocks. Confirmation depth counts descendants of the inclusion block.

For a start tick `s`, the latest timely inclusion is `B = s + recovery + response + inclusion`. The observation deadline is `D = B + 1 + confirmation`. The extra tick accounts for the state update. These parameters are inputs, with no implied wall-clock bound on either production chain.

| Premise | Meaning |
|---|---|
| Retry | During recovery, a request is submitted within the response bound of each tick, including the recovery tick. |
| Fees and inclusion | Each attempt submitted from recovery through the response bound covers the required fee and is mined within the inclusion bound. Earlier attempts may fail. |
| Chain growth | Height is monotone and gains at least the requested depth in the confirmation interval. |
| No reorganization | Each mined attempt in scope stays canonical from its inclusion tick onward. This assumption is stronger than stability only after confirmation. |
| Contract execution | From recovery through `B`, authorization and any required transfer subcall succeed. For an action with no transfer the latter condition is vacuous. |
| Projection | A ready tick executes the selected request against the existing model. Otherwise the relevant projection is unchanged. Other keys can advance. |

`included` derives a particular submitted transaction, its inclusion tick and canonical membership at the required depth for every tick from `D` onward. It uses only network premises. `productive` finds a confirmed invocation at the initial projected state. Each contract adapter separately proves that the modeled action advances this state and that repeating it preserves the result. `progress` gives the terminal projection at `D`. Canonical inclusion persists after that bound. The state after `D` can be affected by new activity outside the segment.

## Metis Standard ERC20

[Metis progress](../Composition/Metis/ERC20/Progress.lean) starts with the local history of one decoded key containing a debit. It reuses `bridge.run`, including failed strict calls, and permits three scheduled routes.

* An authenticated and enabled prepared delivery appends exactly one delivery by the deadline.
* A prepared recipient cancellation records word 2. After confirmation and a specified relay delay, an authenticated return opening allows a source refund.
* A retired route requires the nonce below its cutoff. The refund uses the packed retirement word and a closed source route at the same cutoff.

A return route has two budgets. Its deadline is the second deadline applied to the first deadline plus the relay delay. The key projection must agree across that delay. Openings retain the existing Applied and Accepted direction checks. The caller supplies source authentication, finality, timely relay and correct cancellation-slot evidence. The theorem covers both directions and one chosen route. It assumes no competing effects on the same key beyond its schedule.

## GOAT BitVM

[GOAT progress](../Composition/BitVM/Progress.lean) distinguishes four results.

| Path | Result and limits |
|---|---|
| Committee cancellation | The extracted Gateway entry changes an initialized withdrawal to canceled, unlocks the peg-in and records one additional pegBTC escrow refund. The graph can be initialized again later. |
| Bitcoin beneficiary payment | An independently prepared payment with a graph tag and an indexed output reaches the canonical history. The positive value equals the requested gross amount less the specified deduction. The script must match the beneficiary. This branch needs network premises alone. |
| Take1 or Take2 | A processing withdrawal with a matching graph, accepted Bitcoin proof and reward payment completes. The proof constructs a Gateway `Step` using the extracted entry and records one operator reward. |
| Dispute or delay | Processing, complete and disproved statuses disable further committee refunds across arbitrary Gateway steps and retries. A disproved withdrawal can remain unresolved even with a live committee feed. |

The Bitcoin payment adapter assumes a correct association between each submitted transaction and the withdrawal, a decoded output list and faithful projection of canonical transactions into the observed history. The graph tag is external metadata. This association must distinguish the escrow cycle when a graph is reused. The proof does not infer a user receipt from the operator's Take output, rewards or burn. It supplies no evidence for choosing a transaction, fee policy, beneficiary, SPV acceptance, valid timelocks or graph correspondence on a live network. Connecting a principal accounting trace requires a separately decoded payment and reconciliation of the matching graph, escrow cycle, asset, recipient script and amount.

## Reproduction

Run `make check-bridge-progress`. The target builds both adapters and checks the [examples](../tests/BridgeProgress.lean) with Lean warnings as errors. It audits all 23 named theorems, including two test helpers, against `propext`, `Classical.choice` and `Quot.sound`.

The 19 examples include a schedule with failed early submissions, recovery at tick 2, retry at tick 3, inclusion at tick 5 and three descendants by tick 8. The projection is read at tick 9. Controls reject insufficient fees, missing retries, no inclusion, chain stalls, reorganizations, transfer failure, reversed opening directions and inconsistent payment scripts or graph tags. This finite fixture checks premise consistency. The universal proofs quantify over all feeds and traces meeting the stated conditions.
