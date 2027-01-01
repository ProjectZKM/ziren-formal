# GOAT withdrawal settlement

This check relates the executable Gateway model to two independent observations
of the pinned local contracts. The first records Gateway and StakeManagement
calls for one operator. The second varies the order of withdrawals on one
posted graph and measures pegBTC movement after each attempted call.

## Reproduction

Use the repository Lean and Rust toolchains and the
[contract prerequisites](../../../Projects/BitVML2Contracts/README.md).
From the repository root run

```sh
make check-goat-settlement
```

For an archive without Git metadata, pass the full commit used to create it.

```sh
lake build +Composition.BitVM.Settlement.Schedules
lake env python3 Composition/BitVM/Settlement/check.py --revision "$REVISION"
```

The check writes `.work/goat-settlement.json` after all comparisons pass.
Schema `goat-settlement-v1` records the contract revision in `source` and
the verification repository HEAD in `verification_revision` (or the supplied
revision, otherwise `unknown`). The revision identifies a checkout, with no
claim about local changes. The report includes observation fields, raw
expected and observed rows, controls, outcome counts, per-step pegBTC and
stake balances, and the evidence scope. The `axioms` map associates every audited theorem with its
reported dependencies. The history rows, first differing
amounts and balance fields use decimal strings for lossless browser display.

## History replay

The [13-call capture](bitvm-foundry.json) was produced by
[the local Foundry harness](../History/Capture.sol). The check regenerates
the capture behind fresh proxies and requires equality with the frozen data.
[The history runner](../../../tests/BitVMHistory.lean) receives the reviewed
prestate and commands only. [The comparator](../History/replay.py) checks
the profile, ordered inputs, calldata hashes and observed outputs.

| Evidence | Verdict | First zero-based index |
| --- | --- | ---: |
| Original | Match | — |
| Add one to the observed stake lock after unlock | Mismatch | 6 |
| Swap cancellation and unlock | Unknown | 5 |
| Remove the last call | Unknown | 12 |
| Repeat the last call | Unknown | 13 |
| Change the profile version | Unknown | 0 |

The unlock control changes the observed lock from 999999999999999900 to
999999999999999901. An unsupported or incomplete history provides no
comparable execution at the indicated index.

## Schedules and proofs

Each action runs in its own atomic transaction in the model. Starting at
`Generate.start`, the opening is request, answer, peg-in, graph. The
[simulator](../../../Lib/Simulation.lean) then takes all distinct orders of
two initializations, one cancellation and two attempts to proceed.
An independent enumeration with Python permutations checks the same input set.

[The graph proofs](Proofs.lean) use the extracted Gateway semantics and
[escrow accounting](../Bridge.lean). For each reachable graph the number of
burns plus refunds is bounded by the number of escrows. A burn prevents the
graph from reaching a status that permits a second burn. Rejected transactions
preserve the counters. [The replay proofs](Schedules.lean) establish
enumeration completeness and uniqueness, ordinary Gateway reachability, and
the counter check at every transaction boundary for an arbitrary list of
the three actions after the opening. The [axiom audit](../../../tests/GoatSettlement.lean)
permits only `propext`, `Classical.choice` and `Quot.sound`.

The following frequencies are finite execution results. Each of the 30
schedules contributes five poststates, with 66 accepted and 84 rejected calls.

| Escrows | Refunds | Burns | Schedules |
| ---: | ---: | ---: | ---: |
| 1 | 0 | 1 | 18 |
| 1 | 1 | 0 | 3 |
| 2 | 1 | 1 | 3 |
| 2 | 1 | 0 | 3 |
| 1 | 0 | 0 | 3 |

Cancellation refunds the operator. A subsequent initialization on the same
graph can succeed. For example, init, cancel, init, proceed, proceed ends
with two escrows, one refund, one burn and a reverted second proceed.

## Contract evidence and limits

[The Solidity harness](Schedule.sol) uses the existing graph constructors,
proxy setup and recorded headers. Each schedule starts with a new deployment.
The calls are separate low-level calls within one Foundry test. The harness
receives only the inputs. It reports success, withdrawal and peg-in statuses,
pegBTC balances and supply, and stake storage and custody. The comparison
requires all three collateral observations to stay fixed through the five
attempts. It also requires each failed call to preserve all observed state.

For this fixture one escrow unit is 1,000,000 satoshis expressed as 10¹⁶
pegBTC base units. Measured deltas in Gateway balance, operator balance and
total supply identify escrow as `(+1, −1, 0)`, refund as `(−1, +1, 0)`, burn as
`(−1, 0, −1)` and no movement as `(0, 0, 0)` in these units. This comparison
uses differences from the post-opening balances, including the existing fee
balance. It does not infer events from action names or success flags.

The operator's pegBTC escrow, the operator's separately locked stake token,
the reward for completing a withdrawal and the user's BTC principal are
distinct. The schedules stop at the kickoff stage and establish no reward
payment, BTC principal delivery, Bitcoin finality or production chain history.
The modeled stake state of `Generate.start` is synthetic. The schedule check
compares Gateway status and event counts with the proxies and independently
checks the proxies' collateral stability. Only the separate 13-call history
compares stake amounts with Lean from its reviewed prestate.
