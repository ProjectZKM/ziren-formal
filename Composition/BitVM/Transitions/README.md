# GOAT Gateway transition projection

The input to [the common generator](../../../tools/transitions/run.py) is [rules.json](rules.json). It is regenerated from [Run.lean](Run.lean), which executes the existing [Gateway and stake model](../Execution/Model.lean) after the [settlement opening](../Settlement/Schedules.lean). The adapter supplies inputs and reads observations. The model decides whether each action succeeds.

## Scope

The opening posts a request, answer, peg-in and graph. Graph 0 is the fixture's single posted graph. The actions Init, Cancel and Proceed use entry IDs 4, 5 and 6. Each action runs as a separate atomic call. The projection includes withdrawal and peg-in status codes, plus Gateway balance, operator balance and pegBTC supply in satoshis.

| State | Withdrawal | Peg-in | Gateway | Operator | Supply |
|---|---:|---:|---:|---:|---:|
| Ready | 0 | 2 | 10,000 | 100,000,000 | 101,000,000 |
| Initialized | 2 | 4 | 1,010,000 | 99,000,000 | 101,000,000 |
| Canceled | 3 | 2 | 10,000 | 100,000,000 | 101,000,000 |
| Processing | 1 | 4 | 10,000 | 99,000,000 | 100,000,000 |

The Lean projection fixes the fixture's post-opening balances and derives deltas from escrow, refund and burn counts at one million satoshis per movement. In particular, cancellation followed by reinitialization can return to the same projected state with a different event log. The native adapter independently reads all three raw token balances, requires exact conversion at 10¹⁰ base units per satoshi and checks that stake observations remain constant.

The exporter enumerates all 243 length-five words over the alphabet, including all shorter prefixes. It compares 1,215 poststates, rejects history-dependent results within this sample and requires a total 4 × 3 table. Every rejected step must preserve its source state. The finite table has no unbounded counters. Exhaustive TLC exploration applies to that table. Extending this particular balance projection to every contract history would require a separate proof. No user BTC delivery, Take, dispute, real chain header validation or finality is modeled in these schedules.

## Reproduction

Run these targets from the repository root.

```sh
make check-goat-transitions
make check-goat-transitions-native
lake env python3 Composition/BitVM/Transitions/tests.py --native
```

The default target compiles the existing settlement model, regenerates the snapshot in `.work/transition-goat`, compares its bytes and tests first-difference reporting. The native target additionally requires the [settlement prerequisites](../Settlement/README.md) and a pinned TLC 1.8.0 jar at `$TLA2TOOLS` or `.work/tools/tla2tools-v1.8.0.jar`. The final command independently visits all 12 source/action pairs in one proxy execution, including a repeated initialization and all rejected calls.

The native target generates Lean and TLA+ from the same table. TLC reaches 25 labeled states including the initial state, action labels and parity bit. A deliberate test mutation inverts the success observation for Proceed from Initialized. The shortest failure is Init followed by Proceed. Generated Lean, the original executor and the proxies all locate the first mismatch at zero-based index 1. The corrected trace gives `null` for all three. This control measures the comparator's sensitivity to an incorrect observation.

To rerun the two recorded traces from the native target, use

```sh
dir=.work/transition-goat
for kind in control injected; do
  lake env python3 Composition/BitVM/Transitions/adapter.py replay \
    "$dir/rules.json" "$dir/$kind.json" --native
done
```

Each generated `TlcTrace.t.sol` receives only Rust-encoded fixture calldata and the ordered actions. It deploys fresh proxies through [Replay.sol](../Machine/Replay.sol) and collects [Schedule.sol](../Settlement/Schedule.sol) logs. The light client serves fixture headers. Generated test source is retained at `.work/goat-transitions/<test-sha256>/TlcTrace.t.sol`. Both traces generate identical Solidity because their inputs agree. Their expected outputs are compared after execution. The full report and replay logs are in `.work/transition-goat`.
