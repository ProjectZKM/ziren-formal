# BTC oracle evidence at six funding blocks

The settlement price is **Unknown** at all six heights on 1 January 2027.
The public explorer reproduces every one of the 25 validator reports in
[the original replay](../mainnet.json) by transaction hash, block, time and
price. The collector reads the six block anchors. It uses no balances, funding
credits, position sizes or execution prices.

## Observations

| UTC | Funding height | Reports | BTC prices (USDT) | Stake before | Stake through |
|---|---:|---:|---:|---:|---:|
| 01:00 | 1278579364 | 18 | 49256–49274.3 | 33.58% | 35.50% |
| 02:00 | 1278629505 | 19 | 49181.3–49182.4 | 43.67% | 43.67% |
| 03:00 | 1278679448 | 19 | 49333.3–49336.7 | 48.31% | 48.31% |
| 04:00 | 1278729366 | 20 | 49224.6 | 49.41% | 49.41% |
| 05:00 | 1278779149 | 20 | 49142.4–49144 | 49.53% | 49.53% |
| 06:00 | 1278829268 | 20 | 49163.1 | 43.82% | 45.74% |

The six windows cover 267 blocks, contiguous within each window. The 116
in-window reports came from 22 distinct senders. The comparison roster has
27 active validators and was observed at 06:36:09 UTC. In all twelve scenarios
the observed senders account for less than half the comparison stake. Even
at 04:00 and 06:00, unanimous observed prices leave the median undetermined
under these assumptions.

Each observation window ends at the indicated block timestamp. It includes
reports from the preceding 3,000 ms and the target block. The immediately
preceding block outside this interval establishes the lower time boundary
and contributes no reports. The two stake columns exclude or include reports
from the target block. They use the latest observed submission per validator
in the window, with the later active set as a **sensitivity assumption**.
The reported price range describes individual submissions. It does not bound
the settlement price.

## Evidence and limits

* The [oracle specification](https://hyperliquid.gitbook.io/hyperliquid-docs/hypercore/oracle)
  describes validators publishing roughly every three seconds and a final
  stake-weighted median. A validator's BTC submission already combines
  external spot inputs. Mark prices, trade candles and individual submissions
  have different meanings.
* The [staking specification](https://hyperliquid.gitbook.io/hyperliquid-docs/hypercore/staking)
  fixes consensus stake within epochs of 100,000 consensus rounds. Only rounds
  with transactions advance execution height. A current validator summary
  cannot establish membership or stake at the six historical heights.
  Three seconds defines the observation window here. Historical eligibility,
  price expiry and the order of updates relative to funding remain unknown.
* The public explorer also returned `SetGlobalAction` near three targets.
  For example, POST `{"type":"txDetails","hash":"0x0b8e35197657842a0d07044c36567e018f004cff115aa2fcaf56e06c355b5e14"}`
  to `https://rpc.hyperliquid.xyz/explorer`. The response for height
  1278629502 has `pxs[0] = ["49182","49158"]`. The published specification
  does not identify either field with the oracle applied to the funding event
  three blocks later. The analysis assigns no weight to this action.
* The [perpetuals API](https://hyperliquid.gitbook.io/hyperliquid-docs/for-developers/api/info-endpoint/perpetuals)
  gives a current asset context. Historical funding rates contain no
  settlement oracle. The [historical data service](https://hyperliquid.gitbook.io/hyperliquid-docs/historical-data)
  describes requester-paid monthly asset context archives and node data.
  An anonymous range request for the [1 January asset context archive](https://hyperliquid-archive.s3.amazonaws.com/asset_ctxs/20270101.csv.lz4)
  returned HTTP 403 with a requester-pays notice. That response does not
  establish whether a file exists. No paid access is used.
  The [node documentation](https://github.com/hyperliquid-dex/node#readme)
  describes local state snapshots every 10,000 blocks and replica commands.
  A settlement-time clearinghouse record or independently checked state replay,
  with the historical stake and application order, could resolve this question.

## Conditional theorem

[Bounds.lean](Bounds.lean) treats prices as integer micro-USDT per BTC.
A weighted median has at most half of total stake strictly below it and at
most half strictly above it. For the observed reports, strict majorities at
or above `lo` and at or below `hi` imply that every median of every completion
with that total stake lies in `[lo, hi]`. Equal bounds force a unique price.
The denominator includes unobserved stake.

When at least half the stake is missing, `possible` constructs a completion
for **any** candidate price by placing all omitted stake at that price. This
is an information limit of the median inequalities. Historical observations
could constrain the omitted stake. No claim is made about the exchange's
actual tie convention or a deployed binary.

## Longer quote lifetimes and account credits

[The extra 431 blocks](prefixes.json) extend the same six windows to eight
seconds, preserving the original three-second suffix byte for byte in the
archive. Recomputing with a five-second cutoff gives 167 submissions and
eight seconds gives 285. In both scenarios, 22 of the 27 later validators
represent 52.356% of the comparison stake. Both produce the same intervals.

| UTC | Before target (USDT) | Including target (USDT) | Account credit (micro-USDC) |
|---|---:|---:|---:|
| 01 | 49256–49272.9 | 49256–49274.3 | 277 |
| 02 | 49181.3–49182.4 | 49181.3–49182.4 | 187 |
| 03 | 49333.3–49336.7 | 49333.3–49336.7 | 277 |
| 04 | 49224.6 | 49224.6 | 276 |
| 05 | 49142.4–49144 | 49142.4–49144 | 276 |
| 06 | 49163.1 | 49163.1 | 276 |

For each endpoint let S be the comparison weight supporting the inequality
and W the total comparison weight. The smaller of the two values of
`2*S - W - 1` gives the integer budget. By `stable_bounds`, the interval
survives if total weight grows by at most G and each supporting mass loses
at most L, with `G + 2*L` within budget. At 01 the budgets are approximately
2.137% and 3.475% of W. At the later five hours both are about 4.711%.
The historical weights and effective quote lifetimes remain unknown.

The credit check starts flat and applies six signed fills in block order
using the same independent funding history as the account replay. It derives
a short position of 45 lots at each target. For a short and nonnegative rate,
`constant_credit` proves that truncation toward zero gives the same payment
throughout an interval whenever the endpoint payments agree. All 24
conditional intervals give the recorded credits, rates and sizes for the
six events. A ledger change leaves the predictions unchanged. The narrow
three-second case remains inconclusive. Equal payments cannot identify a
unique oracle price.

## Reproduction

Run from the repository root. The normal check uses the pinned fixture
offline, checks the six theorem axiom lists and verifies both orderings at three lookbacks
per target with Lean kernel reduction. It also exercises ties, missing
stake, repeated reports by one validator, failed transactions,
malformed prices, missing blocks and altered references.

```sh
make check-hyperliquid-validator-history
mkdir -p .work
lake env python3 Composition/Hyperliquid/ValidatorHistory/check.py --json .work/validator-history.json
```

A separate opt-in refresh uses the public endpoints with no credentials.
The collector checkpoints each block. Use a fresh directory for an
independent acquisition. Reuse that directory to resume an interruption.
The rate-limited collection can take several minutes. The comparison checks
the full historical projection and recalculates the sensitivity analysis
under the new roster. It leaves the pinned data unchanged.

```sh
python3 Composition/Hyperliquid/ValidatorHistory/collect.py .work/validator-history-refresh --lookback-ms 8000
lake env python3 Composition/Hyperliquid/ValidatorHistory/check.py --sample .work/validator-history-refresh/sample.json
```

[The projection](sample.json) retains the response time and active
`[validator, stake]` from POST `{"type":"validatorSummaries"}` to
`https://api.hyperliquid.xyz/info`. Times in blocks are UTC milliseconds.
For each `blockDetails` call with `height` on the explorer endpoint,
it stores `[height, blockTime, hash, numTxs, updates]`. Each update is
`[transactionIndex, transactionHash, user, BTC]` from a successful
`validatorL1UpdateReferenceOracle` action's `oraclePxs`. The collector
checks the returned transaction count before projecting. Receipt fidelity,
endpoint authenticity and the correspondence of sender IDs to validators
remain external assumptions. A SHA-256 pin detects edits to the projection.
The JSON report records `conditionalBoundsE6` as `null` for insufficient
observed stake. Stake totals are exact integers and can exceed 2⁵³.
