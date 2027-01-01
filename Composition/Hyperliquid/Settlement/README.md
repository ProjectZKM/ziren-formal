# BTC isolated liquidation replay

This [mainnet projection](mainnet.json) covers 25 December 2026 at
13:51:03.922 UTC through 26 December at 03:56:03.899 UTC. It follows
one isolated BTC long from its opening order through a market liquidation
and transfer to HLP Liquidator 2. All heights refer to HyperCore mainnet.
The [earlier account replay](../README.md) covers a separate position.

| HyperCore height | Public record | Observed BTC |
| --- | --- | ---: |
| 1270772945 | Buy order, 11 fills | 2.41327 |
| 1271479149 | Four market liquidation fills | −0.48265 |
| 1271479188 | Backstop transfer, trade 854500958885570 | −1.93062 |

## Reproduction

Run from the repository root with Python 3.11 or later and the repository's
Lean toolchain. The first two commands use only local files.

```sh
python3 Composition/Hyperliquid/Settlement/replay.py --json
python3 Composition/Hyperliquid/Settlement/test_replay.py
python3 Composition/Hyperliquid/Settlement/capture.py --online
```

The last command explicitly requests a fresh public comparison, which depends
on endpoint availability and retention. It never rewrites the fixture.
[Capture](capture.py) uses the official
[Explorer](https://rpc.hyperliquid.xyz/explorer) `txDetails` and
`blockDetails`, and the [Info endpoint](https://api.hyperliquid.xyz/info)
`userFillsByTime`, `userFunding`, `fundingHistory` and
`userNonFundingLedgerUpdates`. The opening and liquidation transactions
identify the account and the default liquidator. Their addresses are omitted
from the projection and recoverable from public transaction hashes.
The sample was found in the liquidator vault's public BTC fills. It was
selected for its backstop event and does not estimate population frequencies.

The offline [replay](replay.py) checks the pinned data and rule digests,
then compiles the existing [Funding](../../../Projects/Hyperliquid/Funding/Model.lean),
[Margin](../../../Projects/Hyperliquid/Margin/Model.lean) and
[Liquidation](../../../Projects/Hyperliquid/Liquidation/Model.lean) models
in a temporary directory. Lean checks 46 finite examples with
`decide +kernel`. These include the funding calculations at candidate prices,
the lot prefixes, closure, a PnL convention, margin and conditional eligibility.
Data selection, API authenticity, the Python comparisons and the connection
to the production engine remain external to these examples.

## Funding and historical prices

The 14 reported BTC quantities and funding rates match the open position
and `fundingHistory`. Recorded debits sum to **17.083779 USDC**. Each hour
is bound to the first block crossing that UTC boundary. Its timestamp
equals the time returned by both funding endpoints. The 14 windows contain
71 blocks and 41 BTC validator reports. They retain block hashes, transaction
indices, senders, transaction hashes and prices.

We test one candidate rule independently of account credits. Select the last
BTC report in transaction order from the latest earlier block with a report.
Every intervening height is recorded. Exclude submissions at the settlement
height because the application order is unknown. Apply the signed funding
formula and round toward zero in micro-USDC.

**One candidate payment matches and 13 differ.** At height 1270780442,
the candidate price 49769.3 gives −893161 micro-USDC against −892298 observed.
The only match occurs at 1270981382. The JSON report records every difference
as candidate minus observation. These are differences for a single-report
hypothesis. They do not establish a discrepancy in HyperCore.

The actual [stake-weighted oracle](https://hyperliquid.gitbook.io/hyperliquid-docs/hypercore/oracle)
is **Unknown at all 14 heights**. A complete eligible validator set, stake,
expiry and sampling order or an independently verified clearinghouse
snapshot is missing. Raw `SetGlobalAction` pairs are retained. Neither field,
a mark, a fill price nor a historical EVM block tag is used as the settlement
oracle. See the [EVM time-binding check](../Oracle/README.md).

## Liquidation and settlement

* The starting position is assumed flat. All 16 pre-fill quantities agree
  with the signed fill prefixes. The mark 48900 is observed in the liquidation
  fills on both sides and agrees with the second BTC field in the market
  action. The transfer price is 48507.2. Neither price was inferred from
  the ledger notional.
* The [published partial-liquidation rule](https://hyperliquid.gitbook.io/hyperliquid-docs/trading/liquidations)
  gives 20% for a first liquidation above 100000 USDC. Assuming no active
  cooldown, full execution of that slice and truncation to whole lots, the
  predicted 48265 lots match the four market fills. The residual 193062 lots
  match the debit, the vault's opposite fill and the liquidation ledger.
  Marked residual notional is 94407.318 USDC. The fill sequence ends flat.
* The [observed BTC schedule](../../../Projects/Hyperliquid/Margin/btc.json)
  was captured on 1 January. Its applicability in December is assumed.
  The maximum tier leverage is 40. The selected leverage, opening mark,
  actual initial margin, subsequent isolated collateral transfers and the
  original trigger remain **Unknown**. Under the separate scenario of
  collateral equal to opening fill notional divided by 40, reported opening
  fees charged once, no transfers, positive oracles and the observed positive
  rates, pre-market equity is at most 975.015623 USDC. Maintenance at the
  observed mark is 1475.1112875 USDC. This bound uses no funding debits.
* If the liquidation ledger's account value represents residual equity at
  the observed mark, 758.283833 USDC is strictly below two thirds of
  1180.091475 USDC maintenance. The backstop predicate is evaluated given an
  unsuccessful full close on the book. The ledger value is an observation
  for this conditional test. No independent cash snapshot establishes it.
* Reported fees total 123.355787 USDC. Full-precision execution cash flows
  give gross PnL of −2684.487666 USDC, **0.113630 below** the reported
  −2684.374036. Truncating the volume-weighted opening price to whole dollars
  gives 49691 and matches each close. This alternative was considered after
  observing the difference and remains an exploratory rounding hypothesis.
  The final account balance and other assets are outside the evidence.

## Out-of-sample BTC liquidation replay

Run `python3 Composition/Hyperliquid/Settlement/cohort.py` for the error
distribution, first counterexample per rule, block counts and strata.
The ordinary `test_replay.py` entry checks the pinned cohort and failure
cases. For a separate public comparison, run
`python3 Composition/Hyperliquid/Settlement/collect_cohort.py --online`.
Retention limits can prevent a later refresh. No balances, funding fees or
oracle estimates enter the PnL calculation.

[The cohort](cohort.json) starts with BTC fills in the public liquidator
vault from 1 October 2026 through 1 January 2027, using non-aggregated
`userFillsByTime` pages. Pagination advances past the last millisecond
and can lose fills at page boundaries. Among 255 distinct observed
backstops, 76 used cross margin, 3 lacked the victim fill, 12 lacked
a flat entry and 12 included other closes. The collector checks both
counterparties and the successful HyperCore `liquidate` request for isolated
asset zero at the recorded block index. It groups the preceding market
liquidations and the residual backstop with their flat-start inventory,
checks the signed size at each fill and requires a flat ending.
Each public account digest and liquidation transaction occurs once.
The rows store time, trade ID, role, starting BTC position, size and price.
The observed close PnLs are separate, in close order.

The 26 December exploratory case above remains separate. The validation
cohort comprises 151 other accounts across ten liquidation blocks on
29 November and 3–6 December. It has 131 longs and 20 shorts. There are
104 direct backstops and 47 with preceding book fills. No book-only
liquidations enter this backstop sample. Of the 151 positions, 147 fall
on two days and 62 share one block. These are distinct account histories
with correlated market shocks. The sample cannot estimate the prevalence
of any mechanism across all liquidations.

The first two candidates price each close at the original weighted average,
either exact or truncated to a micro-dollar. Both truncate gross PnL
toward zero at six decimals. The third allocates the remaining integer
entry cost pro rata in micro-USDC, rounding each cost share down. The
fourth tests the whole-dollar hypothesis from the exploratory case.
A position matches only when every close matches. Signed error is
prediction minus observation in micro-USDC.

| Candidate | Positions / 151 | Fills / 934 | Negative / positive | Error range |
|---|---:|---:|---:|---:|
| Exact average | 94 | 123 | 784 / 27 | −1080764 to 648244 |
| Micro-dollar average | 94 | 123 | 784 / 27 | −1080754 to 648244 |
| Remaining cost | 94 | 123 | 784 / 27 | −1080801 to 648253 |
| Whole-dollar average | 97 | 129 | 28 / 777 | −5725328 to 8800000 |

All four candidates have counterexamples. For example, close zero of
`0x0107ad990d3300fb0281044a409654017f00c57ea8361fcda4d058ebcc36dae5`
has errors −520, −519, −520 and +12840 respectively. This is an
empirical disagreement with candidate arithmetic. Missing prior cost
adjustments, state ordering and per-fill accounting remain unresolved.
The data do not determine the liquidation trigger or the funding oracle.

## Independent test of a tenth-dollar price grid

Exploring the 152 accounts above suggested truncating entry cost per lot.
One lot is 0.00001 BTC. An integer micro-USDC per lot corresponds to 0.1
USDC/BTC. The candidate uses the floor of remaining cost divided by lots
for each realized close. It removes the floor of the pro-rata cost share
and carries the remainder forward. For shorts it reverses the PnL sign.
The candidate was fixed before scoring the [August sample](august.json).
The earlier 152 positions are now the exploration set, where it matched
938 of 939 closes. The remaining error is −178 micro-USDC on the second
close of `0xadaeb5e92d692d88af28044a236ce9020cd100cec86c4c5a5177613bec6d0773`.

The first public liquidator-vault fills page requested for August 2026
yielded 227 isolated BTC backstops. Nine lacked a flat entry, one lacked
the victim backstop, 22 had other closes and one added size during
liquidation. The remaining 194 distinct accounts do not occur in the
exploration set. All were shorts on 19 August. The four HyperCore blocks
1115982066, 1115982136, 1115982314 and 1115982390 form a **single shock**
over about 22 seconds. This tests new accounts and a different price move.
It cannot establish performance on other shocks or book-only exits.

| Rule on the same August observations | All closes match / 194 positions | Exact / 515 fills |
|---|---:|---:|
| Exact or micro-dollar opening average | 123 | 262 |
| Remaining cost | 123 | 267 |
| Whole-dollar opening average | 131 | 342 |
| Tenth-dollar price grid | 187 | 502 |

The grid fits all 19 direct backstops and 168 of 175 book-plus-backstop
positions. Thirteen residuals remain, including three of magnitude
0.0001 micro-USDC retained at the reported precision. The largest absolute
residual is 34,109 micro-USDC. Close index 1 of
`0x086ab8a9d9a28d8a09e40442848938016a00d08f74a5ac5cac3363fc98a66774`
differs by +3,251 micro-USDC. The reported price grid is a hypothesis.
These counterexamples rule out exact agreement on the projection.

[Grid.lean](Grid.lean) proves the candidate's price bound, exact allocation
of the closed and remaining cost and zero residual basis after a full close.
The kernel reduces each projected opening basis and sequence of closes
against the Python predictions. The collector, position selection and
projection to integer units remain external. Observations are read only
for the separate empirical comparison. Run the following from the root.

```sh
python3 Composition/Hyperliquid/Settlement/grid.py
make check-hyperliquid-replay
```

The optional `grid.py --online` compares the August projection with public
endpoints subject to retention. It does not overwrite the fixture.
