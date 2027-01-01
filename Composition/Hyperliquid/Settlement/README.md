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
