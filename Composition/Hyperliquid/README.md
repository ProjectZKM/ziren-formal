# BTC mainnet replay

`make check-hyperliquid-replay` rebuilds the Lean projection and checks the
[recorded inputs](mainnet.json) offline. The [claim](../../Claims/HyperliquidReplay.lean)
relates a matched observation sequence to supported transitions of the projected
book. The generated fixture uses compiled Lean guards. Its data and execution
remain separate from the three theorem audits.

## Evidence

The public mainnet window starts on 31 December 2026 at 06:00 UTC and ends
on 1 January 2027 at 06:26:57.270 UTC. Five IOC orders filled in six parts
at HyperCore heights 1,278,214,833 through 1,278,841,016. The projection
retains order hashes and trade IDs. The public account can be recovered from
`txDetails`. Personal metadata and unrelated positions are excluded.

Run `python3 Composition/Hyperliquid/refresh.py` for an optional read-only
comparison against the public Info and Explorer endpoints while history remains
available. Concurrent snapshots use `clearinghouseState` and two
`metaAndAssetCtxs` requests, retaining only BTC fields. Current state cannot
recreate those requests. The [rules](../../Projects/Hyperliquid/rules.json)
were observed on 1 January. Applying them throughout the window assumes no
relevant change. There is no historical engine binary or account-wide cash audit.

## Results

* Starting flat is an explicit assumption. The first reported pre-fill quantity
  and all subsequent quantities are checked independently. Signed fills and
  their prices reproduce the six pre-fill quantities and realized PnL. Two
  short fills in one order realize 0.074070 USDC on the later full close.
  The book describes fills, with no order matching or partial-close logic.
* At 01:00 through 06:00 UTC the reconstructed short was 45 lots. The
  [hourly rates](../../Projects/Hyperliquid/Funding/fixtures/fundingHistory.json)
  and 25 preceding validator updates give credits of 277, 187, 277, 276, 276
  and 276 micro-USDC under truncation toward zero. All sampled prices for each
  hour give the same result. Each agrees with `userFunding`. These reports
  do not establish the final stake-weighted oracle, the exact engine rounding
  policy or an independent initial cash balance.
* For the final isolated short, the input assumptions are 40× leverage,
  margin allocated at entry and truncated to millionths, one recorded fill
  fee and no later collateral transfer. In all five comparisons the predicted
  size, entry, raw USD and low-tier liquidation price agree with the position.
  No sampled mark breached maintenance. No liquidation execution was observed.

The mark is always the first of the concurrent market requests. It is never
inferred from position value or selected for agreement. The table gives model
minus observation in micro-USDC. Neither the market responses nor the account
timestamps establish a common block. Price-sensitive conformance is therefore
**unknown** for the unsynchronized samples.

| Account timestamp (ms) | First mark | Value | PnL | Margin used |
|---|---:|---:|---:|---:|
| 1798784449207 | 49231 | 1749 | −1749 | −1749 |
| 1798784804907 | 49315 | 3180 | −3180 | −3180 |
| 1798784808842 | 49309 | 0 | 0 | 0 |
| 1798784814388 | 49309 | 265 | −265 | −265 |
| 1798784817270 | 49308.5 | 0 | 0 | 0 |

A successful regression reproduces these differences. Reversal, truncation,
missing prices, partial closes, altered credits, PnL and balances are separate
negative controls. The SHA-256 pin detects changes to the projection. Endpoint
authenticity and extraction fidelity remain external assumptions.
