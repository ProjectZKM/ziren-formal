# BTC perpetual margin

[Model.lean](Model.lean) computes the initial and maintenance requirements
of one standard mainnet BTC perpetual position. The caller supplies absolute
quantity in 10⁻⁵ BTC, a mark price in millionths of a quote unit per BTC,
and integer leverage. A caller with a signed position passes its absolute
size. Products retain 10⁻¹¹ quote units. Both requirements are exact Lean
rationals in millionths. This representation keeps fractions of the smallest
input price unit.

## Rules and provenance

The public [margining rules](https://hyperliquid.gitbook.io/hyperliquid-docs/trading/margining)
define opening margin using the user's selected leverage. The
[margin table](https://hyperliquid.gitbook.io/hyperliquid-docs/trading/margin-tiers)
defines the maintenance rate from the maximum leverage for the tier and
specifies a continuous deduction. The BTC table lists the first band through
150 million, with the next band strictly above it. [Contract specifications](https://hyperliquid.gitbook.io/hyperliquid-docs/trading/contract-specifications)
describe USDC margin for linear perpetuals without applying a USDC/USDT
exchange rate.

[btc.json](btc.json) retains the BTC market and linked table 56 from the
mainnet `meta` response, along with SHA-256 digests of the response and the
two rule documents. The precision is five BTC decimals. The table and
document interpretation are reviewed inputs. A live metadata comparison is
optional because unrelated markets can change the full response.

For marked notional value *N* expressed in whole quote units, the rules are

| Notional | Maximum leverage | Maintenance in quote units |
| --- | ---: | ---: |
| 0 ≤ N ≤ 150,000,000 | 40 | N / 80 |
| N > 150,000,000 | 20 | N / 40 − 1,875,000 |

The two expressions agree at the breakpoint. Above it only the excess
accrues the higher rate. Opening with a permitted integer leverage *L*
requires *N / L*. For example, one BTC at a mark of 100,000 requires
10,000 at 10x or 2,500 at 40x. Maintenance is 1,250 in either case.
At 150 million the opening requirement at 40x is 3,750,000 and maintenance
is 1,875,000. Above the breakpoint a new 40x opening returns `none`.
Mark changes on an existing position do not require resubmitting an opening.

## Interfaces and proofs

Use `import Projects.Hyperliquid.Margin.Model` and `open Hyperliquid.Margin`.

| Definition | Result |
| --- | --- |
| `notional q p` | Absolute size times mark, in 10⁻¹¹ units |
| `maxLeverage n` | Maximum opening leverage at that unrounded notional |
| `initial q p l` | `some` exact opening requirement, or `none` outside the leverage range |
| `maintenance q p` | Exact maintenance requirement, including the tier deduction |
| `maintenanceNumerator n` | Divide by `maintenanceDenominator` (8,000,000) to obtain millionths |

[Proofs.lean](Proofs.lean) proves the opening characterization, rejection
condition, tier equations, agreement at the boundary, strict increase of
maintenance with notional, and weak decrease of initial margin when the
selected leverage increases. Twice the maintenance amount is bounded by the
opening requirement for every permitted choice. [The three public claims](../../../Claims/HyperliquidMargin.lean)
summarize these results. The statements quantify over natural input units.
The boundary proof establishes the exact affine extension on that grid.

## Reproduction

```sh
make check-hyperliquid-margin
```

The offline check audits 14 declarations, accepting only `propext`,
`Classical.choice` and `Quot.sound`. The independent Python reference
uses rational arithmetic and the recursive deduction from the documentation.
It compares all 2,142 cases with Lean, including leverage 0 through 41,
positions one unit on either side of the breakpoint, and values exceeding
64-bit products. Five metadata controls cover a changed threshold, leverage,
precision, link and duplicate table.

To compare a fresh public response, run

```sh
mkdir -p .work
curl -fsS https://api.hyperliquid.xyz/info -H 'Content-Type: application/json' \
  --data '{"type":"meta"}' -o .work/hl-meta.json
lake env python3 Projects/Hyperliquid/Margin/check.py --meta .work/hl-meta.json
```

The checker requires an identical BTC projection and reports whether the
entire response digest matches. The documentation and metadata describe
a policy snapshot. This check does not attest to a historical deployment
or the venue's implementation, rounding, price formation, fills, account
collateral aggregation, fee and funding flows, transfers or liquidations.
Zero price and size exercise arithmetic boundaries. Order validity and
available collateral remain caller obligations.
