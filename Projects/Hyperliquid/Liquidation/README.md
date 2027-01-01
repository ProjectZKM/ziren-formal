# Isolated BTC perpetual liquidation

The [model](Model.lean) evaluates a single isolated position at one
externally observed mark. It implements the strict equity test in
[Liquidations](https://hyperliquid.gitbook.io/hyperliquid-docs/trading/liquidations)
and the isolation rule in
[Margining](https://hyperliquid.gitbook.io/hyperliquid-docs/trading/margining).
[Robust price indices](https://hyperliquid.gitbook.io/hyperliquid-docs/trading/robust-price-indices)
identifies the mark as the valuation input for unrealized PnL and liquidation.

## Units and inputs

| Input | Interpretation |
| --- | --- |
| `Position.sizeE5` | Signed integer in lots of 0.00001 BTC. Long positions are positive and shorts are negative. |
| `Position.entryE6` | Entry price in millionths of a quote unit per BTC. |
| `Position.collateralE6` | Exact rational isolated cash in millionths of a quote unit, including settled funding, fees and margin transfers. Exclude unrealized PnL. |
| `markE6` | Observed mark in the same units as entry. |
| `maintenance` | Function of absolute lot count and mark returning the exact required margin in millionths. |

The observed mainnet `meta` response for BTC reported `szDecimals = 5`
and margin table 56. The [tick and lot size rules](https://hyperliquid.gitbook.io/hyperliquid-docs/for-developers/api/tick-and-lot-size)
explain size precision. The micro-unit scale for price is an input
representation. Order tick validation and finer input rounding are outside
the model.

Use `atMark maintenance p markE6` with the margin schedule in force at the
observation. It passes `p.sizeE5.natAbs` and `markE6` to the supplied rule.
Use `liquidatable p markE6 maintenanceE6` for an independently obtained
requirement. The caller establishes the mark, the effective schedule, the
cash balance and their common valuation time.

## Results

For signed BTC quantity q, entry E, mark P and isolated cash C, the model
computes equity C + q(P − E) with exact rational arithmetic. An open
position breaches maintenance M precisely when equity is strictly below
M. Equality is safe. A zero size cannot trigger liquidation.

The [proofs](Proofs.lean) give the equity change between marks, the
collateral shortfall condition, safety under a nonnegative cash top-up
and safety when the equity increase covers the maintenance increase.
That last condition also applies across tier changes.

For an active tier with rate r and cumulative deduction d, the
[margin tier rule](https://hyperliquid.gitbook.io/hyperliquid-docs/trading/margin-tiers)
gives M = |q| P r − d. With positive size magnitude s = |q|, the two
conditional threshold theorems establish the following tests.

| Position | Rate hypothesis | Liquidatable exactly when |
| --- | --- | --- |
| Long | r < 1 | P < (s E − C − d) / (s (1 − r)) |
| Short | r ≥ 0 | P > (s E + C + d) / (s (1 + r)) |

Each equivalence assumes the tier equation holds at P. A candidate
threshold from another tier requires a fresh tier check. The observed
BTC schedule uses maximum leverage 40 through USD 150 million and 20
above it, giving marginal rates 1/80 and 1/40. At USD 200 million the
deduction of USD 1.875 million yields maintenance of USD 3.125 million.
These values supply regression inputs. The implementation accepts a
time-specific schedule.

For nonnegative maintenance, `backstopEligible` requires an unsuccessful
prior order-book attempt, an open residual position and residual equity
strictly below two thirds of maintenance. The order-book outcome is an
external observation. No result predicts fills, partial order sizes,
cooldowns, vault transfers, execution prices, rounding inside the venue
or cross-margin behavior. The proof concerns the published arithmetic
and its Lean implementation.

## Reproduction

Run `make check-hyperliquid-liquidation`. The target builds the
[public claims](../../../Claims/HyperliquidLiquidation.lean) and nine
[kernel regression groups](Boundary.lean). The [audit](check.py) checks
each of the 22 declarations against the repository axiom policy.
The tests include both signs, strict equality, changing maintenance at
the mark, one-lot PnL, sub-micro-unit collateral, a flat account,
insolvency, an upper-tier input and both backstop conditions.
