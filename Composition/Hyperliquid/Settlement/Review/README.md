# BTC isolated liquidation review

Run from the repository root with the pinned Lean toolchain and Python 3.12.

```sh
review=Composition/Hyperliquid/Settlement/Review
python3 "$review/test_review.py"
python3 "$review/pnl.py" --json /tmp/gross.json
```

The [cohort](../README.md) and [supplement](sample.json) reproduce 148 positions
from 179 distinct isolated BTC backstop hashes. We match the opposite leg on
time, price, size, trade ID, action hash, liquidation metadata and side. Starting
at the last flat entry, require unique ordered fills, consistent start sizes,
one account and monotone reductions. The supplement includes two ordinary
reductions omitted by the earlier screen. Its exclusion ledger identifies
12 missing flat entries, 8 reopenings, 6 other liquidated accounts, 3 unmatched
counterfills, one inconsistent start and one reversal.

The offline check fixes the original [47 hashes and control](selection.json).
To reselect from retained public API pages, pass `--raw DIR` with the
`vault-6-*.json.gz` and `fill-{hash}.json.gz` files. That option also queries
the official block API for the two added positions. The original pages may
age out. See [sampling.py](sampling.py) for the selection predicates.

[Lean](Pnl.lean) checks every expected tuple using only prices, sizes and side.
The exact VWAP result is a numerator with the initial quantity as denominator.
The carried cost proof accounts for every allocated share through the last
reduction. The JSON records the first mismatching trade and every signed
difference in rational micro-USDC. Fees and funding are excluded.

| Positions matching every close | Count |
| --- | ---: |
| Both exact VWAP and integer-dollar VWAP | 94 |
| Integer dollars only | 6 |
| Exact only, including the control | 1 |
| Neither | 47 |

Across these 47 positions, reported gross PnL exceeds exact VWAP for 42
(+12.046536 USDC) and falls short for 5 (−1.163870 USDC). The existing
carried-cost 0.1 USD grid matches 365 of 366 reductions. The remaining
observed amount exceeds the prediction by 178 micro-USDC. This is a
retrospective comparison on a selected cohort. It does not establish the
exchange's internal rule, customer net loss or premature liquidation.
