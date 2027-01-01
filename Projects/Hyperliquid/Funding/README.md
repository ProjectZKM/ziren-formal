# BTC perpetual funding

Run `make check-hyperliquid-funding` offline. The check compiles the executable [model](Model.lean), the [proofs](Proofs.lean), the [boundary tests](Examples.lean) and five [public claims](../../../Claims/HyperliquidFunding.lean). It queries the axioms of all 28 named theorems and permits only `propext`, `Classical.choice` and `Quot.sound`.

## Inputs and units

The [rule index](../rules.json) pins the [funding formula](https://hyperliquid.gitbook.io/hyperliquid-docs/trading/funding.md) and BTC mainnet metadata. The [contract specifications](https://hyperliquid.gitbook.io/hyperliquid-docs/trading/contract-specifications.md) give an impact notional of 20,000 USDC. The model uses the standard BTC perpetual and treats one quoted USDT as one USDC for settlement.

| Quantity | Integer unit | Interpretation |
|---|---|---|
| Signed position | 10⁻⁵ BTC | Positive for a long, following the BTC size precision |
| Oracle, impact bid, impact ask, mark | 10⁻⁶ USDT per BTC | Supplied price snapshots |
| Premium and funding rate | 10⁻¹⁸ | Decimal fraction, so 0.00125% is 12,500,000,000,000 units |
| Account balance change | 10⁻⁶ USDC | Positive for a credit |
| Time | Milliseconds since Unix epoch | Logical UTC hours |

The price, rate and accounting scales are replay choices. The public formula does not specify engine precision or the rounding applied at each step. The four policies round down, up, toward zero or to nearest with ties away from zero.

## What the proofs cover

* `fromSamples` accepts 720 positive-oracle observations. The caller supplies the bid and ask impact prices at five-second intervals. The model rounds each ratio, the arithmetic mean and the hourly rate. A list length check gives no evidence of timestamp spacing or market depth.
* Given mean premium `p`, the eight-hour fraction is `p + clamp(0.0001 − p, −0.0005, 0.0005)`. Divide by eight and cap the hourly fraction at ±0.005. The proofs cover both saturation directions and the entire constant-interest interval. Published hourly rates enter `payment` directly.
* The account delta before rounding is `−size × oracle × hourlyRate` in economic units. The sign and rounding error hold for every input, including zero. Any two policies differ by at most one micro-USDC **for the same position, oracle and hourly rate**. Opposite positions cancel under paired rounding. Floor pairs with ceiling, and the two sign-symmetric policies each pair with themselves.
* `advance` accepts a charge only for exactly one crossed hour in `(lastMs, nowMs]`, with the expected boundary, positive oracle and rate within the cap. A change to the mark cannot affect the charge. The next step cannot charge that boundary again. Gaps require separate snapshots for each hour. These validation rules govern the replay adapter. The caller supplies position and oracle at settlement and orders simultaneous trades.

## Mainnet observations

The [25 records](fixtures/fundingHistory.json) are a JSON reserialization of the public [funding history response](https://hyperliquid.gitbook.io/hyperliquid-docs/for-developers/api/info-endpoint/perpetuals.md). The request used `POST https://api.hyperliquid.xyz/info` with this body.

```json
{"type":"fundingHistory","coin":"BTC","startTime":1798696800000,"endTime":1798784070000}
```

The file uses Python `json.dumps(rows, indent=2)` with no trailing newline. The check pins these bytes, converts decimals exactly and submits each observation to Lean. The logical hours run from 31 December 2026 at 06:00 through 1 January 2027 at 06:00 UTC. The API timestamps fall 3–90 ms after their boundaries. For the first observation the replay clock starts one millisecond before its boundary. Each subsequent step starts at the prior observation time.

All 25 published premiums give exactly eight times the reported hourly rate under the eight-hour formula. The hourly calculation also matches all 25 rates. At 02:00 UTC on 1 January the hourly fraction is 0.0000084603. The other 24 are 0.0000125. None distinguishes payment rounding policies. The observations provide no underlying five-second price series, account position, settlement oracle or ledger transfer. Reproducing these published rates does not establish exchange engine behavior or account-level payment accuracy.
