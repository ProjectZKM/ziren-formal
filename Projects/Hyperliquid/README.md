# Hyperliquid BTC perpetuals

The subject is the isolated BTC perpetual on HyperCore mainnet. The [registry](../../registry/hyperliquid.json) pins an [SDK revision](https://github.com/hyperliquid-dex/hyperliquid-python-sdk/tree/8d8e554faf30b53be91deb69679aba4ee8cdf626) for the public API vocabulary. The exchange engine has no corresponding source pin here.

[Rule references](rules.json) record SHA-256 digests of the public Markdown and the raw `meta` response retrieved on 1 January 2027 UTC. A live endpoint can change. The observation date gives no guarantee about activation times or earlier versions. Recompute a document digest with `curl -fsSL "$url" | sha256sum` and the metadata digest with `curl -fsS -H 'Content-Type: application/json' -d '{"type":"meta"}' https://api.hyperliquid.xyz/info | sha256sum`.

| Stage | Acceptance criterion | Evidence required for account replay |
|---|---|---|
| Margin | Separate selected leverage from tier limits and prove continuity of maintenance deductions. | Signed size, price, leverage, collateral movements and an applicable tier schedule. |
| Funding | Check hourly boundaries, signed payments and rounding assumptions. | Independent rate and oracle snapshots at settlement, position history and observed transfers. |
| Liquidation | Compare isolated equity at mark with the applicable maintenance requirement. | A synchronized mark, collateral and account snapshot. Execution requires separate liquidation records. |
| Replay | Compute expectations from ordered inputs and identify the first disagreement. | Network, event and transaction identities, independent observations and explicit gaps. |

Use `make check-reports check-imports` to verify registration. Missing reports remain unverified. A matched field provides evidence only for that observation. In particular, an execution price cannot replace an oracle or mark price. A local rule proof establishes a property of its definitions and premises. It does not certify the exchange implementation.

## Checked models

Run `make check-hyperliquid-margin`, `make check-hyperliquid-funding`,
`make check-hyperliquid-liquidation` and `make check-hyperliquid-replay` separately.
The [mainnet replay](../../Composition/Hyperliquid) combines the three rule models with independent account observations. The CLI reports the scope of each comparison and the observed differences.
