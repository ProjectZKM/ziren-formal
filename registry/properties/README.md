# Property catalog

Run `python3 tools/reports/properties.py` from the repository root to
resolve the project manifests, source revisions, business models and
related Lean declarations. `python3 tools/reports/test_properties.py`
exercises the catalog offline. Select one property by ID or by alias,
for example with `python3 tools/reports/properties.py goat.principal_conservation`.
The two aliases `goat.principal_conservation` and
`metis.principal_conservation` resolve to the corresponding principal IDs
and retain the same fingerprint.

| Property | Scope | Generated queries |
|---|---|---|
| `goat-settlement` | Gateway opening, withdrawal and rollback | Goat equivalence |
| `metis-settlement` | Bidirectional ERC20 delivery, cancellation and refund | Metis equivalence |
| `goat-principal` | Satoshi movements by withdrawal attempt | Separate Lean and receipt checks |
| `metis-principal` | ERC20 principal and native fees by prefix | Separate Lean and receipt checks |
| `hyperliquid-margin` | BTC tier and leverage decisions | Margin symbolic and samples |
| `hyperliquid-funding` | Signed BTC funding delta | Funding symbolic and samples |
| `hyperliquid-liquidation` | Liquidation and backstop thresholds | Liquidation symbolic and samples |

Each file belongs to one registered project. A stable property ID refers
to a component, its repository-relative upstream locations, a model,
assumptions, a declaration file and an audit entry point. Component
versions come from the existing registry. The Hyperliquid SDK pin covers
the public API. The observed documents and metadata have individual
digests in [rules.json](../../Projects/Hyperliquid/rules.json). The
exchange implementation is outside this evidence.

The loader records source revisions and hashes of the listed files.
Recompute the property fingerprint before using an earlier result. A
changed fingerprint invalidates the association. The fingerprint is
provenance only. It does not establish correspondence or validate a
certificate.

The `registered` flag in each claim reference denotes membership in
[claims.toml](../../claims.toml). Global claims also require an audit line
in [Audit.lean](../../tests/Audit.lean). Project-specific claims have a
separate checker. Declaration discovery gives no verdict. Each proof
requires an independent axiom audit. The settlement profiles compare
finite transition encodings. Their results cannot discharge separate
principal accounting claims or establish delivery in production.
