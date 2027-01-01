# Incremental theorem and query checks

Run `./zf units` from the repository root. Its scope is a
selection of individual public theorem audits and generated UNSAT queries.
There are 16 registered theorems and eight generated queries in this revision.
Repeat either selector to combine them. Omitting both selects all 24 units.

| Query family | Selectors |
| --- | --- |
| Bridge transition agreement | `Goat/equivalence`, `Metis/equivalence` |
| BTC funding | `Funding/symbolic`, `Funding/samples` |
| BTC margin | `Margin/symbolic`, `Margin/samples` |
| BTC liquidation | `Liquidation/symbolic`, `Liquidation/samples` |

## Reproduction

Use the pinned Lean distribution and Python 3.11 or later. Verification needs
a clean Git checkout or a trusted source archive with its full commit ID in
`SHA`. For queries, set `SOLVER_PYTHON` to the interpreter with
[the locked solver wheels](../tools/solvers/requirements.txt). If omitted it
defaults to the running Python interpreter. The offline checker uses the
[cached source archives](../tools/certificates/README.md) for Ethos and cvc5
under `.work/certificates/archives`. Pass `--archives DIR` to override this
location. The checker verifies both archive hashes and the CPC rule tree and
builds Ethos once per batch of fresh checks. Each verification needs a new
output directory. No part of this command downloads tools.

```sh
python3 tools/reports/test_units.py -v
./zf units plan
./zf units verify --output .work/units-full
```

Retain the reported `receipt_sha256` independently of the result directory.
Use only a digest received from a trusted verifier. A hash recalculated from
an untrusted download does not authenticate the receipt.

```sh
baseline=.work/units-full/units.json
./zf units plan \
  --theorem Formal.gateway_paid_once --query Goat/equivalence \
  --receipt "$baseline" --receipt-sha256 "$TRUSTED_SHA256"
./zf units verify \
  --theorem Formal.gateway_paid_once --query Goat/equivalence \
  --receipt "$baseline" --receipt-sha256 "$TRUSTED_SHA256" \
  --output .work/units-selected
```

Run a single query without a receipt to force a new proof and certificate.

```sh
./zf units verify --query Funding/symbolic --output .work/units-funding
```

## Selection from an upstream comparison

The CLI can select every claim and query of affected properties directly.
Use the target formal checkout and the [pinned histories and archives](upstream-impact.md).
For example, run the following from a clean tree.

```sh
set -- --repository GOATNetwork/bitvm-L2-contracts --checkout ../bitvm-L2-contracts \
       --commit 3fff0bc2aa2bf791a91fca0a3c4f0a695eee0a24
./zf units plan "$@" --json
./zf units verify "$@" --output .work/units-goat
```

Both commands check the upstream pin, project and source binding. The receipt
keeps the source range, remaining gaps, fallback decision and formal revision.
Incomplete source coverage selects every property of the registered project.
A comparison cannot be narrowed by adding manual selectors. An empty selection
is visible in the plan and cannot produce a successful verification receipt.
The three documented comparisons select six theorem audits and one query for
GOAT, three audits and one query for Metis, and seven audits and six queries
for the Hyperliquid SDK. The SDK comparison covers the API reference only.

Use `--json` to read structured results. The original
`python3 -m tools.reports.units` entry point continues to emit JSON.
The verification worker uses local modules from its own checkout. Run that
checkout's `./zf` directly when switching formal revisions.

## Evidence and invalidation

* `plan-only` is an offline preview. A candidate still needs fresh compilation,
  runtime version checks and, for a query, fresh generation. No preview is a
  successful receipt.
* `verify` starts from an empty directory of compiled Lean modules and replaces
  inherited `LEAN_PATH`. It rebuilds the selected module imports. The ordinary
  import syntax of the supported modules is sufficient for this restricted
  builder. Missing imports or compilation failures abort the check.
* A theorem binds the property and upstream versions, the module, a
  [transitive compiled fingerprint](lean-dependencies.md), toolchain, local
  inputs and a dedicated `#print axioms` log. Reuse saves the axiom audit and
  retains its original commit. An edit to another theorem in the same file
  can leave this fingerprint intact. Compiling a module still checks its other
  declarations. The selected audit is narrower than that compilation.
* For a query the current Lean emitter runs even on a cache hit. A fresh
  check solves the exact bytes with Z3 and cvc5, generates a raw CPC proof,
  links the singleton steps and checks the refutation in Ethos. It reconstructs
  all ten Lean interfaces from the query and its project proof fragment,
  including parsing, evaluation, correspondence and `unsat`. The receipt
  records the original, linked and checked certificate digests, solver versions,
  query identity, artifact hashes, theorem names and axiom sets. Inspect
  `<output>/<profile>/<case>/` for the actual bytes and logs. A reused query
  copies the previous checked evidence after confirming the trusted receipt,
  the regenerated bytes, project, dependency inputs, versions and artifact
  digests. It does not rerun solvers, Ethos or query reconstruction.
* A mismatched scope, controller or receipt digest prevents reuse across the
  selection. A missing, altered or foreign individual artifact forces a fresh
  check of that unit. A failed batch leaves no usable receipt. The top-level
  `verified-selection` status applies only to the named units. Each unit records
  the action, reason, inputs, evidence and original verification commit.

## Verification boundary

The source tree, pinned toolchain, trusted receipt origin and archive revision
attestation remain assumptions. Some shared generator and rule files deliberately
invalidate multiple units. Unsupported queries, injected SAT controls, old solver
obligations and relation-only files cannot be selected here. Keep the property
checks (`./zf verify`), full generated query and negative controls
(`make check-generated-evidence`) and repository regression (`make check-all`)
as separate gates. Even a successful 24-unit selection cannot discharge them.
