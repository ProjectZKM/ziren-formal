# Incremental property verification

The unit of reuse is a registered Make target. The current catalog contains
seven distinct targets and sixteen public claims for GOAT, Metis and
Hyperliquid. Every execution first builds the claim modules with Lake and
checks the compiled dependency closures and axioms. Lake can reuse its own
build artifacts. The proof graph walks elaborated types, definitions and
proof terms, treating external packages as leaves.

For individual theorem and SMT evidence, see [selected evidence](selected-evidence.md).

## Use

Run the controller from this revision. Supply a clean, trusted target checkout
with its normal toolchain and dependencies. Historical targets need not contain
the controller. Use separate output directories outside the checkouts.

```sh
work=$(mktemp -d)
git worktree add --detach "$work/data" 42a00f9
git worktree add --detach "$work/bridges" 4a7489a
git worktree add --detach "$work/btc" 60e8d5e

./zf --root "$work/data" verify --commit 42a00f9 --full --output "$work/base"
receipt="$work/base/receipt.json"
digest=$(sha256sum "$receipt" | cut -d' ' -f1)
./zf impact --commit 4a7489a --receipt "$receipt" --receipt-sha256 "$digest"
./zf --root "$work/bridges" verify --commit 4a7489a --receipt "$receipt" \
  --receipt-sha256 "$digest" --output "$work/target" --json
```

The default paths use `.work/property-checks/<full commit>/receipt.json`
in the specified checkout. Use `--base` for a comparison other than the first
parent. `impact` reads Git objects and gives a provisional plan. `verify`
executes trusted build code. It checks the target before and after execution
and only runs commands in the built-in inventory. It executes an audit followed
by the unique property checks in stable order. Use `--full` to disable reuse.

## Evidence and limitations

A receipt records the controller digest, tool versions, target, inputs, public
proof fingerprints, permitted axiom sets, command, origin and log hashes.
An interrupted run leaves a pending or failed receipt. The output includes
the build and audit logs, `graph.json`, and one log per target. Reused logs
retain the original revision. The compiled graph comparison in
`plan.declarations` lists changed symbols and affected roots when a valid
baseline is available. Source-level caller hints alone never authorize reuse.

The controller requires a trusted checkout, build environment, package cache
and evidence store. Checksums detect drift. Pin a digest obtained independently
from a trusted producer if a receipt crosses a trust boundary. A digest taken
from the same directory, as in the example, provides no authentication.
Keep one writer per checkout and output directory. Use full verification after
changing untracked inputs, tool configuration or external data.

By default tracked paths contribute to every task's input fingerprint.
Query fragments in `impact.FRAGMENTS` enter the fingerprints of their
consumers. A task can also exclude a registered Lean model after a
[dependency review](#reviewed-model-inputs). Common inputs can force
all seven targets even if the candidate list is shorter. Any incomplete
impact, missing log, incompatible baseline or upstream comparison prevents
reuse. A mismatched theorem closure or changed axiom set invalidates the
corresponding check. Unapproved axioms or build failures fail verification.

The scope excludes the combined query generator, certificate and witness
checks, full native suites and the rest of the repository. Re-run
`make check-generated-evidence` on a revision providing it and `make check-all`
for integration acceptance. Historical property checks do not certify new
query templates. The property receipt does not replace a solver report.

## Reproduction

Use the three worktrees above with the pinned packages and test data available.
Run `make check-reports` and `make check-lean-dependencies` on the controller.
On Linux, adjust the CPU identifiers to the available allocation.

```sh
LEAN_NUM_THREADS=2 CARGO_BUILD_JOBS=2 nice -n 5 taskset -c 108-111 \
  python3 tools/benchmark_properties.py "$work" "$work/results"
```

The driver warms each worktree with a full run, then measures full,
incremental, incremental and full sequentially per target. Timing includes
process startup, Git comparison, dependency extraction, axiom audit, planning,
receipt validation and target execution. The two pairs use the same warm
worktree for both modes. Baseline preparation is excluded. The driver verifies
input fingerprints, proof closures, axioms, commands, exit status and evidence
origin before reporting means in `summary.json`. It requires both bridge
settlement checks at `4a7489a` and both BTC tier checks at `60e8d5e`.
The results measure this seven-command suite under warm caches.

For a controlled failure, use a separate disposable worktree at `60e8d5e`.
Replace `then 40 else 20` by `then 41 else 20` in
`Claims/HyperliquidMargin.lean` and commit locally. Run both modes on that
commit with distinct output directories and the original BTC warm receipt.
Both must reject the altered tier theorem at the build step. Check the
diagnostic in `build.log` and the failed status in each receipt.

## Inspect compiled changes before running the targets

The optional audit compiles trusted code in the target worktree. It records
the graph and axiom sets without executing any of the seven Make targets.

```sh
./zf --root "$work/bridges" audit --commit 4a7489a --output "$work/audit"
./zf impact --commit 4a7489a --receipt "$receipt" --receipt-sha256 "$digest" \
  --audit "$work/audit/audit.json" --json
```

Use `--audit-sha256` to bind the preview to an independently supplied audit
digest. The preview reads the two snapshots offline and reports added,
removed and modified declarations, their affected roots and the corresponding
property tasks. A change outside the imported claim graph can still require a
test. A recorded comparison can add work and cannot override the source plan.
An incompatible audit prevents reuse. The audit alone is never a successful
verification receipt. Every `verify` invocation repeats the live check.

## Reviewed model inputs

The registry supplies the declaration and business model of each property.
The [entry points](../tools/reports/model_inputs.py) include the tests,
probes and emitters used by the seven Make recipes. For each command the
planner follows transitive Lean imports at the requested revision. It can
exclude a registered model outside that closure only when the recipe file,
drivers, catalog definitions and consumer modules match the reviewed
[manifest](../tools/reports/model_inputs.json). The exclusion set is part
of the input fingerprint. The JSON task field `excluded_models` identifies
its exact scope. A drifted command falls back to including all models.
Approval of a new command requires reviewing all of its source reads,
including indirect scripts and dynamic imports.

Recompute the inventory from local Git objects with
`python3 -m tools.reports.model_inputs 60e8d5e a205968 65eb98b 714b66a`.
All four revisions have the same module fingerprints. The Makefiles differ
outside the seven commands. The last build also registers new Lean libraries
for Ziren. Each reviewed Makefile is paired with its driver fingerprint. The signatures bind paths,
file modes and Git object identities. They do not establish completeness
of the manually reviewed test entry points. The closure follows ordinary
Lean imports in these sources. The external toolchain, packages, checkout
and build environment remain trusted. A new dependency graph, unrecognized
build script or unresolved module must be reviewed before reuse is enabled.

For example, a change to `Hyperliquid.Margin.notional` can affect the
opening and leverage claims. Both the margin and liquidation checks still
consume the margin model. Their registered input takes precedence over a
smaller list of affected proof terms.

### Controlled comparisons

Use the full BTC warmup at `60e8d5e` as the receipt and create a separate
disposable worktree at that revision per row. Apply the indicated expression
change in the named declaration and commit locally. Run `zf audit`, then
`zf impact` with the baseline receipt and target audit. Run `zf verify --full`
and `zf verify` with separate output directories as above. Compare every
command status, input fingerprint, axiom set and proof closure at that target.

| File and declaration | Replace | With | Expected checks |
| --- | --- | --- | --- |
| `Composition/BitVM/Machine/Domain.lean`, `World.txid` | `flatMap r.part` | `flatMap (fun field => r.part field)` | GOAT principal and settlement |
| `Projects/Metis/ERC20/Model.lean`, `Opening.valid` | `o.verified &&` | `id o.verified &&` | Metis principal and settlement |
| `Projects/Hyperliquid/Margin/Model.lean`, `notional` | `sizeE5 * markE6` | `id (sizeE5 * markE6)` | BTC margin and liquidation |

As a separate negative control in `State.emit` in the GOAT file, replace
`log := e :: s.log` with `log := id (e :: s.log)`. Despite the equal values,
the pinned proof script fails at `Composition/BitVM/Machine/Proofs.lean:152`.
Check that both modes reject this target at that proof and retain failed
receipts. A failed or pending audit cannot authorize reuse.
