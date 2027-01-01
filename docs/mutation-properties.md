# Mutation testing of the registered property checks

This experiment compares the full and incremental modes of the
[seven-target verifier](property-verification.md) on identical Git commits.
The three harmful edits alter executable Lean observations. The other four
controls test reuse and rejection of a broken proof script. All seven edits
are artificial. The measurements do not cover production transactions,
unbounded soundness, combined SMT query generation or certificate checking.

## Reproduction

Use this revision's controller, a trusted Git repository with the pinned
packages and a clean worktree at `60e8d5eeed3d33d53ece5ee0de664ea5b461a454`.
Set a repository-local Git identity for temporary commits. Preparation
creates a detached worktree and one local commit per missing case.
Existing directories must already match the specified parent and exact
one-file edit. No checkout is reset or removed.

```sh
python3 -m unittest -v tools.test_mutation_properties
work=$(mktemp -d)
git worktree add --detach "$work/btc" 60e8d5e
python3 tools/mutation_properties.py "$work" --prepare-only

# Omit this command when a matching full BTC receipt is available.
./zf --root "$work/btc" verify --commit 60e8d5e --full --output "$work/btc-warm"
receipt="$work/btc-warm/receipt.json"
digest=$(sha256sum "$receipt" | cut -d' ' -f1)
python3 tools/mutation_properties.py "$work" "$work/results" \
    --receipt "$receipt" --receipt-sha256 "$digest"
```

Keep each worktree's Lake build and generated exports separate. Provision
the required package caches before verification. The runner checks the
baseline controller, graph, logs and full task inventory. Use a separately
trusted receipt digest when crossing a trust boundary. A locally computed
digest only detects subsequent changes. To isolate a run, pass repeated
`--case NAME` arguments to preparation and verification. Always supply a
new output directory outside all worktrees.

| Case | Edit | Required observation |
| --- | --- | --- |
| `goat-harmful` | Omit BTC burns in the projected supply | The GOAT transition export retains 101,000,000 sats in Processing. |
| `metis-harmful` | Export delivered principal as refunded | Delivered shows 30 refunded and Refunded shows 0. |
| `btc-harmful` | Add one to the probe's leverage cap | The first exact margin comparison reports 41 instead of 40. |
| `goat-positive` | Eta-expand the transaction field lookup | Both modes pass. |
| `metis-edit` | Apply identity to the verification flag | Both modes pass. |
| `proof-edit` | Apply identity to BTC notional | Both modes pass. |
| `goat-edit` | Apply identity to the event log | Both builds reject the pinned proof at `Proofs.lean:152:25`. |

The BTC probe has no registered property location at this revision.
Its unknown impact forces all seven tasks in incremental mode. This is a
fallback control. It cannot demonstrate selective reuse. The two bridge
mutants change registered projection modules. A failure receipt does not
certify how many additional tasks would have run.

## Reading the results

The driver runs full then incremental verification sequentially. The exit
status is zero only for a complete set of expected outcomes.
`summary.json` records the requested cases, target commits, controller,
baseline digest, impact, classifications and scores. Each case contains
`edit.patch`, and each mode has `driver.log`, `outcome.json`, the verifier's
receipt and its available task logs. For bridge mismatches the exported
mutation is preserved as `mutated-rules.json`.

A detection requires a failed receipt at the target commit, the expected
Make command and a specific diagnostic. Bridge checks additionally require
a fresh export whose entire table matches the predicted mutation.
A build rejection is recorded separately for the proof control. An
unrecognized failure, stale table, missing tool or incomplete run cannot
count as detection. Missing or mismatched worktrees are unavailable.

The common denominator is the number of harmful cases with conclusive
outcomes in **both** modes. Each numerator counts that mode's detections
within this set. The `full_only_detected` group identifies incremental
misses. The reverse discrepancy and mutations surviving both modes also
fail the experiment. Check the denominator against `harmful` and inspect
inconclusive and unavailable cases separately. With no eligible pair the
rates are null. Equivalent and build controls never enter either rate.
The lightweight tests use temporary Git histories and simulated diagnostics.
Only the paired verifier runs supply mutation measurements.
