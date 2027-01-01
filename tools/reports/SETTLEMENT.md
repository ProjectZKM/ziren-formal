# Offline settlement CLI

The CLI attaches local settlement evidence to a copy of a [verification bundle](README.md). It never updates the static dashboard, contacts a chain, or submits a report. Its only inputs are local files. Both settlement exporters must run on the same verification revision as the bundle.

## Produce and inspect a snapshot

```sh
make reports
make check-goat-settlement
make check-metis-settlement-native
python3 tools/reports/settlement.py --report .work/report.json \
  --attach goat=.work/goat-settlement.json \
  --attach metis=.work/metis-settlement-native.json \
  --save .work/settlements.json
python3 tools/reports/settlement.py --report .work/settlements.json --project goat --controls
python3 tools/reports/settlement.py --report .work/settlements.json --project metis --schedule 58 --proofs
```

The first command reads local registry inputs. The two verification commands have their own dependencies and may need to fetch pinned inputs. For an archive set `VERIFICATION_REVISION` to its full commit for those two checks and pass `--revision` to `tools/reports/export.py`. A missing revision yields unverified evidence. A mismatched commit or upstream pin yields stale evidence. The CLI withholds both payloads. A SHA-256 digest identifies an input file but cannot establish authenticity.

Saved snapshots can be read with `tools/reports/settlement.py` and `tools/reports/contract.py` alone. Select zero-based schedules and inspect ordered attempts, successful commits, projected ledger values, independent observations, retry frames and recorded axiom dependencies. Use `--json` for machine-readable output. A mismatch returns 1 and identifies the first different field. Unavailable, stale or model-only evidence returns 2. Invalid inputs also return 2 with a diagnostic. Complete comparisons return 0.

## Interpreting results

* GOAT counts reservations, refunds and burns on a single graph. The 13-call proxy replay precedes the schedule comparison. The diagnostic controls include an intentionally changed lock. They are independent of the verdict on unmodified observations. Operator pegBTC movements cannot establish Bitcoin principal delivery or rewards.
* Metis reports 30-unit fixture transfers. Outstanding principal remains a liability after cancellation until a refund succeeds. The two extra refund attempts are separate from the original five-action outcomes. Attaching `.work/metis-settlement.json` provides model results alone. Use the native file for independent observations. The exercise does not establish production balances or unbounded liveness.

The local adapters in `registry/settlements` check the declared source identity, schedule inventory and summary against the detailed traces. The CLI compares the supplied predictions and observations in order. Reproduce both from the pinned producers before relying on an untrusted report. These checks do not prove that the supplied fields were independently obtained.
