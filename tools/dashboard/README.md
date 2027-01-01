# Offline verification dashboard

Run `make dashboard` in the repository root and open `.work/dashboard.html`. The snapshot embeds its CSS, scripts and report inputs. No web server or wallet is required. External source links point to the build revision. Rebuild to refresh. Export snapshot downloads the selected project as JSON.

Switch projects in the header. GOAT BitVM Bridge includes the execution reports below. Metis Bridge, Ziren zkVM and ZKM Fleet show selected claims with their recorded axioms, proof locations, source pins and reproduction commands. The builder checks these declarations against the claim registry and audit file. An inventory is independent of a fresh test run. A project with no execution reports displays Unknown.

## Evidence

The dashboard reads [guard outcomes](../../Composition/BitVM/Coverage/coverage.tsv), [regions](../../Composition/BitVM/Regions/regions.json), Lean source previews, [claims](../../claims.toml) and [proof status](../../STATUS.md). The transition diagram groups successful witness steps by the first peg-in status, graph presence and withdrawal status. Select a node to inspect the concrete setup, operation prefix and storage changes. The graph omits unobserved states and rejected edges. The region table includes rejected paths.

An optional scenario report joins on entry and zero-based path index. The builder looks for `Composition/BitVM/Scenarios/report.json` or accepts `--scenarios PATH`. The report must bind the exact region catalog. For a different search bound supply the matching `--regions PATH`. Control runs are labeled separately. Scenario cards show rule conditions, expected writes, conflicts and exclusions. Missing evidence stays unknown.

## Reproduction

For a complete local snapshot with the [settlement prerequisites](../../Composition/BitVM/README.md), run

```sh
make check-settlement
lake env python3 Composition/BitVM/SemanticDiff/compare.py 06e3059 8f2087e --json .work/comparison.json
lake env python3 tools/dashboard/build.py --diff .work/comparison.json --history .work/bitvm-foundry.json
```

The comparison requires both historical commits in Git. Its command returns 1 when the revisions differ. The dashboard checks the case inventory, changed fields and group counts. An equal result only covers the supplied finite matrix. For source archives, supply `--revision` with the full repository SHA. Input fingerprints identify evidence but do not authenticate its origin.

The history option recomputes expected observations with Lean and checks the independent observations through the [profile validator](../../Composition/BitVM/History/README.md). The view stops on the first difference or missing evidence. Token units are decimal strings to preserve integer precision. Local Foundry data cannot certify production activity.

## Checks

`make check-dashboard` runs offline data consistency tests. The optional browser check uses Playwright with a locally installed Chrome or Chromium. Run it against one or more generated snapshots.

```sh
python3 -m pip install playwright==1.55.0
python3 tools/dashboard/browser.py --chrome /usr/bin/google-chrome --screenshots .work/previews .work/dashboard.html
```

The browser runs offline, opens the models and proof references, inspects transitions and controls, tests filters, exports data and checks navigation at desktop and phone widths. The [SpecLogician dashboard](https://speclogician.dev/docs/dashboard/) informed the organization of the views.
