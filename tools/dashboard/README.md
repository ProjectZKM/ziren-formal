# Offline verification dashboard

Run `make dashboard` and open `.work/dashboard.html`. The [exporters](../reports/README.md) first build `.work/report.json`. The renderer reads this bundle and embeds the scripts, styles and data in one offline file. Select a project or open a shared component to inspect the associated source revisions. Export snapshot downloads the current project or the entire bundle from the overview.

## Independent rendering

```sh
make dashboard REPORT=path/to/report.json
python3 tools/dashboard/build.py --report path/to/report.json --output snapshot.html
```

Both forms consume the [standard report bundle](../reports/README.md). They require no checkout of the verified projects, Lean installation, Git history, web service or RPC endpoint. The portable distribution consists of `tools/dashboard/{build.py,index.html,app.js,style.css}` and `tools/reports/contract.py` with their relative locations preserved. Only explicit source links leave the offline view.

Register a project with a manifest and matching JSON report. The [report assembler](../reports/export.py) discovers both. The overview includes projects with no evidence. A new capability gets a generic evidence view. The navigation reserves `overview`, `evidence`, `sources`, `diff` and `runs`. A missing report stays unverified. An outdated result exposes its origin and revision while withholding old payloads. A recorded inventory does not certify that the checks ran again.

## Execution evidence

The execution adapter provides [guard counts](../../Composition/BitVM/Coverage/coverage.tsv), [regions](../../Composition/BitVM/Regions/regions.json), graph coordinates and links to the models, proofs and tests. The graph groups successful witness steps by their projected states. Select a node for setup calls and storage changes. The region table includes rejected paths.

The adapter reads `Composition/BitVM/Scenarios/report.json` or accepts `--scenarios PATH`. The scenario input must bind the exact catalog supplied by `--regions PATH`. Control runs are labeled separately. The comparison checks the case inventory, changed fields and group counts. An equal result covers only the supplied finite matrix.

To reproduce a complete local snapshot with the [settlement prerequisites](../../Composition/BitVM/README.md), run

```sh
make check-settlement
lake env python3 Composition/BitVM/SemanticDiff/compare.py 06e3059 8f2087e --json .work/comparison.json
lake env python3 tools/reports/export.py --diff .work/comparison.json --history .work/bitvm-foundry.json
make dashboard REPORT=.work/report.json
```

The comparison requires both historical commits and returns 1 on differences. The exporter recomputes expected observations with Lean and checks local observations through the [profile validator](../../Composition/BitVM/History/README.md). The view stops on the first difference or missing evidence. Decimal strings preserve integer precision. The supplied data do not attest to production activity.

## Checks

`make check-dashboard` runs the contract, exporter, adapter and isolated rendering tests. The optional browser suite uses Playwright and Chrome.

```sh
python3 -m pip install playwright==1.55.0
python3 tools/dashboard/browser.py --chrome /usr/bin/google-chrome --screenshots .work/previews .work/dashboard.html
```

The browser exercises an external fifth project, generic evidence and missing, failed, stale, excluded and passed results. It also checks the repository snapshot, keyboard interaction, navigation history, execution witnesses, filters and independent downloads at desktop and phone widths. The [SpecLogician dashboard](https://speclogician.dev/docs/dashboard/) informed the organization of the views.
