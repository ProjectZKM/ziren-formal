# Project registry and verification reports

Each [manifest](../../registry) names one verification project. A component is a source or composition boundary. Its identifier is unique across the registry. The `components` list owns local declarations. The `uses` list refers to existing component identifiers, resolved after discovery. A shared component can contribute to several projects without duplicating its source lock.

The manifest specifies the version, stable ID, display name, scope, limitations, reproduction command, components, dependencies and capabilities. Each component has an ID, a label, a repository-relative path and a map from upstream repository to commit. The value `pinned` resolves through [sources.json](../../sources.json) when exporting. An explicit revision is required if the component uses another version. Two components may use different revisions of one repository.

## Report v1

The [JSON Schema](report.schema.json) specifies one project's report. The [standard library validator](contract.py) also rejects duplicate keys and checks membership against the registry. The report names the project, the verification revision and the resolved source revisions of all owned and shared components. Each capability supplies a status, evidence origin, explanation and payload. Payload contents depend on the capability. Reports do not supply executable code.

| Status | Interpretation |
|---|---|
| `available` | An inventory or observation exists. No new test verdict is implied. |
| `passed` | The recorded check succeeded within its stated scope. |
| `failed` | The recorded check failed. Preserve its evidence. |
| `unverified` | An applicable check has no result. This is the default for missing evidence. |
| `not_applicable` | The producer explicitly excludes this check from its scope. |
| `stale` | Source or verification identity differs. Withhold the old payload. |

The resolver preserves stale revisions for diagnosis. A report for a different project or an undeclared capability is rejected. A valid shape and matching commit identifiers alone cannot attest to a check, prove source correspondence or establish freshness relative to a deployment. No report is fetched implicitly.

Run `make check-reports` for the directory inventory, shared ownership, status semantics and rejection tests.

## Export and reassembly

Run `make reports` to write individual reports to `.work/reports/` and a resolved bundle to `.work/report.json`. The [local exporters](../../registry/exporters/) use either a selection of claim modules (an empty list selects every declaration in that module) or a Python adapter in this checkout. The claim inventory cross-checks the public registry, claim source and audit lines. It does not execute the prover. The execution adapter also accepts `--history`, `--diff`, `--scenarios` and `--regions`.

A separate consumer can assemble data without loading any project adapter. Supply an explicit verification revision for source archives.

```sh
python3 tools/reports/export.py --registry registry --reports .work/reports \
  --sources sources.json --revision "$(git rev-parse HEAD)" --output .work/assembled.json
```

To add a project, provide a manifest and a v1 report. The filename is independent of the project ID. The assembler resolves all manifests before binding evidence. It lists registered projects without a report, rejects reports for unknown projects and rejects duplicate reports. No adapter is loaded from a supplied directory. Keep one export directory per revision to avoid mixing runs.

## Security contacts

`python3 tools/reports/channels.py` lists repositories from the local bundle. It makes no network request by default. Use `--project ID` or repeated `--repo OWNER/NAME` to narrow the selection. Review the selected repositories before opting in with `--online`. This uses the local GitHub CLI to request the private vulnerability reporting flag and look for `SECURITY.md` in the root, `.github` or `docs` on the default branch.

The command prints only the repository, explicit flag and a policy path if confirmed. An unavailable flag, absent file or inaccessible endpoint stays Unknown. A disabled flag is independent of a policy file. Organization-wide policies may exist elsewhere. The command neither submits a report nor changes settings. Authentication details and policy contents are excluded from the bundle and output.

See the [offline settlement CLI](SETTLEMENT.md) for schedule timelines, observation differences and recovery evidence.
