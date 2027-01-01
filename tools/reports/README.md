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
