# Property and evidence lookup

Run `./zf` at the repository root with Python 3.11 or later. These commands
read local files only. They do not invoke Lean, a solver or an RPC endpoint.
Use `--json` for a machine-readable result. With no report the CLI still
lists projects, registered properties and their declared claims.

```sh
./zf projects
./zf properties --project goat
./zf property goat.principal_conservation
./zf properties --status unverified
./zf evidence --status stale
./zf properties --status pending
./zf evidence --type certificate
./zf evidence --project hyperliquid --type counterexample --json
./zf trace --theorem Formal.metis_principal_prefix
./zf trace --query Margin/symbolic
./zf trace --counterexample Goat/Ok
```

## From a file to its properties

```sh
./zf trace --source GOATNetwork/bitvm-node:crates/goat/src/transactions/take1.rs#L85
./zf trace --source spec/protocol/bridge.json --json
./zf trace --model Projects/Hyperliquid/Rules/Model.lean
```

An upstream selector accepts a repository-relative path, optionally qualified
by `owner/repository:` or `owner/repository@<40-hex-commit>:`. A bare path
returns matches across all registered repositories. A model selector is local
to this checkout and returns its file digest. Either selector can end in
`#L85` or an inclusive range such as `#L85-L106`. File-wide registrations
cannot establish line-level coverage. A missing registration exits 2.
The matches describe registered dependencies even without a verification
report. Check the attached status before relying on evidence.

## Commit impact

```sh
./zf impact --commit 3807208 --json
./zf impact --base 2155042 --commit c7a45bf
./zf impact --repository GOATNetwork/bitvm-L2-contracts --checkout ../bitvm-L2-contracts \
  --commit 3fff0bc2aa2bf791a91fca0a3c4f0a695eee0a24
```

Use commit IDs available in the local Git history. The comparison defaults
to the target's first parent. `--base` compares the endpoint trees directly.
For a root commit the initial catalog is new. Rename detection considers
both paths. Local analysis reads both committed catalogs, follows ordinary
Lean imports from registered models and declarations and includes shared
verification inputs. It never checks out a revision or runs its scripts.

Upstream comparisons require the repository name and a local Git checkout.
They use this checkout's property registry. At least one endpoint must agree
with each applicable source pin. A version change requires review before
rerunning the listed commands. See [upstream declaration and import traces](../../docs/upstream-impact.md).
Property attribution remains conservative at file level.

`affected` identifies evidence to recheck. The logical identifiers under
`invalidated` and `obligations` describe public claims, queries, solver
runs, certificate slots and witness replays. They are independent of the
contents of any report for HEAD. No artifact is removed and no command is
executed. `unaffected` is limited to the registered scope. Documentation
outside the dependency graph is ignored. Generated dependencies, dynamic
imports and upstream call graphs may require manual review. Missing history,
unreadable catalogs, unmatched pins or unmapped code produce `unknown`
and exit 1, preserving any known impact. In that case the command list
is incomplete. Invalid CLI options exit 2.

See [incremental verification](../../docs/property-verification.md) for
the provisional task plan and the evidence required by `./zf verify`.

### Declaration changes

`./zf impact --commit 4a7489a` selects the two bridge settlement properties
for the shared bridge template. `./zf impact --commit 60e8d5e` selects
margin and liquidation. These templates have distinct consumers in the
[proof generator](../solvers/kernel/meaning.py). Other shared pipeline
changes still reach all profiled properties.

`syntax` in JSON describes changed Lean declarations, possible callers,
imports and candidate properties. Name resolution is approximate.
Syntax diagnostics alone never authorize reuse. In particular, a local
change to one declaration in a shared file can still require both consumers.

## Generating a report

Use the [solver dependencies](../solvers/README.md), the pinned
`TLA2TOOLS` and the [CPC prerequisites](../certificates/README.md).
Run the verification target before selecting a certificate. For a source
archive, export `SHA` as its 40-character verification commit and supply
`--root PATH` to inspect that archive. In a Git checkout the CLI uses HEAD.

```sh
make check-generated-evidence SOLVER_PYTHON=/path/to/venv/bin/python
proof=$(./zf evidence --type certificate --status passed --json |
  python3 -c 'import json,sys; print(json.load(sys.stdin)["evidence"][0]["id"])')
./zf trace --certificate "$proof"
```

## Reading a trace

A [property](../../registry/properties) links source revisions and locations,
model files, assumptions, public claims and an optional query profile.
A theorem can belong to multiple properties. A query links its intermediate
representation, both backend results, kernel audits and either a CPC
certificate or replayed witnesses. Use `--query` with a profile/case ID or
the input SHA-256. Certificate IDs are SHA-256 digests of the original
proofs. `--solver` takes an ID such as `Funding/symbolic/cvc5`.
The generic `--evidence` selector follows all matching IDs.

The index reads `.work/verification/report.json`, compares property
fingerprints and file digests, and checks both solver records beside each
query. It compares the original query and proof with the generated CPC
report and checks theorem names and allowed axiom lists. The originating
verification job is trusted to have run the checks it records. There is
no signature or independent authentication of the archive.

| Status | Interpretation |
|---|---|
| `pending` | Verification is in progress or was interrupted before publishing its final result. Previous payloads are withheld. |
| `passed` | The report and local artifacts agree for the selected model profile or independent claim audit. |
| `unverified` | The report, evidence or applicable audit is absent. |
| `failed` | A run failed or evidence was inconsistent. |
| `stale` | The verification revision, registered inputs or property fingerprint changed. |

A normal result concerns one of eight generated queries. All 17
counterexample cases are injected controls with independently replayed
assignments. A successful replay confirms detection of the injected
change. The two principal properties rely on their own public-claim
audits. A bridge equivalence certificate supplies no principal audit.
Production correspondence remains unknown throughout this report.

`zf` exits zero on a successful listing or lookup, including results
whose verification status is unknown. Invalid selectors exit 2.
For an acceptance gate, use
`python3 tools/reports/evidence.py --property hyperliquid-funding --json`
or `python3 tools/reports/evidence.py --evidence Metis/equivalence --json`.
These commands exit zero only when the selected checks pass. In particular, a pending run exits 1. The discovery commands expose the overall `report_status` in JSON independently of the selection.

### Standalone Lean audits

`./zf projects` counts properties in both the solver and Lean catalogs.
`./zf properties --project ziren` lists the Core memory, Normalize,
Compress and Shrink obligations. Use `./zf property ziren-normalize` to
inspect assumptions, pinned source locations and audit commands. For a
reverse lookup run `./zf trace --theorem Formal.normalized_tree --json`.

Files under `registry/properties/lean/` connect a component and scope to
declarations and explicit axiom checks. The metadata identifies a proof
obligation. Without matching audit evidence its status is `unverified`.
A generated solver report cannot attest a separate Lean run. Source
locations identify the reviewed implementation and confer no production
coverage.

### Project status

Run `./zf status` for the registry overview or `./zf status ziren --assumptions`
for a project's pins, properties, commands and premises. Use `--pending` to
hide completed obligations and `--json` for a machine-readable snapshot.
`--watch` refreshes the evidence every ten seconds. With JSON it emits one
object per line. Interrupt it with Ctrl-C.

The denominator counts registered properties. It does not estimate source
coverage. An unregistered project has no denominator. Evidence states
distinguish missing reports, unfinished runs, invalid results and stale
inputs. A passed property has the evidence required for its registered
scope. Production correspondence remains unknown. Status reads the local
registry and reports without invoking any verification targets.

### Acceptance attempts

Use `./zf status --runs /path/to/runs.json` to read local snapshots.
Only `--remote HOST` opts in to SSH. For example, run
`./zf status ziren --runs /path/to/runs.json --remote HOST --watch --json`.
The remote host needs Python 3. The reader requires a known SSH host key,
uses batch mode and disables forwarding. The directory is absolute on the
selected host. Keep this machine-specific manifest outside the checkout.

```json
{
  "schema_version": 1,
  "directory": "/srv/acceptance/logs",
  "tasks": [
    {
      "id": "replay",
      "revision": "4df73fd6f03ee56a6bef686c9d7f12fd60c63ed7",
      "start": "2027-01-01T17:21:27Z",
      "project": "ziren",
      "command": "lake env python3 -u Projects/Ziren/ZkmCoreMachine/Execution/replay.py"
    }
  ]
}
```

Assign a unique file prefix to each attempt. A task with `project: null`
belongs to the whole repository. Use the UTC time, full revision and
command from lines 1, 2 and 4 of `ID.start`. Include `plan_sha256` for a
multi-command job, computed over the expected newline-terminated `ID.plan`.
The reader matches the ordered sequential command echoes in `ID.log`.
Only reaching the following command counts a started command as finished.
This requires a serial, fail-fast Make recipe. The last command also needs
a complete plan, `ID.end`, `ID.rc` and a consistent GNU time exit status
in `ID.time`. A stop receipt `ID.intentional-stop` contains the reason, stop
time, original start and revision on separate lines.

Unfinished means the exit receipt is absent. It does not imply a live
process. Local elapsed time stops at the last file update. Remote elapsed
time runs to the observation time. Disconnection yields stale records.
Historical runs retain their own revisions and never certify a different
checkout. Only the latest matching successful audit for a clean checkout
can supply a property's allowed axiom set. The receipt directory and host
are trusted evidence sources. This format checks consistency and records
the log digest. It provides no independent authentication of the runner.
