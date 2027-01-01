# Upstream source impact

`zf impact` compares local Git objects with the current [property catalog](../registry/properties).
Supply an upstream repository, its Git checkout and a target commit. The base
defaults to the first parent. Both endpoints must be available locally. The
command leaves the checkout unchanged and never runs upstream code.

## Reproduction

With these three histories available next to this checkout, run the following
comparisons from the repository root. Each example has incomplete coverage,
so the CLI writes a report and exits 1.

```sh
./zf impact --repository GOATNetwork/bitvm-L2-contracts --checkout ../bitvm-L2-contracts \
  --commit 3fff0bc2aa2bf791a91fca0a3c4f0a695eee0a24
./zf impact --repository metisl2/metis --checkout ../metis \
  --base dd5c8f75d136c2a20acc4ff3da377fd37f6f4459 \
  --commit 78c17d3428dbe4d914fc4533866397822b3a49d2 --json > metis-impact.json
./zf impact --repository hyperliquid-dex/hyperliquid-python-sdk --checkout ../hyperliquid-python-sdk \
  --base 67902e1e4de7eb7a6e2dd03191b557da696fe30f \
  --commit 8d8e554faf30b53be91deb69679aba4ee8cdf626 --json > sdk-impact.json
```

For example, the GOAT comparison identifies edits to `postGraphData` and
`finishWithdrawDisproved`. Two additional files are reachable from
`src/Gateway.sol`. The interface changes the `GraphData` structure and the
parser library changes three constants. The reference to
`BitvmTxParser._parseDisproveTx` in `finishWithdrawDisproved` occurs at line
602 of the target. This reference alone establishes no change to the parser
function body.

For Metis the ABI path in `spec/protocol/bridge.json` leads to `Bridge.sol`.
The import path from `FreshERC20Bridge.t.sol` through `BridgeFixture.sol`
also reaches `L1BridgeHub.sol`. In the SDK comparison the sole changed
function in the registered import closure is `Info.__init__`. The SDK
provides an API reference. It does not establish exchange execution rules.

## Interpretation

| JSON field | Meaning |
|---|---|
| `symbols` | Added, removed or modified declarations reachable from registered files. Inclusive line ranges refer to the two comparison endpoints. A missing side is null. |
| `dependencies` | One shortest local import path per registered file, changed file and revision. A single-file path identifies a direct registration. References record candidate callers, referenced names and source lines. |
| `unregistered` | Changed files on those paths that lack their own file registration. Unreachable changes are outside this list. |
| `properties` | Direct and indirect candidates with rerun commands, public claims and applicable solver, certificate and witness obligations. |
| `unknown` | Gaps such as missing history, unresolved pins, unmapped code or unsupported declarations. Indirect matches retain the original gaps. |

The analysis follows ordinary Solidity imports, Rust module paths, Python
imports and JSON ABI references. Python functions are compared by syntax
tree, JSON fields by top-level value, and Solidity and Rust declarations by
source text. The latter two use a restricted lexical parser. Overloads
are numbered in source order. Function references are lexical candidates.
The analysis does not resolve overloads, macro expansion, dynamic dispatch,
package remappings or all generated code. Property attribution follows files
conservatively, including when a registered path has a line anchor.

A complete candidate list within the supported scope exits 0. An
`unknown` result exits 1 and requires broader review. Invalid CLI options
exit 2. The command suggests [verification checks](../tools/reports/EVIDENCE.md)
without executing them or changing stored evidence.

Run `make check-reports` for offline regression tests, including isolated Git
histories for Solidity, Rust, Python and the Metis ABI reference.

## Registered source scope

The JSON field `source_scope` records a separate decision about the inputs of one
registered project. Its `status` can be `complete` while the repository-wide
status remains `unknown`. The latter still determines the exit code.

* `complete` permits selecting the `affected` property IDs **for this source
  comparison only**. A staged input selects every registered consumer of that
  repository, including when no lexical reference was found. Other changes
  to the verification program, assumptions or proof inputs need separate checks.
* `unknown` requires retaining every property of the project. The listed
  candidates and exclusions are diagnostic. An unidentified project cannot
  justify narrowing the project list.

Both Git trees are enumerated independently and compared with the diff,
including modes and both paths of a rename. A registered pin must match an
endpoint. Each endpoint records the selected input count, a digest of the
selected Git entries and the control files. Missing registration roots, a
changed consumer, unsupported file modes, archive attributes, unresolved
imports and unreviewed control changes prevent a complete result.

The [scope rules](../tools/reports/source_scope.py) cover these consumers.

| Project | Bound inputs and conditions |
|---|---|
| GOAT | The reviewed [Solidity staging function](../Projects/BitVML2Contracts/sources.py) copies all of `src/` in full mode. Foundry settings, lockfile and submodule inputs must remain stable. Rust module hints alone do not authorize BitVM Node exclusions. |
| Metis | The reviewed [staging function](../Projects/Metis/ERC20/stage.py) reads `contracts/`, `spec/testvectors/bridge/` and `spec/protocol/bridge.json`. Both Solidity control files must remain stable. |
| Hyperliquid | Eight local modules in the reviewed API reference closure include the package initializers. Both layouts and content digests must match reviewed versions. The normalized Poetry metadata may vary only in the distribution version. |

The staging scripts are bound by SHA-256. The SDK digest binds a sorted JSON map
of paths to SHA-256 content digests. To extend the supported versions, review
the staging selectors or the complete API import closure, including possible
module shadowing, before updating the checks. These conditions concern staged
source files and API vocabulary. They do not establish archive integrity,
runtime behavior, deployment identity or the safety of skipping a release build.

### Recorded comparisons

Using the commands above with the catalog at `83da14b` gave the following
results. Path counts cover distinct names, so the Metis rename contributes two
names to 684 change records. Indirect imports without a file registration are
a subset of the staged inputs in these examples.

| Comparison | Scope | Affected properties | Inputs | Excluded | Unresolved | Unregistered dependencies |
|---|---|---:|---:|---:|---:|---:|
| GOAT | complete | 2 | 4 | 6 | 0 | 2 |
| Metis | unknown | 2 | 77 | 607 | 1 | 36 |
| Hyperliquid | complete | 3 | 1 | 7 | 0 | 0 |
| SDK license only, same target against its first parent | complete | 0 | 0 | 1 | 0 | 0 |

The older Metis tree `dd5c8f75` lacks the registered ABI descriptor
`spec/protocol/bridge.json`. Both Metis checks remain required. GOAT keeps the
change to `src/GatewayDebug.sol` because the file was staged at the older
endpoint. The SDK comparison retains all three BTC properties sharing
`hyperliquid/info.py`. These three broad comparisons do not justify skipping
any property inside the respective project.

## Execute a pinned comparison

`impact` is offline. The optional receipt belongs to the **formal checkout**
used for the comparison. The base and target supplied with `--repository`
belong to the **upstream checkout**. The runner requires the registered
target, an explicit GitHub origin and readable local history. A different
upstream target requires a new pin and review. No upstream script runs.

```sh
formal=/path/to/clean/formal-worktree
history=/path/to/metis
output=$(mktemp -d)
./zf --root "$formal" verify --full --output "$output/warm"
receipt="$output/warm/receipt.json"
digest=$(sha256sum "$receipt" | cut -d' ' -f1)

set -- --repository metisl2/metis --checkout "$history" \
  --base dd5c8f75d136c2a20acc4ff3da377fd37f6f4459 \
  --commit 78c17d3428dbe4d914fc4533866397822b3a49d2 \
  --receipt "$receipt" --receipt-sha256 "$digest"
./zf --root "$formal" impact "$@" --json > "$output/impact.json"
./zf --root "$formal" verify "$@" --output "$output/measured" --json
```

The preview in this example exits 1 because the old Metis tree lacks a
registered path. The executable plan keeps both Metis checks. It can reuse
the other five only after the normal [property verification gates](property-verification.md)
at the same formal revision. Missing project identity, an unregistered target
or an inconsistent archive prevents a bound run.

GOAT and Metis need the pinned archives used by the project checks. Provision
`.work/solidity/downloads/<target>.tgz` and `.work/sources/<target>.tgz`
respectively. The runner checks the archive digest and compares each
registered file with the committed Git blob. The Hyperliquid comparison
checks the SDK interface in the pinned Git tree. It cannot validate the
exchange implementation. The report records these bindings separately from
the registered command outcomes. A successful run establishes neither
coverage of every upstream file nor correspondence of an older deployment.

### Timing

Use a clean formal worktree at `60e8d5e` with the pinned packages, archives
and normal test inputs. The history directory contains the three upstream
checkouts as `goat`, `metis` and `hyperliquid`. The GOAT comparison uses the
first parent. Metis and the SDK use explicit older endpoints from the
reproduction section. Choose an available CPU allocation.

```sh
LEAN_NUM_THREADS=2 CARGO_BUILD_JOBS=2 taskset -c 112-115 \
  python3 tools/benchmark_upstream.py "$formal" "$histories" "$output/paired"
```

Each pair uses the same target, warmed worktree and command inventory.
The driver first records the seven checks on the current formal revision.
It then compares full, incremental, incremental and full runs for each
upstream change. Timings include source analysis, pin checks, compilation,
evidence checks and command execution. The initial warmup and preview are
separate. The benchmark tests selective revalidation of a pinned model.
It does not verify a model generated from the older upstream endpoint.
