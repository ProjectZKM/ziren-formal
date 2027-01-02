# Reproducing generated artifacts

Run from the root of a trusted checkout. The inventory and negative controls
run without external toolchains.

```sh
python3 tools/generated/manifest.py
python3 tools/generated/test_rebuild.py
python3 tools/generated/rebuild.py --producer metis-erc20 --producer timelocks \
    --out .work/restore-bridge --json
python3 tools/generated/rebuild.py --json > /tmp/rebuild.json
```

Omitting `--producer` selects every producer. A scoped run verifies the
inventory across the tree and regenerates only the selected commands and
their dependencies. Read `selected` and `matched` before citing a result.
`automatic` and `reviewed` count selected outputs separately. Replaying an
interpolated template or a mixed model checks its bytes and leaves its
handwritten assumptions subject to review.

## Inputs and coverage

Use the same Rust, Lean, Hax, Charon, Aeneas and native prerequisites as
the corresponding project checks. Populate `.lake/packages/Plonky3Lean`
at the pinned revision. The two Lean replay producers also require the
other packages in `lake-manifest.json`. The runner checks local Git
revisions and tracked changes, clones each package locally and copies
dependency builds into the temporary tree. Shallow clones and symlinked
package directories are supported. The runner excludes the project's own
Lean build products. Supply a source archive cache with `--cache DIR`
(default `.work/sources`). Producers can download missing inputs using
their existing checks. For offline use, populate the source and toolchain
caches first and set `CARGO_NET_OFFLINE=true` for Cargo. A clean full
rebuild includes Lean compilation and program replay. Allow enough space
in `TMPDIR` for package sources, build outputs and the copied cache.

| Producer selection | Operation |
| --- | --- |
| `metis-erc20` | Run the ERC20 extractor with `--write`. |
| `timelocks`, `fleet-policy`, `fleet-quota` | Unpack the pinned repository and run its project extractor with `cargo run --locked`. |
| `fleet-gpu` | Translate the pinned Python source with the project AST translator. |
| `hax-circuits`, `hax-decode` | Run the corresponding upstream extractor. |
| Other `hax-*`, `whir-gc-*`, `recursion-circuit` | Run the single `tools/extract.py --write-projects` command and check all its outputs together. |
| `hash`, `hash-sample` | Rebuild the Hash modules and sample together. |
| `poseidon2`, `gnark`, `recursion-core` | Run each project's `check.py --write`. |
| `ark-schedules`, `ark-stripes` | Unpack the pinned Ziren archive and run `tools/ark_schedules.py` or `tools/ark_stripes.py` with `--write`. |
| `recursion-folders`, `recursion-programs` | Regenerate the core and required circuit modules, build the corresponding replay dependencies, and invoke the project driver with `--write`. |

## Reading the result

The runner stages source files without any inventoried outputs, project
build products or working caches. It creates empty target directories,
runs fixed commands in this copy, and compares SHA-256 digests of the new
files with the files of the checkout. An absent sample is compared with its
pinned digest. The runner trusts the local generators,
package caches and build environment. The temporary directory isolates
outputs but provides no OS sandbox.

- `missing`, `extra` and `modified` describe files in the checkout.
- `changed_inputs` identifies an input that changed since the inventory was
  computed. `unsupported` identifies missing producer adapters. Both block
  generation.
- `missing_outputs`, `extra_outputs` and `stale` describe differences between
  fresh output and the checkout. `protected` reports drift in reviewed
  model pins or changes to staged handwritten files. A generator failure
  appears under `errors` with the command and tail of its combined output.

An output with `tracked=false` can be absent from the checkout. Its producer
still has to reconstruct it with the pinned digest when selected.

A failure exits nonzero. `--out` exports a complete, independently generated
set to a **new** directory under `.work` or outside the source tree. The
runner can export a stale set for review while still returning failure.
Compare the exported files manually before accepting changes. No output
is written back into the working sources. A regeneration result does not
replace the project proof, axiom audit or native regression suites.
