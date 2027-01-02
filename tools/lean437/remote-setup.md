# Lean v4.37.0 on a host without network access

`remote-setup.sh` builds one directory that holds everything Lean needs for this repository.
Build it on a machine with network access, copy it to the offline host, and link it into each
checkout there.

## Build

Run from a clean checkout of the commit you intend to check, with Git, Python 3.12, elan and
Lean v4.37.0 installed.

```sh
tools/lean437/remote-setup.sh /path/to/lean437
```

The script

1. copies the committed tree with `git archive`,
2. fetches the 18 packages at the revisions in `lake-manifest.json`,
3. applies `aeneas.patch` and `Plonky3Lean.patch` with `tools/deps.py`,
4. downloads and unpacks Mathlib's compiled cache,
5. runs `lake build` and the axiom audit, so that aeneas, hax, CompPoly, the imported part of
   Plonky3-lean and the imported part of ArkLib are compiled,
6. copies the Lean toolchain,
7. writes `env.sh` and `MANIFEST.txt`, which lists every revision, the patch digests and sizes.

All caches and temporary files stay inside the target directory and are removed at the end.
`--no-build` skips step 5 and leaves only Mathlib compiled. The offline host then compiles
the other packages on its first `lake build`, which needs no network.

## Result

|Path|Content|Expected size|
|---|---|---|
|`toolchain/`|Lean v4.37.0 with Lake|3.3 GB|
|`packages/`|Lake packages with their Git metadata and compiled objects|about 12 GB, of which Mathlib is 7.3 GB|
|`env.sh`|`PATH` and the `lean437_link` helper|
|`MANIFEST.txt`|revisions, patch digests and measured sizes|

The sizes come from the development checkout this script was written against. The script
prints the measured total. Peak disk use during the build is about 1 GB above the result.

## Install

Copy the directory to the offline host by any means that preserves symbolic links and
modification times, for example `rsync -a`. Then, in each shell:

```sh
. /path/to/lean437/env.sh
lean437_link /path/to/ziren-formal      # once per checkout
cd /path/to/ziren-formal
make proof
```

`lean437_link` links `.lake/packages` to the shared directory and runs
`python3 tools/deps.py --check`. It refuses to replace an existing `.lake/packages`. Several
checkouts can share one directory as long as they have the same `lake-manifest.json` and
patches. Lake writes compiled objects into `packages/`, so do not share it between checkouts
that pin different revisions.

Skip `make deps` on the offline host. It fetches packages and the Mathlib cache.

## Scope

The directory covers Lean only. `make check-all` also needs the Rust toolchains, cargo-hax,
the pinned Forge build, TLA+ tools and the source archives under `.work/sources`. Those are
unchanged by the move to Lean v4.37.0 and are described in the [README](../../README.md).

The determinism batch compiles its own copy of the ZirenDet support library in each run
directory. That step uses only the toolchain and Mathlib from this layout.
