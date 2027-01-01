# Moving ZirenDet out of Ziren

Ziren keeps its formal-verification collateral in two directories. `crates/fv/picus` is the
Rust extractor `zkm-picus`. `crates/fv/lean4` is the Lean project `ZirenDet` with its
snippets and check scripts. This repository now holds the second directory as a
[vendored copy](../Projects/Ziren/ZkmCoreMachine/ZirenDet/README.md). Ziren can delete
`crates/fv/lean4` and keep only the extractor once the follow-up change below is made there.

Ziren made the change in
[6caace2](https://github.com/ProjectZKM/Ziren/commit/6caace2bf325ebb212e58f7f362e06ffd479c29e) (#671), an ancestor of the
revision [sources.json](../sources.json) now pins: `crates/fv/lean4` is gone, `PICUS_SNIPPET_DIR` has no default,
`--lean-out-dir` defaults to `lean_out`, and the two ISA generators take their output path. The rest of this
document is the record of the plan. It was written before that change, against the two revisions below, and its
line numbers and its "pin" refer to them.

| Revision | Commit | `crates/fv` tree |
|---|---|---|
| Pin in sources.json at the time | `72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e` | `5953747083cae2e693ca979ba58dcfbf0023b86f` |
| `origin/main` on 2026-12-31 | `e364233dd19dd7872957d91f67526b162bf0be6e` | `5953747083cae2e693ca979ba58dcfbf0023b86f` |

`origin/main` is one merge commit ahead of the pin. The two `crates/fv` trees have the same
Git object ID, so every file below `crates/fv` is identical at both revisions and every line
number below holds for both. `python3 Projects/Ziren/ZkmCoreMachine/ZirenDet/check.py --clone
PATH --rev origin/main` repeats the comparison for the Lean half. Run it again before the
deletion. If it fails, refresh the vendored copy first.

## What moved

All 49 files of `crates/fv/lean4`, byte for byte, into
`Projects/Ziren/ZkmCoreMachine/ZirenDet/lean4`. Their file modes and SHA-256 digests are in
[MANIFEST.json](../Projects/Ziren/ZkmCoreMachine/ZirenDet/MANIFEST.json). The committed directory
has the Git tree ID of upstream `crates/fv/lean4`, `bea0d80adeb7501c5061363c86798fc4c4d64b40`.

| Upstream path | Files | Used here by |
|---|---:|---|
| `ZirenDet.lean`, `ZirenDet/Basic.lean` | 2 | Reference only. The extractor writes both into its output directory. |
| `ZirenDet/Spec/{Field,Isa}.lean` | 2 | `Field` in every Picus-based check. `Isa` in AddSub, Alu and the ISA conformance test. |
| `ZirenDet/Tactic/{Lib,Safe,Replay}.lean` | 3 | `Lib` in AddSub, Alu, Memory and the legacy checks. `Safe` in AddSub and legacy reuse. `Replay` in the legacy checks. |
| `ZirenDet/Proof/*.lean` | 14 | `CanonicalWord` in legacy reuse and the selector audit. `OneHot` in the selector audit. The determinism replay compiles the import closure of `GadgetProofs`. |
| `ZirenDet/Bridge/AddSub.lean` | 1 | AddSub negative control. Both of its proofs are `sorry`. |
| `snippets/*.lean`, `snippets/README.md` | 8 | `check/regen_all.sh` in `check-vm-legacy-full` and `check-vm-determinism` |
| `check/pin_statements.py` | 1 | Legacy inventory, reuse, selector and determinism checks |
| `check/check.py`, `split.py`, `leanmod.py`, `flat_det.py`, `flat_gadget.py`, `lift_steps.py` | 6 | Determinism replay, through `check/check.py --no-build` |
| `check/regen_all.sh` | 1 | `check-vm-legacy-full` and `check-vm-determinism` |
| `check/controls.py`, `run_mod.sh`, `test_hints.py`, `test_pin_statements.py`, `check/README.md` | 5 | Not called. Kept so the directory stays complete. |
| `README.md`, `CLAIMS.md` | 2 | Documentation |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `.gitignore` | 4 | Not used. They name Lean and Mathlib 4.33.1. This repository compiles the library with Lean 4.35.0. |

Generated chip files are not committed upstream and were not moved. The snippet generators
under `snippets/tools` are not in Git either. They ship in the archive
`ziren-fv-lean-20261001b.tar.gz`, which this repository pins by digest in
[archive.py](../Projects/Ziren/ZkmCoreMachine/Legacy/archive.py).

## How this repository calls the extractor

Every check extracts the pinned Ziren archive into a temporary directory, deletes
`crates/fv/lean4` from that copy with `detach` in
[vm.py](../Projects/Ziren/ZkmCoreMachine/vm.py), and only then builds and runs `zkm-picus`.
A passing check is therefore evidence that the extractor builds and produces the recorded
output digests without the directory.

| Extractor input | Upstream default | What our calls pass |
|---|---|---|
| Output directory | `--lean-out-dir crates/fv/lean4` ([main.rs line 45](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/fv/picus/src/main.rs#L45)) | `--lean-out-dir` with a temporary directory, in every call |
| Snippet directory | `$CARGO_MANIFEST_DIR/../lean4/snippets` ([lean.rs lines 1908 to 1912](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/fv/picus/src/lean.rs#L1908-L1912)) | `PICUS_SNIPPET_DIR` in every run. An empty directory for base extraction. A copy of the vendored snippets plus the generated ones for regeneration. |
| Regeneration script | `crates/fv/lean4/check/regen_all.sh` | The vendored script, with `PICUS` and `SNIPPET_TOOLS` set |
| Statement scanner | `crates/fv/lean4/check/pin_statements.py` | The vendored file. The loader rejects any other location. |
| Library sources | `crates/fv/lean4/ZirenDet` | The vendored files, copied into the temporary build directory |

The vendored `regen_all.sh` derives two paths from its own location. `lean4` is the directory
above the script, so it copies the vendored `snippets/*.lean`. `repo` is three levels above
`lean4`, which upstream is the Ziren root and here is `Projects/Ziren`. The script only uses
`repo` as the working directory of `zkm-picus` and as the default location of the binary.
We always set `PICUS`. The extractor reads no file relative to its working directory when
it writes Lean, so the result does not depend on that directory.

## Follow-up change in Ziren

### Files to delete

- `crates/fv/lean4`, all 49 tracked files.

### Changes inside `crates/fv/picus`

The crate compiles without the directory. Two defaults would fail silently or write to a
deleted path, so they must change in the same commit.

1. `src/lean.rs`, `snippet_dir()`, lines 1908 to 1912. The fallback
   `CARGO_MANIFEST_DIR/../lean4/snippets` will not exist. `snippet()` and
   `postconditions_snippet()` treat an unreadable file as "no snippet", so a run without
   `PICUS_SNIPPET_DIR` would silently emit chip files without the hand-written proofs.
   Remove the fallback. Make the directory an explicit argument (`--snippet-dir`, keeping
   the `PICUS_SNIPPET_DIR` environment variable) and fail when a named directory does not
   exist. Treat "no directory given" as "no snippets" and say so in the log.
2. `src/main.rs`, line 45. `--lean-out-dir` defaults to `crates/fv/lean4`. A run without the
   flag would recreate the deleted directory. Make the flag required whenever the format
   includes Lean, or default to a directory next to `picus_out`.
3. `src/lean.rs`, `write_project_files()`, lines 2824 to 2902. It writes
   `ZirenDet/Basic.lean` when missing and writes a root `ZirenDet.lean` that imports each
   hand-written module found under the output directory. With the library elsewhere the
   root file contains only `import ZirenDet.Basic`. That is harmless. Update the doc comment,
   which still names `check/regen_all.sh` as the generator of the chip files. The embedded
   text of `Basic.lean` equals the vendored `ZirenDet/Basic.lean` and should stay equal.
4. `src/lean.rs`, line 2810. Every generated chip file starts with `import ZirenDet.Basic`,
   `import ZirenDet.Tactic.Replay` and `import ZirenDet.Proof.GadgetProofs`. The generated
   proofs also name library lemmas such as `ZirenDet.bit_cases`,
   `ZirenDet.GtBytes.gt_bytes_det`, `ZirenDet.OneHot.onehot_lin_det`,
   `ZirenDet.OneHot.onehot2_lin_det` and `Keccak.limb16_inj`. This is the interface between
   the two repositories. Record in the crate README which ZirenDet revision a given extractor
   revision emits for. A rename on either side breaks the other.
5. `src/lean.rs`, module comment, lines 24 to 26. It says `picus_det` is defined in
   `ZirenDet/Basic.lean`. The tactic lives in `ZirenDet/Tactic/Lib.lean`. Fix it and link
   the new home.
6. `README.md`. Lines 92 and 93 pass `--lean-out-dir crates/fv/lean4`. Lines 102 to 112
   describe `crates/fv/lean4` as the Lake project and link `../lean4` and
   `../lean4/README.md`. Point them at this repository.
7. `tests/extract.rs`, `tests/memory_tables.rs`, `tests/u256_shift.rs` and
   `scripts/picus2sr1cs.py` do not read the directory or call the Lean writer. No change.
8. `Cargo.toml` of the crate has no path into `lean4`. No change.

### References outside `crates/fv/picus`

| File at `origin/main` | Lines | Change |
|---|---|---|
| `Cargo.toml` | 20 | None. The only workspace member under `crates/fv` is `crates/fv/picus`. `lean4` is not a member, and `exclude` names only `examples/target`. `Cargo.lock` does not change. |
| `.gitignore` | 65 to 67, 70 | Remove the four `crates/fv/lean4/...` lines and the comment that names `regen_all.sh`. Keep `picus_out/`. |
| `crates/fv/README.md` | whole file | Drop the `lean4/` row and both `lean4` links. Link this repository for the Lean half. |
| `crates/core/executor/tests/spec_vectors/gen_lean.py` | 2, 53 | It writes `crates/fv/lean4/ZirenDet/IsaVectors.lean`. Take the output path as an argument. |
| `crates/core/executor/tests/spec_vectors/gen_decode.py` | 2, 26 | It writes `crates/fv/lean4/ZirenDet/IsaDecode.lean`. Same change. |
| `docs/src/introduction/overview.md` | 39 | It names `crates/fv` as the place of the Lean statements. Say that the extractor is in `crates/fv/picus` and link this repository for the Lean development. |
| `.github/workflows/*.yml` | none | No workflow mentions `fv`, `lean`, `lake` or `picus`. No change. |
| `Makefile`, `README.md` (root) | none | No mention. No change. |
| `docs/paper` | none | No file names `crates/fv`, `ZirenDet` or a path into the Lean project. `ziren-mips32-gpu.tex` line 115 sets `\ndettotal` to 104 and `sections/075_verification.tex` reports the determinism results. These numbers describe the archived run, not the directory, and need no edit for the deletion. If the paper should cite the location of the Lean sources, add this repository. |

`gen_lean.py` and `gen_decode.py` are the only programs outside `crates/fv` that write into
the directory. Their two outputs, `IsaVectors.lean` and `IsaDecode.lean`, are ignored by
`crates/fv/lean4/.gitignore` and are not committed. This repository builds them in
`make check-vm-isa`, the [ISA conformance test](../Projects/Ziren/ZkmCoreMachine/Isa/README.md)
for the 770 programs and 2275 instruction words that `CLAIMS.md` names. The test extracts
only the vector directory of the pinned archive. At the pinned revision the scripts write
below `crates/fv/lean4/ZirenDet` of their own checkout, so the test creates that directory
in its temporary copy. It also passes the output path as an argument and accepts the file at
either place, so it keeps working when the scripts take the path from the command line.
Their digests are pinned and must be reviewed when the pin moves. Since 6caace2 the scripts take the path from
the command line only, and the test no longer creates the old directory.

### Things the deletion removes that have no replacement in Ziren

- The Lake project (`lakefile.toml`, `lake-manifest.json`, `lean-toolchain`). The upstream
  README says the project is built "on the GPU box". After the deletion Ziren cannot build
  `ZirenDet` at all, and any internal job that runs `lake build` in `crates/fv/lean4` must
  move to this repository.
- `check/test_pin_statements.py` and `check/test_hints.py`. They are run by hand upstream.
  They are vendored here and are not yet part of a Make target.
- `check/regen_all.sh` computes the Ziren root from its own location. Once it lives only
  here it should take the Ziren checkout and the snippet directory as arguments. That edit
  must wait until upstream has deleted its copy, because the vendored file has to stay
  byte-identical while the drift check compares the two.

### Order of work

1. Merge the change that vendors the files here. `make check-vm` then passes with the
   upstream directory removed from every staged checkout.
2. In Ziren, apply the changes above and delete `crates/fv/lean4` in one commit.
   Run `cargo build -p zkm-picus`, `cargo test -p zkm-picus` and
   `cargo run -p zkm-picus -- --chip AddSub --format lean --lean-out-dir /tmp/out`.
3. Here, move the pin in `sources.json` to that commit and run `make check-vm`.
   `check-vm-zirendet` then reports that upstream no longer has the directory and keeps
   checking the vendored files against the manifest. The recorded chip digests show whether
   the extractor output changed.
4. From then on the vendored files are the maintained source. Edits here need a new
   manifest (`check.py --write` no longer applies, since there is no upstream copy to read).

## Known weakness carried over

`picus_det` and `picus_safe` close unfinished goals with `sorry`, so generated files always
elaborate. The vendored copy keeps this behaviour. The
[vendored README](../Projects/Ziren/ZkmCoreMachine/ZirenDet/README.md#known-weakness-admitted-goals)
lists, for each check, where `#print axioms` runs in a fresh Lean process.
