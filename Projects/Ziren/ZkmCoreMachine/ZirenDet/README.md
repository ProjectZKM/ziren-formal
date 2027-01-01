# ZirenDet, vendored from Ziren

[lean4/](lean4) is a byte-for-byte copy of `crates/fv/lean4` of
[ProjectZKM/Ziren at 72bd054](https://github.com/ProjectZKM/Ziren/tree/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/fv/lean4).
It holds the hand-written Lean half of Ziren's formal verification. The extractor
`zkm-picus` stays in Ziren under `crates/fv/picus`. Ziren deleted its copy in
[6caace2](https://github.com/ProjectZKM/Ziren/commit/6caace2bf325ebb212e58f7f362e06ffd479c29e), an ancestor of the
revision [sources.json](../../../../sources.json) pins, so these files are now the only copy. The
[migration notes](../../../../docs/zirendet-migration.md) list what that change had to cover.

| Path | Content |
|---|---|
| [lean4/ZirenDet](lean4/ZirenDet) | The `ZirenDet` library: field, ISA model, tactics, gadget proofs and the AddSub bridge |
| [lean4/snippets](lean4/snippets) | Gadget and selector proofs that the extractor splices into generated chip files |
| [lean4/check](lean4/check) | The statement scanner `pin_statements.py`, the splitter and `regen_all.sh` |
| [lean4/README.md](lean4/README.md), [lean4/CLAIMS.md](lean4/CLAIMS.md) | The upstream description and claim list, unchanged |
| [MANIFEST.json](MANIFEST.json) | Upstream path, Git file mode, size and SHA-256 of all 49 files and both license files at the pinned commit |
| [LICENSE-MIT](LICENSE-MIT), [LICENSE-APACHE](LICENSE-APACHE) | The upstream license texts |

The upstream files carry no license header. Ziren's workspace manifest declares
`MIT OR Apache-2.0` for every crate, so the two license texts of that commit are copied here
unchanged and recorded in the manifest.

File modes are kept as well, so the Git tree of [lean4/](lean4) has the same object ID as
upstream `crates/fv/lean4`, `bea0d80adeb7501c5061363c86798fc4c4d64b40`. Compare with
`git rev-parse HEAD:Projects/Ziren/ZkmCoreMachine/ZirenDet/lean4`.

Generated chip files (`ZirenDet/Chips/*.lean`) are not part of the copy. Upstream does not
commit them, and each check regenerates them with the pinned extractor.

## How the checks use it

No check reads `crates/fv/lean4` from a Ziren checkout any more.
[vm.py](../vm.py) provides two functions for this.

- `zirendet()` returns the vendored tree after comparing every file with the manifest.
  A changed, missing or extra file stops the check that asked for it.
- `detach(repo)` deletes `crates/fv/lean4` from the staged Ziren checkout before the
  extractor is built. The extractor then runs exactly as it will after Ziren deletes the
  directory. Its outputs keep their recorded digests.

Every extractor call passes `--lean-out-dir` and `PICUS_SNIPPET_DIR`, so the two defaults
inside `crates/fv/picus` that point at `crates/fv/lean4` are never used.

Lake does not build this directory. The files stay outside the `Projects` globs of the
[lakefile](../../../../lakefile.toml), as do the other machine components. Each check copies the
modules it needs into a temporary directory and compiles them there with Lean 4.35.0.
The upstream `lean-toolchain` and `lakefile.toml` name Lean and Mathlib 4.33.1. They are kept
for the record and are not used.

## Drift check

`make check-vm-zirendet` runs [check.py](check.py) and [its tests](test_check.py). It is part
of `make check-vm`.

1. The vendored tree must equal the manifest, file for file, in content and file mode.
2. While the pinned Ziren archive contains `crates/fv/lean4`, the two file sets must be equal.
   Any changed, added or removed file or changed file mode fails the check and is listed.
3. Once the pinned Ziren revision has no `crates/fv/lean4`, the check passes and says that the
   vendored files are the only copy. Step 1 still applies. This is the case at the current pin.

`python3 check.py --clone PATH --rev REV` compares with any revision of a local Ziren clone
instead of the pinned archive. It only reads Git objects. `--write` refreshes the copy and
the manifest from the pinned archive for review.

## Known weakness: admitted goals

Two upstream tactics close a goal with `sorry` instead of failing. A generated chip file
therefore always elaborates, whether its theorems are proved or not.

- `picus_det` in [Tactic/Lib.lean](lean4/ZirenDet/Tactic/Lib.lean) ends with
  `first | picus_close | sorry`.
- `picus_safe` in [Tactic/Safe.lean](lean4/ZirenDet/Tactic/Safe.lean) catches a timeout or
  any other runtime exception, restores the state and admits every open goal.

The upstream [AddSub bridge](lean4/ZirenDet/Bridge/AddSub.lean) also contains two literal
`sorry` proofs.

The copy keeps this behaviour because it must stay byte-identical. A successful Lean exit
code is therefore no evidence. This repository counts a theorem only after `#print axioms`
in a fresh Lean process reports nothing outside `propext`, `Classical.choice` and
`Quot.sound`, the list in [claims.toml](../../../../claims.toml).

| Check | Theorems | Audit |
|---|---:|---|
| `check-vm-addsub` | 11 | `audit` in [vm.py](../vm.py) runs `lean` on [Audit.lean](../AddSub/Audit.lean). The upstream bridge is a negative control and must depend on `sorryAx`. |
| `check-vm-alu` | 41 | `audit` on [Audit.lean](../Alu/Audit.lean). The staged AIR must contain no theorem, `sorry` or `picus_*` call. |
| `check-vm-cpu` | 5 | `audit` on [Audit.lean](../CPU/Audit.lean). The generated proofs are cut from the staged chip file. |
| `check-vm-memory` | 31 | `audit` on a generated list of all 31 names. The staged AIR must contain no theorem or `picus_safe`. |
| `check-vm-lookup` | 24 | Its own `lean` run on [Audit.lean](../Lookup/Audit.lean). It does not use ZirenDet. |
| `check-vm-legacy` | 129 and 123 | `replay` in [Reuse/check.py](../Legacy/Reuse/check.py) appends `#print axioms` for every theorem and step of both revisions. One archived selector proof must be rejected for `sorryAx`. |
| `check-vm-selectors` | 23 | [transfer.py](../Legacy/Batch/transfer.py) audits each proof in its own `lean -j1` run. Six archived proofs must be rejected for `sorryAx`. |
| `check-vm-determinism` | 102 | [current.py](../Legacy/Batch/current.py) and [replay.py](../Legacy/Batch/replay.py) audit each theorem separately and reject logs with `sorry`, `goal admitted` or `PICUS_OPEN`. [library.py](../Legacy/Batch/library.py) audits every theorem of the library itself. |
| `check-vm-isa` | 3045 examples | [Isa/check.py](../Isa/check.py) names each generated example and prints its axioms. It is a test of the ISA model, not a claim. Every proof must be the line `decide +kernel`, and eight altered examples must be reported false. |

A count is accepted only if the audited name set equals the expected set, so a theorem that
is missing from the audit fails the check as well.
