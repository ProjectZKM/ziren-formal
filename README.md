# Ziren Formal

Phase 1 checks how far [Plonky3-lean](https://github.com/Plonky3/Plonky3-lean) can be reused across three projects. One Lean development connects two implementations of KoalaBear arithmetic. A second connects the bytes written by Ziren and Metis. The project Rust sources remain unchanged.

## What was checked

|Project and pinned source|Reuse and result|
|---|---|
|Ziren [`words_to_bytes_be`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/prover/src/utils.rs#L170-L177)|The extracted loop terminates and writes eight words in big-endian order. Its 32-byte result agrees with the specialized Metis key encoder.|
|ziren-metis [`range_word` and `vkey_commitment`](https://github.com/ProjectZKM/ziren-metis/blob/c81d3a277b15b63262e8b3759a43791074123791/crates/aggregation/src/lib.rs#L300-L323), [DA type](https://github.com/ProjectZKM/ziren-metis/blob/c81d3a277b15b63262e8b3759a43791074123791/crates/da/src/lib.rs#L85-L119)|The projected range encoder writes the first start height, last end height, first start time and last end time, in that order. The fixed eight-copy key encoder shares the Ziren byte specification. The native tests cover the original iterator and Alloy types.|
|bitcoin-stark-verifier [`KbOp::apply`](https://github.com/GOATNetwork/bitcoin-stark-verifier/blob/82a7b505b668038704ef90ddca1bed2191863d14/whir-gc/src/binary_tape.rs#L84-L103)|For every canonical input pair, checked u128 addition, subtraction and multiplication modulo 2,130,706,433 agree with Plonky3 construction, Montgomery arithmetic and decoding. Both computations succeed.|

The two ZKM projects lock the same Plonky3 fork. The Bitcoin project and Plonky3-lean each pin a different upstream revision. All three revisions yielded identical text for the **18 selected scalar declarations**. This lets us reuse the upstream KoalaBear proofs in [Arithmetic.lean](Formal/Arithmetic.lean). [Encoding.lean](Formal/Encoding.lean) uses upstream array, slice and iterator lemmas. The six theorem statements and their Lean axioms are summarized in [STATUS.md](STATUS.md). Read [TRUST.md](TRUST.md) for the scope of the source comparisons and the remaining assumptions.

## Reproduce

Use Git, Make, Python 3.12 or later and [elan](https://github.com/leanprover/elan). Run commands from the repository root. `lean-toolchain` selects Lean 4.35.0. `lake-manifest.json` locks the Lean dependency graph. The following checks the committed models and proofs.

```sh
lake exe cache get
make proof
```

For the full check on Linux, also install curl, rustup and the build dependencies for Cargo. The tool versions come from the pinned [extractor configuration](https://github.com/Plonky3/Plonky3-lean/blob/9ca9e91f2ec518fe9f6b02a6e829d028196a1065/toolchain.toml). Use a dedicated Cargo installation directory if you already have a different version of cargo-hax.

```sh
rustup toolchain install nightly-2026-09-17 --profile minimal \
  --component rustc-dev --component llvm-tools --component rust-src \
  --target thumbv7em-none-eabi
export RUSTUP_TOOLCHAIN=nightly-2026-09-17
export PATH="$PWD/.work/tools/bin:$PATH"
cargo install --locked --root "$PWD/.work/tools" --git https://github.com/cryspen/hax \
  --rev 721d1a2710b1d7020a0b32de7291fe791885d215 cargo-hax
python3 scripts/sources.py
(cd .work/kernels && cargo hax tools install)
make check
make negative
```

`make check` runs the following steps in sequence.

1. Build the Lean modules, check all six `#print axioms` results against [claims.toml](claims.toml) and reject a stale status report. Run `make status` to regenerate the report after reviewing a claim change.
2. Check the hashes of project sources and Cargo lockfiles against [sources.json](sources.json). Check the Plonky3 package revisions in each lockfile. Generate the original and projected Rust slices. Run [native tests](tests/native.rs) against each Plonky3 archive in a separate locked Cargo graph.
3. Re-extract the projected Rust with Hax, Charon and Aeneas. Compare all five compiled project modules under [Kernels](Kernels) after normalizing final newlines. Re-extract the selected Plonky3 definitions from each of the three archives and compare them to Plonky3-lean. See [extract.py](scripts/extract.py) for the exact declaration list.

`make negative` is an independent control. It first checks the original proofs, then changes multiplication to addition in a temporary copy of the extracted tape operation. It requires the build to fail inside `tape_correct`.

The initial run needs network access to GitHub and Cargo dependencies. Source archives, temporary Rust crates and Hax logs live in `.work/`. Lean packages and build products live in `.lake/`. Both directories are ignored. The scripts never write to any of the three project trees.

## Reference run

Each of the three revisions passed the **same** deterministic corpus of 10,036 canonical pairs × 3 operations, 10,003 key encodings and 10,003 range encodings. The pairs comprise all 36 combinations of six edge values and 10,000 pseudorandom pairs. The byte oracles use shifts independent of the native `to_be_bytes` calls. These tests exercise the source-to-model assumptions described in [TRUST.md](TRUST.md). The Lean proofs quantify over all inputs satisfying their hypotheses.

The next useful extensions are a verified translation for the Metis iterator, a Ziren compression program or AIR instance, and the Bitcoin tape's operand invariants. Each requires a separate claim and evidence.
