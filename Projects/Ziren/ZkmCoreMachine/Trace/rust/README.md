# SHA trace backends

The CPU evaluator uses stable Rust with no external crates. The optional
device backend requires CUDA and a C++17-capable nvcc. Both return every
constraint residue, the multiplicity and raw fields of each send and receive,
the Byte membership bits and the local verdict. The Python interpreter
independently parses the expressions and reads the executor's Byte table.

## Reproduction

Create the stage in [REPLAY.md](REPLAY.md), then run these commands in
this directory. Use absolute paths for STAGE and a **new** OUT directory.

```sh
cargo test --release --locked --offline
python3 tests/test_air_reference.py --stage "$STAGE"
cargo build --release --locked --offline
mkdir "$OUT"
target/release/zf-trace "$STAGE" "$OUT/rows" cpu 8 20261231 7 512 > "$OUT/backend.jsonl"
python3 benchmark.py "$STAGE" "$OUT" --rounds 7 --factor 4
```

For an allocated device select its UUID with CUDA_VISIBLE_DEVICES and use
a fresh OUT. The following build targets an RTX 5090.

```sh
export CUDA_HOME=/usr/local/cuda ZF_CUDA_ARCH=sm_120
export LD_LIBRARY_PATH="$CUDA_HOME/lib64:$LD_LIBRARY_PATH"
cargo build --release --locked --offline --features cuda
cargo test --release --locked --offline --features cuda --test device -- --ignored
mkdir "$OUT"
target/release/zf-trace "$STAGE" "$OUT/rows" cuda 8 20261231 7 512 > "$OUT/backend.jsonl"
python3 benchmark.py "$STAGE" "$OUT" --rounds 7 --factor 4
```

Arguments specify stage, new batch directory, backend, CPU workers, seed,
rounds and largest power-of-two repetition factor. Zero rounds runs only the
audit. Explicit CUDA errors fail the run. With `auto`, CPU is used in a
CPU-only build or if CUDA initialization fails. After device selection,
runtime errors always propagate. The CUDA binary requires the runtime library
at startup. The CPU-only binary works without the toolkit or a driver.

## Measurements and limits

- The audit reads the synchronized text files, checks each evaluated field
  and validates the [mutation stream](MUTATIONS.md). It exports **native
  expected** results. A ZFR1 file has a four-byte magic followed by input
  width, output width, row count, then inputs and expected outputs interleaved
  per row. All integers are little-endian u32. Never treat these benchmark
  files as independent evidence of the original program or proof.
- `stage` measures rereading the saved text and the full Byte table, checking
  the Lean projections, evaluation and comparison, including controls.
  `saved` runs the existing Python comparator over already evaluated Lean
  and native outputs, with the table initialized once. Neither reruns Lean.
- `real` deduplicates executor row tags across modules. A factor above one
  repeats that corpus in memory. The `mutated` and zero controls stay
  separate. Each timed run rereads a compact file, decodes it, prepares the
  inputs, evaluates and compares **all** results. The Python timing uses
  the independent interpreter. Results include CUDA transfers, launch,
  synchronization and readback, with a maximum of 8,192 rows per launch.
- Trial zero warms the particular shape. Subsequent trials rotate the
  backend order. The JSONL logs keep initialization and all trials.
  `summary.json` reports medians and extrema after warmup. CPU evaluation
  includes validation, allocation and worker scheduling. CUDA events record
  kernel time only. Transfer times are host wall times. Measure native
  staging and compilation separately.
- The benchmark does not authenticate stage provenance. Retain the input
  hashes, tool versions and native extraction logs. These tests do not
  establish cross-row consistency, transaction throughput or proof speed.
