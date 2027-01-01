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
audit. Explicit CUDA errors fail the run. With `auto`, CPU is used without a matching profile, in a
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

## Selecting a device

```sh
# An explicit mode times only the requested backend.
target/release/zf-trace --device cpu "$STAGE" "$OUT/cpu" 1 20261231 7 16
# Run these commands on an allocated GPU using a CUDA-enabled build.
python3 experiment.py "$STAGE" "$OUT/calibration" --workers 1 --rounds 9 --factor 256
target/release/zf-trace --device auto --profile "$OUT/calibration/costs.txt" "$STAGE" "$OUT/auto" 1 20261231 7 16
target/release/zf-trace --device both "$STAGE" "$OUT/both" 1 20261231 0 1
```

- CPU and CUDA always check the original reference. The untimed control
  preparation in a CUDA audit also computes CPU values for the mutation
  report. Mode `both` compares every word on every call. A difference
  writes the first mismatched input, output offset and both values to
  `difference.json` and stops. Explicit CUDA and dual runs fail without
  a device. No path retries a divergent result on another backend.
- The default for `auto` is CPU without a cost sample. A profile contains
  `zf-row-cost-v1 WORKERS` and rows of `CHIP COUNT CPU_NS GPU_NS`. For sizes
  in [COUNT, 2 × COUNT), use the largest matching count for this chip.
  Select CUDA only when the median GPU cost beats CPU by more than 5%.
  Initialize lazily and record initialization failure as `cuda_unavailable`.
  Timing profiles are local performance hints. Regenerate after changing
  device, host, CPU affinity or compiler. They never supply reference values.
- Calibration uses even-numbered source rows. The holdout uses odd ones,
  retaining the same split for all mutations of one source. Only timings
  of real batches and their repetitions enter the profile. The complete
  audit and text stage always check all records. The all-rows series
  overlaps training. CPU, CUDA, auto and both consume byte-identical
  benchmark batches within each split.
- `comparison.json` separates test and all-rows results. It includes three
  new-process audits per mode with warm OS caches, startup, a warmup per
  shape, medians, extrema and selected devices. A miss counts a choice
  differing from the lower CPU/CUDA median, even in the tie margin.
  Signed differences include run-to-run noise. GPU initialization can
  outweigh steady-state savings for one-off work. The measured bands
  apply only to the stated inputs and machine.

## Keeping a device resident

```sh
python3 resident.py "$STAGE" "$OUT/pair" --workers 1 --rounds 12 --factor 256
printf 'ShaExtend real 1 1\nShaCompress real 256 64\n' |
  target/release/zf-trace --resident --device auto --profile "$OUT/pair/cold-costs.txt" \
     "$STAGE" "$OUT/live" 1 20261231 0 1
```

A process first checks the complete saved text, then writes a ready record.
Each subsequent stdin line names a chip, group (real, mutated or stage),
factor and number of checks. Only real batches permit expansion. Requests
are bounded to powers of two up to 512, 65,536 rows and 1,024 repetitions.
Each check rereads the saved inputs, recomputes and verifies every result.
The process owns its stream and reusable device allocations until EOF.
Separate CPU and CUDA host result buffers retain capacity up to their largest
requests. CPU rows are cleared before use. CUDA copies back the current
result prefix in full. Each result borrow ends before the next request.
All modes still validate every input and compare every output word.
Any discrepancy or invalid request stops the session.

Version 2 adds the measured device setup cost in ns to the profile header
`zf-row-cost-v2 WORKERS SETUP_NS`. A cold automatic worker defers setup
until the measured saving times the number of remaining confirmed repeats
exceeds that cost. Warm workers use the original 5% margin. Version 1
retains the warm-only policy. Versions 2 and 3 account for device startup. Calibrate again when the operating environment changes.

Use three or five fresh calibration processes to opt into a version 3
profile. Single calibration remains the version 2 default. Each paired
process needs at least four timed rounds. The paired estimate is the median
of per-round CPU minus CUDA times when a strict majority of pairs favor
CUDA, and zero otherwise. The pooled estimate is its median across processes.
A version 3 row stores CPU cost and effective GPU cost (CPU cost less
estimated saving, clamped to one nanosecond). The device is eligible for
any positive saving and still has to amortize setup on cold requests.
Regenerate profiles when changing binaries or operating conditions.

```sh
python3 resident.py "$STAGE" "$OUT/sha" --workers 1 --rounds 20 --factor 256 --compare --calibrations 3
python3 resident.py "$STAGE" "$OUT/machine" --machine --workers 1 --rounds 20 --factor 256 --compare --calibrations 3
```

With `--compare`, a second warm Auto worker uses a version 2 profile fit
to the final training process alone. The benchmark records both selections
against identical explicit timings in `resident.json` under `baseline` and
`series`. Input hashes must agree across workers. Calibration times appear
in `calibration-ms.json` for pooled runs. The profiles contain no reference
answers.

The paired experiment rotates CPU, GPU and dual checks on training
rows. The dual check exercises a second device context during calibration.
Only explicit CPU and GPU timings enter the profile. The four modes rotate
for each held-out request on the same allocated GPU. Each round visits all
batch sizes to spread transient costs across the samples. The harness sends `warm` to the auto worker after measuring cold
decisions. This explicitly prices any outstanding setup before the warm
comparison. The runtime never sends this command itself. It reports startup, the first amortized request,
subsequent checks, in-process latency and pipe round trips separately.
Compare per-mode medians for the same split, group and factor. Differences
near the crossover can change sign across runs.

## CPU instructions and local memory

Select `--machine` to run Jump and MemoryBump. Generate a separate corpus
with `--chip Jump --chip MemoryBump` in the same native command as
[the SHA replay](REPLAY.md). The default two SHA chips remain available.

```sh
python3 ../extractor/machine.py
python3 tests/test_air_reference.py --stage "$STAGE" --machine
cargo run --release --locked --offline --example replay -- "$STAGE" --machine
cargo run --release --locked --offline --example mutations -- "$STAGE" 20261231 --machine
target/release/zf-trace --machine --device both "$STAGE" "$OUT/machine" 1 20261231 0 1
python3 resident.py "$STAGE" "$OUT/pair" --machine --rounds 12 --factor 256
```

The four-mode run requires the CUDA build described above. The interpreter
and both compiled evaluators use the column order of the original chip.
Calibration uses 11 even-index Jump rows and 88 odd-index MemoryBump rows.
The holdout has 11 and 95 rows respectively. Selecting the smaller half for
training bounds the lowest comparison size. The corpus also includes
specializations and mutations. Jump.top checks a projection in Lean and
reports disagreements with the complete native lookup decision separately.
This comparison covers neither the entire CPU nor global memory consistency.


For the pinned integrated run, set `ZF_TRACE_LOOKUP=1` on the initial
`native.py` extraction with all four chip flags (ShaExtend, ShaCompress,
Jump and MemoryBump). Use `--require-full` on both Python reference
commands to check each complete Lean vector for ShaCompress.top, Jump
and MemoryBump. See [Lookup](../Lookup/README.md) for the grouped bus
audit. Run `python3 tests/test_rotating.py` to check pairing and exclusions.

## Paired measurements

On an EPYC 9355 with one worker pinned to CPU 123, CUDA 12.8, RTX 5090
and Rust 1.100.0-nightly, the two commands above were run three times
on the seed 20261231 capture. The first request for each shape warmed the
process. The remaining 20 requests per shape rotated the modes. Times in
ms sum the per-batch medians of the resident checks including read, decode,
dispatch, transfers and verification. IPC and calibration are separate.

| Input | Batches | CPU | CUDA | Both | v2 | v3 | Wrong route v2 / v3 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Held out | 12 | 0.827 | 2.345 | 2.793 | 0.855 | 0.905 | 0 / 0 |
| Held out, repeated | 96 | 212.248 | 84.047 | 313.495 | 74.284 | 77.027 | 7 / 8 |
| All rows | 12 | 1.634 | 3.172 | 4.163 | 1.687 | 1.705 | 0 / 0 |
| All rows, repeated | 96 | 437.214 | 155.657 | 627.549 | 153.857 | 146.616 | 4 / 5 |

Only the first two rows exclude training tags. Repeated batches use the
same records at factors 2 through 256. Both policies selected CPU on the
original sizes. Held-out ShaExtend had no wrong routes. The measured winner
for MemoryBump at 24,320 rows differed from both policies in three runs.
Pooling costs extra and did not consistently improve routing. It remains
opt-in. Keep independent measurements when changing hardware or workload.
No block proving or Lean elaboration is timed in these figures.

### Regenerate the symbolic AIR

From the repository root run
`python3 Projects/Ziren/ZkmCoreMachine/Trace/extractor/machine.py` and
`python3 Projects/Ziren/ZkmCoreMachine/Hash/check.py`.
The first command builds [the Rust selector](../extractor/machine.rs) in a
fresh pinned checkout and compares both output files byte for byte. The
second reproduces all six hash modules and the sample with the same symbolic
printer. Python handles the source pin, workspace and comparisons. Rust
selects the AIRs, rejects unsupported forms, prints the constraint and
lookup expressions and writes each trace file. The independent
[Python interpreter](../air_reference.py) still reads the reviewed files.
