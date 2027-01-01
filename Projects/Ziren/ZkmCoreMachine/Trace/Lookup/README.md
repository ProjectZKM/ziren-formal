# Replay of local Byte and Range lookups

## Reproduction

Use the [VM prerequisites](../../README.md#reproduction) and Python 3.10 or
later. Start with a fresh stage. The native extractor reuses an existing
`rows/summary`, including a stage created without lookup capture.

```sh
r=Projects/Ziren/ZkmCoreMachine/Trace
stage=.work/lookup-stage
ZF_TRACE_LOOKUP=1 lake env python3 "$r/native.py" --stage "$stage" --chip ShaExtend
(cd "$r/rust" && cargo build --locked --offline --release --features cuda)
python3 "$r/Lookup/test_lookup.py"
python3 "$r/Lookup/benchmark.py" "$stage" .work/lookup-bench --rounds 9 --workers 1
python3 "$r/Lookup/verify.py" "$stage" .work/lookup-audit --workers 1 \
  --devices cpu cuda auto both --profile .work/lookup-bench/costs.txt
```

The chip flag limits the existing Picus comparison. Capture runs on all
included chips in the seven programs below. A retained stage with
`rows/{summary,lookup_bus,byte_table}` suffices for subsequent runs. Choose
new benchmark and audit directories each time. Both scripts compile the
Lookup modules and [Replay.lean](Replay.lean) in the output directory with
the pinned Lean toolchain. For a CPU smoke test, omit `--features cuda`,
pass `--cpu-only` to the benchmark and omit the devices and profile options
from verification. This produces no GPU timings or selection error rates.

## Scope

The [extractor](../extractor/trace_rows.rs) records active local Byte bus
interactions before sampling or deduplication in `alu`, `branches`, `jumps`,
`memory`, `muldiv`, `sha_extend` and `sha_compress`. Python and Rust each
aggregate sends by program, shard and message. Replay requires exactly one
active receiving cell per group, and integer totals below 2,130,706,433.
Each row contains the five message words, table, receiving row index, sent
count and received count. Four output bits record membership, occurrence at
the specified location, positive balance and acceptance. Acceptance requires
both occurrence and balance.

[Python](verify.py) reads the pinned native preprocessed table. Lean evaluates
the extracted table definitions and audits `occurs_sound` and `accepted`.
The latter proves that acceptance implies table membership and equal positive
counts below the modulus. The scripts compare every output bit with Python.
The argument assumes the capture faithfully represents the trace. It covers
active local groups, leaving completeness of extraction, full chip AIR and
global machine consistency open.

The reference capture has 11 shards, 39,272 requests and 10,704 groups.
Of these, 3,043 requests use nine Range groups. The remaining 10,695 groups
use Byte rows. The normalized input including controls has SHA-256
`e01da958cb500cee0e38583b3fbdc5b96503c462034950890e854d1bdf236883`.

| Control | Count | Expected observation |
| --- | ---: | --- |
| One count, tuple or table changed | 186 | Reject |
| MSB row with another low byte | 4 | Same message and acceptance |
| Both counts increased | 62 | Balanced locally, source correspondence unknown |
| Synthetic SLL | 1 | Accept, excluded from timed batches |

`report.json` records hashes, counts, axiom dependencies and device selection.
`sources.jsonl` identifies the original group, first sender and receiver
lines in `lookup_bus` for each executor row and derived control.

## Scheduling measurements

[benchmark.py](benchmark.py) splits messages by the parity of the first
SHA-256 byte of the five little-endian 32-bit words. Repeated occurrences
and controls follow the original message. The reference split yields 5,258
training and 5,446 held-out groups. The cost profile uses training batches
of real rows only. `comparison.json` separates held-out measurements from
all-data runs and distinguishes prefixes, full groups, repeated rows and
mutations. Each batch contributes one selection decision. A miss means
automatic selection differs from the lower CPU or CUDA median, with exact
ties assigned to CPU.

The benchmark rotates CPU, CUDA and dual checks during calibration, then the
four modes per held-out or all-data request. It uses a version 2 setup cost.
The first automatic request and any explicit device warm-up are recorded
separately. Per-batch medians exclude the first round. The raw JSON lines
retain every request in order. Each single request has a local trial index
of one.
The separate process audit measures three fresh invocations per mode,
including raw input aggregation, replay and output writing. Setup time
includes Python reference generation and Lean verification. Operating system
caches are left intact.

### Native capture and paired count controls

After capturing the stage above, build the CPU binary and use a new output
directory. Preparation runs without Python, CUDA or Lean. Keep the raw summary,
bus and preprocessed table alongside the output for independent checks.

```sh
r=Projects/Ziren/ZkmCoreMachine/Trace
cargo build --manifest-path "$r/rust/Cargo.toml" --release --locked --offline
bin="$r/rust/target/release/zf-trace"
"$bin" lookup prepare "$stage" .work/prepared
python3 "$r/Lookup/test_capture.py" "$stage" "$bin"
python3 "$r/Lookup/verify.py" "$stage" .work/reference --binary "$bin" --devices cpu
cmp .work/reference/lookup.rows .work/prepared/lookup.rows
cmp .work/reference/sources.jsonl .work/prepared/sources.jsonl
cp .work/reference/lookup.expected .work/prepared/
"$bin" lookup --device cpu .work/prepared 1
```

Rust checks the program and shard inventory, chip heights, trailers, unique
coordinates, active local weights and receiver slots. It aggregates all senders
for each program, shard and five-word message. The original Python adapter
independently reconstructs the same rows and checks the raw table. The source
labels retain the prior `unknown` value so archived inputs remain comparable.

For the pinned seven programs, 39,272 sends form 10,704 groups. The 10,957
evaluation rows also include 186 local rejections, four alternative MSB
locations, 62 paired count controls and a separate SLL fixture. Each paired
control adds one to both counts. It still satisfies local equality. The
independent capture fixes both original counts, so the difference from that
capture is detectable. This check assumes the captured columns are fixed.
It makes no claim about changing the whole execution consistently.

`capture.tsv` links each paired control to the executor group (zero-based
ordinals), the first contributing sender and the unique receiver (one-based
bus lines). It records the original counts and the increment on each side.
The differential test checks all entries and rejects a substituted sender.
