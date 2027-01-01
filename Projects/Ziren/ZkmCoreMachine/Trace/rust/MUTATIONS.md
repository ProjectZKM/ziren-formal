# Row mutation replay

`mutation::audit` checks the controls emitted by the independent Rust
executor in [trace_rows.rs](../extractor/trace_rows.rs) for ShaExtend and
ShaCompress. Pass a batch from `replay::load`, the generator's seed (default
`20261231`), the CPU output and optionally the CUDA output. Both evaluators
use the same row order and output layout.

For each module the audit reconstructs the original random stream from the
seed and module stem. It checks the selected kept row, excludes columns fixed
by specialization, and checks the old value, replacement, tag and every
unchanged column. A zero row is eligible only when it is the sole source.
Neither chip uses preprocessed columns. Each eligible module must have the
same number of controls. The controls are counted per module, including
repeated draws. The seed binds a draw to the supplied kept rows. It cannot
authenticate a corpus or establish the intended total draw count.

## Reading the report

The reference is the native row evaluation, checked against Lean for the
fields represented by that module. A projected Lean module checks a subset.
The full comparison includes constraints, raw message fields even at zero
multiplicity, byte checks and the local acceptance bit.

| Class | Comparison of the reference control with its source |
| --- | --- |
| `harmful` | An accepted source becomes rejected. |
| `equivalent` | The entire output vector stays identical on this input. |
| `unknown` | Any other change, including acceptance with different message fields. |

A backend misses a harmful control if it accepts it. Only `harmful` supplies
the denominator for that measure. The per-backend `mismatches` counts all
rows with at least one different output word, including unmodified rows.
`verdict_mismatches` counts the subset with a different acceptance bit. Any
mismatch fails `Report::ok()`. Execution, build and malformed-input failures
do not enter these counts. An unrun GPU has null counters in JSON.

`Report::json()` records one example per observed class and first backend
discrepancies. To replay a control, evaluate `base_input`, check
`base_input[column] == old`, then set that cell to `new` and evaluate again.
`Report::cases_json()` gives every control's source, zero-based row indices,
module-local draw ordinal, seed, first reference change and first backend
differences. Reuse the same batch for a row index. A row-level result does
not establish cross-row balance, whole-program correctness or equivalence
for other inputs.

Run the deterministic unit controls from this directory with
`cargo test --locked --offline mutation::`. The GPU arrays used by these
unit tests are fixtures. A hardware run requires the CUDA evaluator.

Replay a staged corpus with `cargo run --locked --offline --release --example mutations -- STAGE 20261231`.

## Fixed-capture follow-up

Run the following against a replay directory containing `stage/rows`, both
resident suites in `sha/` and `machine/`, and the independent Lookup run in
`audit/`. Keep the original tags, draw numbers and row order.

```sh
python3 Projects/Ziren/ZkmCoreMachine/Trace/triage.py "$results" evidence.json
python3 Projects/Ziren/ZkmCoreMachine/Trace/test_triage.py "$results"
```

The second pass explains the 665 accepted controls with changed raw output
at seed 20261231. A nonzero signed difference for a scope, bus and tuple
would break balance if all other rows and endpoints of a balanced trace
were fixed. It does not prove that the sampled rows form a balanced trace.

| Component | Nonzero bus difference | Same active messages and projected ports | Different captured counts |
| --- | ---: | ---: | ---: |
| Jump | 202 | 40 | 0 |
| MemoryBump | 87 | 0 | 0 |
| ShaExtend | 6 | 0 | 0 |
| ShaCompress | 73 | 195 | 0 |
| Lookup | 0 | 0 | 62 |

The 235 equal observations refer only to this row interface. Inactive
payloads can differ. Changing both Lookup counts by one preserves equality
but disagrees with the captured sender and receiver counts. The checker
regenerates all Lookup groups from the executor log before comparing them.
Cases with changed active multisets but zero net change or with different
ports and no bus witness remain unresolved.

There are zero unresolved *under these criteria* for this capture.
The original 2,084 harmful row controls and 63 unchanged or equivalent
controls retain their classes. The 430 context differences need a bus or
capture check and cannot contribute to the denominator for row rejection.
Passing this differential check does not authenticate the source artifacts.

## Accepted controls with a changed output

`triage::review` first checks the seed, the complete reference row and
each supplied backend. It then examines the previously unknown controls
for the four local AIRs. It compares signed multiplicities modulo the
field characteristic per lookup kind and payload. A differing key is a
conditional imbalance with the other rows fixed. If the net is unchanged,
both the active multiset by direction and the validated Lean port values
must match for `SameObservations`. Otherwise the result is `Unresolved`.
None of these classifications changes the original acceptance bit.
Grouped Byte captures have a separate count audit.

With a retained four-chip stage from `Trace/native.py`, run in this crate

```sh
cargo test --release --offline --locked
cargo build --release --offline --locked --example triage
python3 verify_triage.py "$STAGE" target/release/examples/triage
```

The example uses one CPU thread. The Python control reconstructs bus
changes from native text and the corresponding Lean lines, compares
every affected module, draw, key and signed delta and changes one label
to exercise the rejection path. The Rust implementation uses the parsed
row layout in memory and never invokes the Python classifier.

### Single-pass replay

The normal audit now writes `CHIP.impacts.tsv` next to the unchanged
`CHIP.cases.json`. It uses the batch, outputs, pending draw indices and
checked ports already in memory. CPU and GPU differences still prevent
classification. The context label supplements the original verdict.
The standalone triage example remains available for independent testing.

```sh
export ZF_TRACE_PHASE_TIMINGS=1
"$bin" --machine --device cpu "$stage" "$out/machine" 1 20261231 0 1
"$bin" --device cpu "$stage" "$out/sha" 1 20261231 0 1
python3 verify_triage.py "$stage" --audit "$out/machine" "$out/sha"
python3 tests/test_inline.py "$stage" "$bin"
```

Use a fresh output directory for each run. The optional `context_ns` record
on stderr measures the classification and TSV write within replay. Do not
add it to total time again. The Python differential check reads the emitted
records and the independent native and Lean rows. It never launches an AIR
evaluator in audit mode. The test also removes one record and checks that
the missing evidence is rejected.
