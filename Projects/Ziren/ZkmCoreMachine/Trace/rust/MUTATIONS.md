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
