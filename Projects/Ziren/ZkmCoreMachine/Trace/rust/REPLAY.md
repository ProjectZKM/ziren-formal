# SHA trace replay

Create a fresh stage using the [VM prerequisites](../../README.md#reproduction).
The native test runs the existing Lean evaluator and Python comparator
independently. Old stages lack the main-column records and must be regenerated.

```sh
trace=Projects/Ziren/ZkmCoreMachine/Trace
lake env python3 "$trace/native.py" --chip ShaExtend --chip ShaCompress \
    --cap 192 --mutations 256 --seed 20261231 --stage .work/sha-stage
cargo test --locked --offline --manifest-path "$trace/rust/Cargo.toml" --lib replay::
cargo run --release --locked --offline --manifest-path "$trace/rust/Cargo.toml" --example replay -- .work/sha-stage
```

For each chip, load the batch and compute the flat input before starting
an evaluator timer. Validate every returned word outside the timer.

```rust
use zf_trace::{air::{Chip, evaluate}, replay::load};

fn replay(stage: &std::path::Path) -> Result<(), String> {
    for chip in [Chip::ShaExtend, Chip::ShaCompress] {
        let batch = load(stage, chip)?;
        let input = batch.inputs();
        let actual = evaluate(chip, &input, 4)?;
        println!("{chip:?} {:?}", batch.check(&actual)?);
    }
    Ok(())
}
```

## Evidence and scope

The loader reads only the supplied stage. It checks module names and row
counts against `rows/summary`, binds the layout and port map in
`columns/<chip>.json` to both evaluated headers, and reads four synchronized
records per module.

| Record | Evidence |
| --- | --- |
| `.main` | Original main columns before specialization, with source or mutation tag |
| `.rows` | Lean witness, including auxiliary variables. Every shared main column and fixed selector must agree. |
| `.rust` | Original chip's `eval` values and raw sends followed by receives, including inactive fields |
| `.lean` | Lean conjuncts, decision and input/output values |

Expectation construction does not invoke the tested evaluator. Full acceptance
requires zero native constraints, membership of active Byte tuples in the
native `rows/byte_table` and the bounds on gated memory read values. The loader
checks the Lean port values against the gated messages. As in
[compare.py](../compare.py), the Lean Byte relation presumes the other
constraints and is compared with table membership when those constraints hold.

`ShaCompress.top` omits lookup conditions. Picus sets its outputs to
the three selector columns in declaration order
([builder](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/fv/picus/src/main.rs#L145-L152),
[columns](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/core/machine/src/syscall/precompiles/sha256/compress/columns.rs#L109-L114)).
The loader checks those outputs and the projected decision separately.
`Stats.projected` counts these rows. `Stats.projection_only` counts rows
accepted by that projection and rejected by full native evaluation. Every
backend must match the full native result, including on such rows.

`Stats.real` counts records across modules. `Stats.unique_real` deduplicates
the program, shard and original row index within a chip. Mutations retain
their module identity and are checked against the named source row.
The stage, source pin and toolchain are trusted inputs. This test gives
finite row evidence. Cross-row message balance and whole-machine
correctness require additional verification.
