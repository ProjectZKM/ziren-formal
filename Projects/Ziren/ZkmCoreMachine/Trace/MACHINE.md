# Instruction and memory row replay

`Jump` and `MemoryBump` use the same field, row layout convention and
execution backends as [SHA replay](rust/REPLAY.md). The [exporter](extractor/machine.py)
runs the Ziren symbolic builder with the existing printer in a disposable
copy of the pinned source. It compares the two local [Jump](extractor/Jump.air)
and [MemoryBump](extractor/MemoryBump.air) fragments byte for byte. Inputs
consist of canonical KoalaBear main columns only.

| Chip | Main | Constraints | Sends | Receives | Byte checks | Output words |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Jump | 50 | 44 | 19 | 4 | 14 | 216 |
| MemoryBump | 14 | 5 | 9 | 1 | 8 | 78 |

The instruction evaluator records the Program lookup and both State
messages. Memory sends check byte bounds on the value after field gating.
The LTU lookup bounds the register address in MemoryBump. Every row exports
the raw multiplicity and ungated payload even when a lookup is inactive.
Cross-row balances, global memory consistency and program execution remain
separate obligations.

## Reproduction

Use the [VM prerequisites](../README.md#reproduction) and start at the repository root.

```sh
trace=Projects/Ziren/ZkmCoreMachine/Trace
stage="$PWD/.work/machine-stage"
python3 "$trace/extractor/machine.py"
lake env python3 "$trace/native.py" --chip Jump --chip MemoryBump \
    --cap 192 --mutations 256 --seed 20261231 --stage "$stage"
python3 "$trace/rust/tests/test_air_reference.py" --stage "$stage" --machine
cargo run --manifest-path "$trace/rust/Cargo.toml" --release --offline --locked \
    --example replay -- "$stage" --machine
cargo run --manifest-path "$trace/rust/Cargo.toml" --release --offline --locked \
    --example mutations -- "$stage" 20261231 --machine
# The native command above runs machine_full.py for this configuration.
```

The [full check](machine_full.py) imports the shared [Lean semantics](Full.lean)
and compiles both reviewed fragments. It reads all five raw input files
and compares 264,930 output words with independent native records and
Byte table membership. Verified vectors appear as `rows/*.full` after
the audit. The fixed regression corpus binds the input names, tagged rows
and module order. The two declarations `Jump.words_iff` and
`MemoryBump.words_iff` relate the final output word to the local validity
predicate for any input array. The runner separately enforces canonical
elements and exact dimensions.

## Interpretation

| Chip | Real observations | Distinct real rows | Zero | Mutations | Accepted base to rejected | Other mutations |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Jump | 43 | 22 | 1 | 1,024 | 782 | 242 |
| MemoryBump | 183 | 183 | 0 | 256 | 169 | 87 |

A Jump row can occur in the selector module and in an instruction
specialization. The other mutations in this run are classified as Unknown
under the [mutation rules](rust/MUTATIONS.md).

The existing `Jump.top` relation checks 44 equations and reports three
selectors. It omits lookups by design. The full check retains this projection
and evaluates all local conditions using the same raw 50-column input. Of
279 selector rows, 25 single-column mutations satisfy every equation but
fail full acceptance. Fifteen fail Byte or Range membership and ten fail
a gated register read bound. For each, Lean recomputes the equations and a
specific failing send in the kernel. The axiom audit covers these 25 concrete
rejections and the two general declarations. The remaining rows are executable
comparisons. The corpus supplies no general proof of Rust, CUDA, extraction
or the absence of other projection differences.
