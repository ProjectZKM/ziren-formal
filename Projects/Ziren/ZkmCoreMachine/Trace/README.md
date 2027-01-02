# Row tests of the Picus extraction

Every theorem about the core machine starts from the Lean modules that the
[pinned Picus extractor](https://github.com/ProjectZKM/Ziren/tree/bf38a7e3c4427674ecac294372bd715228900a91/crates/fv/picus)
writes. This target compares those modules with the Rust `eval` of each chip on
real rows and on perturbed rows. It is a test. It gives evidence for the
extraction on the rows listed below and proves nothing about other rows.

## Reproduction

Run the target with the [VM prerequisites](../README.md#reproduction).

```sh
make check-vm-rows
```

It is part of `make check-all`. [native.py](native.py) unpacks the pinned
archive into a temporary directory. The [Rust collector](extractor/collect.rs)
applies [columns.patch](extractor/columns.patch), adds the native
[row recorder](extractor/trace_rows.rs) and runs the locked extractor twice. The
first run writes the 72 chip files and one column map per chip. The check
requires the SHA-256 fingerprint of the 72 files that the unmodified extractor
writes, so the patch cannot change the extraction. The second run executes the
programs and writes the rows. Use `--stage DIR` to keep the rows and the Lean
outputs, and `--chip NAME` to evaluate one chip.

The collector uses the Rust standard library and the existing patch tool.
Python authenticates the archive, checks the 72 Lean digests and moves
the finished capture from `pending` to `rows`. An already prepared stage
remains reusable. Choose a new stage to change the seed, cap or lookup mode.

Run the independent pre-migration procedure against a fresh native capture
with the same pinned sources, cap 192, seed 20261231, 256 mutations per
eligible module and active lookup capture.

```sh
lake env python3 Projects/Ziren/ZkmCoreMachine/Trace/extractor/test_collect.py
```

The test compares the complete file sets and bytes of the generated Lean
modules, column maps and row captures. It also checks that the collector
rejects an invalid revision and refuses to overwrite a completed capture.

## Rows

[trace_rows.rs](extractor/trace_rows.rs) assembles 105 programs from MIPS32
machine words and decodes them with the executor's decoder. They cover the
register and immediate ALU forms, the shifts, multiplication and division with
`hi` and `lo`, the conditional moves, `ext`, `ins`, `seb`, `seh`, `wsbh`, `clz`,
`clo`, `teq`, every branch taken and not taken, the four jump forms, all loads
and stores, a memory image, thirteen Linux syscalls, the commits
of both digests, `HALT` and every
precompile. `shard_records` produces the shards of the proving pipeline, and
each included chip traces them with its own `generate_trace` and
`generate_preprocessed_trace`. Each field and curve precompile runs on three
sets of operands. The curve programs use field elements that are not curve
points, because the chips constrain the group formulas only. The
executor rejects eleven decompression attempts whose coordinate has no square
root. The other attempts reach those chips.

A row is the main row, the preprocessed row of the same index and the public
values of its shard. Equal rows of a chip are evaluated once. The padding rows
that `generate_trace` writes are among them. A module covers the rows that
match its selector specialization, and at most `--cap` of them are kept. The
all-zero row of each chip is added as a probe. A chip need not accept it, and
the two sides must agree on it.

## Column map

`--columns` prints the extractor's own `VarLayout`: main column `i` is variable
`i`, the preprocessed and public variables follow two main windows, and fresh
variables start at `fresh`. For each module it prints the variables of the
witness structure `W` in field order. [native.py](native.py) compares that list
with the fields of the generated structure. The map also records, for each
`assert_zero` of `eval`, the conjunct that came from it or that specialization
folded it to zero, and for each `send` and `receive` the conjuncts, helper
calls and ports that it produced.

A fresh variable stands for a shared subterm, for a port value times its
multiplicity, or for the hidden bit or limb of a byte lookup. The row dumper
solves a shared subterm from its binding and every other fresh variable from
the first equation that is linear in it. That step is not trusted, because Lean
evaluates every conjunct on the completed witness and the comparison requires
every binding to hold.

## Lean evaluation

[Eval.lean](Eval.lean) works on the definitions that the proofs use. For a
module `M` and a row `a` it adds

- `M.traceRow a`, the witness with field `i` read from position `i`;
- `M.traceProp a` with the kernel-checked proof `M.traceProp.eq` that it is
  `M.constraints (M.traceRow a)`, and a decision procedure assembled from the
  instances of the conjuncts;
- `M.traceVals_k`, the value of each conjunct: `(x - y).val` for `x = y` and
  zero or one for every other proposition;
- `M.traceIns` and `M.traceOuts` with kernel-checked proofs that they are
  `M.inputs (M.traceRow a)` and `M.outputs (M.traceRow a)`.

The command then evaluates these compiled definitions with `#eval` on every row.
No kernel reduction, `decide` tactic or `native_decide` is involved. Lean 4.35
has no runtime representation for a structure with more than 255 fields, so the
compiled code reads the array in place of the projections of `M.traceRow a`.
It also calls the field operations through seven small functions, which keeps
the compiler from specialising the `ZMod` instances at every use. The
kernel-checked equations cover both rewrites.

[Tables.lean](Tables.lean) gives the five helper relations that Picus leaves
opaque the meaning that [Alu](../Alu/README.md#lookup-meaning) uses: `byte_and`,
`byte_or`, `byte_xor` and `byte_nor` are membership of `(operation, a, 0, b, c)`
in the [extracted Byte table](../Lookup/README.md), and `byte_shr_carry` is
membership of `(ShrCarry, a1, a2, b, c)`. `bitwise_table` and `shr_carry_table`
prove that membership is the arithmetic condition that the evaluator runs. All
other lookups are the range and bit conditions that Picus wrote.

## Comparison

[RowBuilder](extractor/trace_rows.rs) is an `AirBuilder` over field elements. It
runs the chip's `eval` on a row and records every `assert_zero` value and every
message. It shares no code with the extraction. On every row
[compare.py](compare.py) requires:

| Check | Requirement |
|---|---|
| Constraint values | The value of each `assert_zero` equals the value of the conjunct derived from it. A constraint that specialization folded away is zero. |
| Byte lookups | On a row where every `assert_zero` is zero, the message belongs to the Byte or Range table of the Rust chips exactly when its Lean conjuncts and helper calls hold. |
| Interface bounds | The byte bounds on local memory reads and the half-word bounds on local syscall results, which Picus adds, hold in Lean exactly when the Rust message meets them. |
| Ports | Each value that Picus calls an input or output equals the named field of the Rust message times its multiplicity, on the bus and in the direction that the name states. Constant fields and constant multiplicities equal the constants that Picus fixed. Every other port is a preprocessed column, a public value or an annotated column with that value. |
| Verdict | Lean accepts the row exactly when every `assert_zero` is zero, every active byte message is in the table and the interface bounds hold. |
| Real rows | Both sides accept. |

The Byte and Range tables are the tuples that the Rust chips receive on their
preprocessed rows. The dumper also evaluates the lookup columns that the prover
commits to and counts the rows on which they differ from the messages of `eval`.

For each module the dumper perturbs one cell of a random kept row, `--mutations`
times with a fixed seed. Nine perturbations in ten change a main column outside
the specialization, and the others change a preprocessed column. The same
requirements apply to every perturbed row.

Three controls alter the AddSub module: one constraint no longer constrains,
one byte bound no longer bounds and one port names another column. The first
two hold on every real row. The check requires a report for each.

## Results

The default run keeps at most 192 real rows and 256 perturbed rows per module,
with seed 20261231.

| Quantity | Result |
|---|---:|
| Programs traced | 94 of 105 |
| Chips with evaluated modules | 69 of 72 |
| Modules with a real row | 159 of 160 |
| Real rows | 5,257 |
| Perturbed rows | 40,704 |
| Perturbed rows rejected by both sides | 31,727 |
| Perturbed rows accepted by both sides | 8,977 |
| All-zero rows, accepted by both sides | 32, 24 |
| Constraint values compared | 12,782,711 |
| Byte lookups compared | 6,451,291 |
| Port values compared | 4,308,662 |
| Rows whose committed lookup columns differ from the messages of `eval` | 0 |
| Disagreements | 0 |

The eleven programs that the executor rejects are decompressions of a
coordinate without a square root. `Byte`, `Range` and `Program` have no Lean
constraints. `AddSubImm_is_sub` is the module without a real row. Each curve
addition and doubling chip and each `Fp2` multiplication chip has three real
rows, and
`Bls12381Decompress`, `Secp256k1Decompress`, `Poseidon2Permute`,
`ShaCompressControl`, `ShaExtendControl` and `U256XU2048Mul` have one.

On 243 perturbed rows the Lean conjuncts of a byte lookup differ from table
membership: 390 lookups with a multiplicity that is not a bit and 328 `Range`
lookups of `U256Shl` and `U256Shr` whose width flags are not one-hot. An
`assert_zero` rejects each of these rows, so both sides reject them.

The controls report the dropped constraint on 18 perturbed rows, the dropped
byte bound on 4 perturbed rows and the misnamed port on 304 rows. The run took
21 minutes with three workers on a loaded 16-core machine: 3 minutes to build
the extractor and trace the programs and 18 minutes for Lean.

## Limits

- The test covers the rows above. A perturbation changes one cell, so an error
  that needs two changed cells to show is not exercised.
- Picus states a byte lookup under other constraints of the row: its
  multiplicity is a bit, and the flags that select the width of a `Range`
  lookup in `U256Shl` and `U256Shr` are one-hot. On a row that breaks such a
  constraint the Lean conjuncts of the lookup can differ from table membership.
  An `assert_zero` rejects every such row found, so both sides reject it, and
  the check counts these lookups. It fails if one occurs on a row that every
  `assert_zero` accepts.
- `AddSubImm_is_sub` has no real row. The decoder produces `SUB` in register
  form only.
- `Byte`, `Range` and `Program` are tables without constraints. Picus writes an
  opaque relation for them and there is nothing to evaluate.
- The `layerRel` hypothesis of `KeccakSponge` is a statement about sumchecks
  outside the AIR and is not evaluated.
- The shard and clock of a memory message are not ports of an instruction
  chip, so their values are compared only through the constraints.
- The selector postconditions of the `top` modules are theorems and are not
  evaluated. Rows outside every specialization are checked against `top` only.
- The comparison says nothing about the balance of a bus across rows, the
  LogUp argument or the soundness of the determinism proofs.

The default row target also checks [ShaCompress](FULL.md) and
[Jump and MemoryBump](MACHINE.md) with local lookups. It audits the concrete
projection regressions in the Lean kernel. The Jump and MemoryBump check
requires the default cap, seed and mutation count, and both chips.

With `--workers 1 --proof-workers 2`, the full-row support build runs
alongside projection preparation and evaluation. The two Lean processes use
separate output directories. Both must succeed before any complete-row audit
runs. Each invocation still recompiles the local support tree. The default
serial proof mode and module-only checks keep their existing scope.
`python3 Projects/Ziren/ZkmCoreMachine/Trace/test_overlap.py` exercises the
join, exception propagation, cleanup and worker budget.

### Scoped capture

Pass `--selected-rows` with one or more `--chip` arguments to `native.py` to
limit the witness and mutation files. The default still exports every module.
All 72 chip fingerprints, program executions, trace heights, committed message
comparisons and enabled lookup captures remain in scope. A retained subset may
only be reused for chips present in that subset. The summary lists module
counts only for collected chips. To compare the four-chip subset with the
unfiltered exporter, run `lake env python3 Projects/Ziren/ZkmCoreMachine/Trace/extractor/test_selection.py`.

### Picus capture profiles

`native.py --picus-profile dev` uses the existing unoptimized build.
`--picus-profile fast` selects the pinned workspace's fast profile.
`--picus-profile trace` uses Cargo's dev profile with optimization level 2
and no debug information. All three enable debug assertions and overflow
checks. Each has a separate target directory. Changing this option has
no effect on a retained stage. Use a new stage to measure capture and
report first compilation separately from warm execution.

For the optimized `trace` profile the collector materializes the patched
source tree at a stable path under its Cargo target. Every invocation still
unpacks and authenticates the archive. Before running Cargo, the collector
compares the complete fresh input tree with the staged copy, including
directory membership and file bytes. Special files and mismatches fail
closed. The directory key distinguishes revisions and exporter versions
but carries no authority. Cargo and its local build cache remain trusted.
Only sources and build artifacts are reused. Output files, traces, mutations
and all checks are produced anew. Use a clean target if a cache check fails.

For the two AIR exports, run
`python3 Projects/Ziren/ZkmCoreMachine/Trace/extractor/machine.py --stable-source`.
The exporter compares the freshly staged source with the cached build inputs,
passes that manifest to Cargo and runs the binary in the new checkout. This
keeps the output path fresh and preserves the byte comparisons against both
reviewed AIR files. Without the option, the original exporter is the control.

Test build-input invalidation independently of the long machine builds.

```sh
t=Projects/Ziren/ZkmCoreMachine/Trace/extractor
mkdir -p .work
rustc --edition=2021 --test "$t/collect.rs" -o .work/test-collector
.work/test-collector
rustc --edition=2021 "$t/test_staged.rs" -o .work/test-staged
.work/test-staged
```

The offline Cargo test runs a small package from independent unpack directories.
It checks Cargo's actual freshness reports and executes the resulting binaries.
Edits to source, patch bytes, generator input, the lockfile, a toolchain file
and compiler flags must each select a new target. Restoring the original inputs
must recover the original executable. This control does not run Ziren.

### Full source invalidation controls

For the two real builds, first run a clean successful capture with the same
flags. Each control extracts a new authenticated checkout and changes only
a Rust library in that disposable checkout. Expect a new target, a diagnostic
from rustc for the exact marker, and no promoted output. A patch error,
timeout or unrelated Cargo failure fails the control. A changed build can
take as long as a cold compile. Keep the flags and project checkout fixed
throughout the test.

```sh
t=Projects/Ziren/ZkmCoreMachine/Trace
export CARGO_BUILD_JOBS=1 CARGO_INCREMENTAL=0 ZF_TRACE_LOOKUP=1
python3 "$t/extractor/machine.py" --stable-source
python3 "$t/extractor/test_rebuild.py" air
lake env python3 "$t/native.py" --selected-rows --picus-profile trace \
  --chip ShaCompress --chip Jump --chip MemoryBump --chip ShaExtend
lake env python3 "$t/extractor/test_rebuild.py" picus
```
