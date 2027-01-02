# Recursion Builder IR

The experiment covers completion, the Compose loop, the callers and the Shrink
public-value tail at Ziren revision `bf38a7e3c4427674ecac294372bd715228900a91`.
It separates three questions.

1. **Generation.** Which instructions does the Rust program emit for this builder configuration?
   The probes compile pinned Rust in a temporary workspace. Source correspondence is empirical.
2. **Translation.** Which registers and checks does the exported stream denote?
   [BuilderIR](../Lib/BuilderIR.lean) defines concrete and symbolic execution.
   `lower_correct` proves their agreement for every scalar instruction list, including
   the final store and the order of obligations.
3. **Execution.** When do the obligations hold, and what is the resulting public row?
   The [completion](../Projects/Ziren/ZkmRecursionCircuit/Proofs/AssertComplete.lean) and
   [composition](../Projects/Ziren/ZkmRecursionCircuit/Proofs/Compose.lean) proofs answer this
   for the extracted models over a field. Backend assembly and protocol security are separate obligations.

## Reproduction

Use the [repository toolchain](../README.md#reproduction). The independent experiment needs
the pinned Rust nightly and Lean dependencies. Run `make check-ir` to regenerate the four
models and compare them byte for byte. The command writes the traces to
`.work/ir/complete.trace` and `.work/ir/compose.trace`. It also recompiles source
mutations in the disposable workspace. Run `make proof` for the public theorem audit
and `make negative` for independent changes to the Lean artifacts.

Run `make check-complete` to exercise the broader recursion checks. The
[module inventory](../Projects/Ziren/ZkmRecursionCircuit/modules.toml) distinguishes two
forms of source correspondence.

| Modules | Evidence |
|---|---|
| AssertComplete, Compose, Callers, Shrink | The Rust probes and trace translators regenerate these four files. |
| Branch, Inner, KeyPaths, Programs | Reviewed templates receive the compiled transition table, coordinate order, path and selector expressions, and host digest modes respectively. The translator checks each insertion site and regenerates the file. |
| Reviewed models | A single Lean file defines each model. Its SHA-256 digest fixes the reviewed text. The registered check validates selected source expressions, builder traces or Rust assertions. |

The [trust analysis](../TRUST.md) describes the scope of each observation.
After changing a reviewed model, verify the source correspondence and update
the digest in the same review. `python3 tools/extract.py --write-projects`
updates generated files only. Run `python3 Projects/Ziren/ZkmRecursionCircuit/extractor/test_recursion_models.py`
to exercise changes to the inventory, digests, observations and templates.

| Input | Builder instructions | Observations |
|---|---:|---|
| Completion | 122 | 79 assignments, 42 equalities and one inequality |
| First child | 4,056 | 1,205 scalar comparisons, three decompositions, one hash and 240 output words |
| Each subsequent child | 4,049 | Same interface, with access to the previous accumulator |

The [completion probe](../Projects/Ziren/ZkmRecursionCircuit/extractor/rust/assert_complete.rs) calls the original function
on distinct registers for the 248 public words and the independent flag. The export preserves
register numbers and immediates. Lean reduces symbolic execution of the entire trace to the
extracted comparisons by definitional equality. `Formal.complete_replay` therefore relates
concrete execution to `Formal.assert_complete_iff` for every input. The public slot map and
the translation from the Rust enum to the register trace remain trusted.

The [syntax pass](../Projects/Ziren/ZkmRecursionCircuit/extractor/ir/src/main.rs) locates initialization, the enumerated loop
and the output assignments before the digest. It substitutes a sequence of symbolic rows for
the parallel shard verifier's output. It copies the output assignments onto a snapshot after
each iteration. The first-child test is the only supported explicit use of the loop index.
The pass operates on Rust syntax trees and passes the loop body to the original compiler.
The [probe](../Projects/Ziren/ZkmRecursionCircuit/extractor/rust/fold.rs) runs the real builder on one, two, three and five
children. The initializer rejects an empty list. The three-child trace accounts for all 12,154 instructions.

The [decoder](../Projects/Ziren/ZkmRecursionCircuit/extractor/builder_ir.py) checks register definitions and instruction counts.
The [lane grouping pass](../Projects/Ziren/ZkmRecursionCircuit/extractor/fold.py) compares every operand and index in each
uniform vector or Cartesian product. The decoder checks that subsequent transitions
coincide after renaming. The [fold driver](../Projects/Ziren/ZkmRecursionCircuit/Fold.lean) supplies the nonempty
list structure, the hash interface and the wiring between steps. `Formal.compose_iff`
holds by induction for arbitrary lists in that model. The finite probes test the Rust
correspondence. They do not prove the generalization from observed transitions to all Rust
executions. The syntactic cut, public layout, grouping and gadget recognition remain trusted.
There is no register-by-register Lean replay of the full Compose trace.

The hash recognizer checks zero initialization, permutation wiring and the exact 240 input
slots. The digest function remains a parameter. The bit recognizer rebuilds each gadget
and compares its operands and instructions before introducing a range predicate.
[Bounds](../Projects/Ziren/ZkmRecursionCircuit/Proofs/Bounds.lean) covers the range interpretation.
The proof assumes the shard interface, the selected field and configuration, and any
digest transport and binding premises of the downstream claims.

The [source controls](../Projects/Ziren/ZkmRecursionCircuit/extractor/check_ir.py) replace the accumulator addition with
subtraction and check that exactly the five global sum lanes change in each step.
Changing the first-child guard to index two fails the syntax pass. Reversing the
completion inequality fails the native valid witness. Separate Lean controls alter a
register comparison, a decoded comparison, a continuity check and two output equations.

## Call boundaries and root consumers

The [syntax pass](../Projects/Ziren/ZkmRecursionCircuit/extractor/ir/src/tails.rs) selects the tails of `verify_core_jagged`
and `verify_compress_jagged` from the assignment of the completion flag. It selects
the tail of `verify_wrap_jagged_core_with` from the public-value binding after shard
verification. The [caller probe](../Projects/Ziren/ZkmRecursionCircuit/extractor/rust/callers.rs) exercises both CPU
cases of Normalize and all four Compose digest modes. Each trace must account for
the digest, the completion checks and the unique final public-value commit.

The decoder renames inputs by boundary role and intermediate registers by definition
order. It compares every opcode, immediate and operand with the standalone completion
trace. This check establishes agreement on six observed builder configurations.
`Formal.root_replay_iff` proves that successful register replay with a linked consumer
guard is equivalent to the prescribed projection, a committed completion flag of one
and the completion predicate on the pre-commit row. Only the completion slot is linked.

The [Shrink probe](../Projects/Ziren/ZkmRecursionCircuit/extractor/rust/shrink.rs) checks four digest modes, optional
verification keys and both commit branches. The guard is read directly from the first
comparison and must agree across the 16 configurations. The key and digest offsets
come from the native column map. Moving the guard from `is_complete` to
`contains_execution_shard` in the original source changes the generated slot from
237 to 238. Dropping the completion disjunct of `verify_shrink_with` causes extraction
to fail.

The host pass projects a top-level rejection or one of its disjuncts. Each must return
`InvalidPublicValues` on a completion mismatch. This assumes the branch is reached
and its identifiers resolve as expected. Other conditions, control flow to the branch,
the full Shrink program and the compiled backend remain outside this result.

## Direct Hax experiments

[Plonky3-lean](https://github.com/Plonky3/Plonky3-lean/blob/9ca9e91f2ec518fe9f6b02a6e829d028196a1065/toolchain.toml)
pins Hax `721d1a2710b1d7020a0b32de7291fe791885d215`, Charon `nightly-2026.10.17`,
Aeneas `build-41977a5` and Rust `nightly-2026-09-17`.
The [experiment driver](../Projects/Ziren/ZkmRecursionCircuit/extractor/direct.py) checks those tools and passes the upstream
Rust flags and Charon scope options to the unmodified circuit crate with default features
disabled. Each invocation prints the exact command and creates a fresh output directory.
These are diagnostic commands. Failures on the pinned revision are expected.

```sh
python3 Projects/Ziren/ZkmRecursionCircuit/extractor/direct.py complete
python3 Projects/Ziren/ZkmRecursionCircuit/extractor/direct.py compose
python3 Projects/Ziren/ZkmRecursionCircuit/extractor/direct.py complete --target host
python3 Projects/Ziren/ZkmRecursionCircuit/extractor/direct.py complete --target host --opaque-builder
python3 Projects/Ziren/ZkmRecursionCircuit/extractor/direct.py compose --target host --llbc-only
python3 Projects/Ziren/ZkmRecursionCircuit/extractor/direct.py shrink --target host --llbc-only
```

| Charon root under `zkm_recursion_circuit::machine` | Target | LLBC bytes observed | Result |
|---|---|---:|---|
| `complete::assert_complete` and `compress_jagged::verify_compress_jagged` | thumbv7em-none-eabi | — | Dependencies require `std`. Rust reports E0463 before LLBC generation. |
| `complete::assert_complete` | x86_64-unknown-linux-gnu | 1,944,824 | Aeneas reports mixed recursive declarations and exits with code 2. |
| Same root with opaque Builder and builder module | x86_64-unknown-linux-gnu | 1,944,908 | The same declaration error remains. |
| `compress_jagged::verify_compress_jagged` | x86_64-unknown-linux-gnu | 94,261,840 | Aeneas reports mixed declarations, then reaches 420 seconds. Peak RSS 17.2 GiB. |
| `wrap::verify_wrap_jagged` | x86_64-unknown-linux-gnu | 81,743,686 | Aeneas reports mixed declarations, then reaches 420 seconds. Peak RSS 17.4 GiB. |

The default embedded target excludes SIMD. The host experiment changes this assumption.
LLBC sizes depend on paths and tool versions. The first mixed group contains
`PackedValue` and the closure in `PackedValue::unpack_iter`. Charon also reports
unsupported associated type lifting in the larger dependency graph.
Making the Builder opaque leaves the field and configuration traits reachable.
The two timed runs used the pinned Aeneas executable and the host LLBC on a separate
machine. Both returned 124 and wrote no Lean files. An earlier local Compose run was
stopped for memory pressure. The separate opaque Compose run was inconclusive.

With `--llbc-only` the driver passes `-help` to Aeneas to retain Charon output and
defer translation. From the printed output directory, run the following with the
pinned executable in `AENEAS`.

```sh
mkdir -p out
(
  ulimit -v 50331648
  ulimit -f 524288
  /usr/bin/time -v -o usage timeout -k 15s 420s "$AENEAS" \
    -backend lean -core-models-lib -split-files -specs hax \
    llbc/zkm_recursion_circuit.llbc -dest out -subdir ZkmRecursionCircuit/Extraction \
    > translation.log 2>&1
)
```

The experiment covers three function roots. The wrap core variants, zero-knowledge
wrapper and complete assembled programs were not tested as independent Hax roots.

## Migration criteria

An abstract Rust Builder would need contracts for register allocation and aliasing,
arithmetic, comparisons, bit hints, permutations, public-value layout, commits and
the shard verifier interface. Such contracts would support proofs about generation,
with a separate refinement obligation for the real builder. The current approach
observes actual instructions and proves their execution properties. It leaves the
Rust generator and the exporter in the trusted base.

Subsequent migrations follow the data dependencies. Each stage must preserve the
existing theorem statements, account for the supported instructions and include a
source mutation. The [module inventory](../Projects/Ziren/ZkmRecursionCircuit/modules.toml) records
the current source checks and the interpolation sites that still require a
reviewed translation.

| Stage | Target | Evidence required |
|---|---|---|
| 1 | Range checks and sponge | Relate hint constraints and ordered permutation inputs to their gate semantics. Keep the permutation contract explicit. |
| 2 | Duplex, key paths and dispatch | Replay observations and challenge reads in order for each supported mode. |
| 3 | Shard verification | Link sumcheck, LogUp, zerocheck and opening obligations to the same child, transcript and authorized key. |
| 4 | WHIR and program composition | Connect the [extracted event order](../Projects/Ziren/ZkmRecursionCircuit/Generated/Transcript.lean), [duplex replay](../Composition/Ziren/Transcript.lean) and [round layout](../Composition/Ziren/Caller.lean) to the host proof conversion and the witness stream. Discharge the remaining protocol premises. |
| 5 | Backend refinement | Relate the exported instructions to assembled execution and the recursion AIR. Discharge generation assumptions separately. |
