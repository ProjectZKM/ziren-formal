# Recursion Builder IR

The experiment covers `assert_complete` and the ordered loop inside
`verify_compress_jagged` at Ziren revision `72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e`.
It separates three questions.

1. **Generation.** Which instructions does the Rust program emit for this builder configuration?
   The probes compile pinned Rust in a temporary workspace. Source correspondence is empirical.
2. **Translation.** Which registers and checks does the exported stream denote?
   [BuilderIR](../Lib/BuilderIR.lean) defines concrete and symbolic execution.
   `lower_correct` proves their agreement for every scalar instruction list, including
   the final store and the order of obligations.
3. **Execution.** When do the obligations hold, and what is the resulting public row?
   The [completion](../Proofs/Ziren/ZkmRecursionCircuit/AssertComplete.lean) and
   [composition](../Proofs/Ziren/ZkmRecursionCircuit/Compose.lean) proofs answer this
   for the extracted models over a field. Backend assembly and protocol security are separate obligations.

## Reproduction

Use the [repository toolchain](../README.md#reproduction). The independent experiment needs
the pinned Rust nightly and Lean dependencies. Run `make check-ir` to regenerate both
models and compare them byte for byte. The command writes the traces to
`.work/ir/complete.trace` and `.work/ir/compose.trace`. It also recompiles source
mutations in the disposable workspace. Run `make proof` for the public theorem audit
and `make negative` for independent changes to the Lean artifacts.

| Input | Builder instructions | Observations |
|---|---:|---|
| Completion | 122 | 79 assignments, 42 equalities and one inequality |
| First child | 4,056 | 1,205 scalar comparisons, three decompositions, one hash and 240 output words |
| Each subsequent child | 4,049 | Same interface, with access to the previous accumulator |

The [completion probe](../scripts/recursion/assert_complete.rs) calls the original function
on distinct registers for the 248 public words and the independent flag. The export preserves
register numbers and immediates. Lean reduces symbolic execution of the entire trace to the
extracted comparisons by definitional equality. `Formal.complete_replay` therefore relates
concrete execution to `Formal.assert_complete_iff` for every input. The public slot map and
the translation from the Rust enum to the register trace remain trusted.

The [syntax pass](../scripts/ir/src/main.rs) locates initialization, the enumerated loop
and the output assignments before the digest. It substitutes a sequence of symbolic rows for
the parallel shard verifier's output. It copies the output assignments onto a snapshot after
each iteration. The first-child test is the only supported explicit use of the loop index.
The pass operates on Rust syntax trees and passes the loop body to the original compiler.
The [probe](../scripts/recursion/fold.rs) runs the real builder on one, two, three and five
children. The initializer rejects an empty list. The three-child trace accounts for all 12,154 instructions.

The [decoder](../scripts/builder_ir.py) checks register definitions and instruction counts.
The [lane grouping pass](../scripts/fold.py) compares every operand and index in each
uniform vector or Cartesian product. The decoder checks that subsequent transitions
coincide after renaming. The [fold driver](../Lib/RecursionFold.lean) supplies the nonempty
list structure, the hash interface and the wiring between steps. `Formal.compose_iff`
holds by induction for arbitrary lists in that model. The finite probes test the Rust
correspondence. They do not prove the generalization from observed transitions to all Rust
executions. The syntactic cut, public layout, grouping and gadget recognition remain trusted.
There is no register-by-register Lean replay of the full Compose trace.

The hash recognizer checks zero initialization, permutation wiring and the exact 240 input
slots. The digest function remains a parameter. The bit recognizer rebuilds each gadget
and compares its operands and instructions before introducing a range predicate.
[Bounds](../Proofs/Ziren/ZkmRecursionCircuit/Bounds.lean) covers the range interpretation.
The proof assumes the shard interface, the selected field and configuration, and any
digest transport and binding premises of the downstream claims.

The [source controls](../scripts/check_ir.py) replace the accumulator addition with
subtraction and check that exactly the five global sum lanes change in each step.
Changing the first-child guard to index two fails the syntax pass. Reversing the
completion inequality fails the native valid witness. Separate Lean controls alter a
register comparison, a decoded comparison, a continuity check and two output equations.

## Direct Hax experiments

[Plonky3-lean](https://github.com/Plonky3/Plonky3-lean/blob/9ca9e91f2ec518fe9f6b02a6e829d028196a1065/toolchain.toml)
pins Hax `721d1a2710b1d7020a0b32de7291fe791885d215`, Charon `nightly-2026.10.17`,
Aeneas `build-41977a5` and Rust `nightly-2026-09-17`.
The [experiment driver](../scripts/direct.py) checks those tools and passes the upstream
Rust flags and Charon scope options to the unmodified circuit crate with default features
disabled. Each invocation prints the exact command and creates a fresh output directory.
These are diagnostic commands. Failures on the pinned revision are expected.

```sh
python3 scripts/direct.py complete
python3 scripts/direct.py compose
python3 scripts/direct.py complete --target host
python3 scripts/direct.py complete --target host --opaque-builder
python3 scripts/direct.py compose --target host --llbc-only
python3 scripts/direct.py shrink --target host --llbc-only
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

The next targets are caller and Shrink commits, followed by range and sponge traces.
Each migration should retain the existing theorem statement, compare the complete
supported instruction stream, and include a source mutation. Other recursion probes
still use source slices or checked templates. Full verification also requires the
shard interface, transcript, verifier arithmetic, program dispatch and backend refinement.
