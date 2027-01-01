# Complete local checks for ShaCompress.top

The [Picus comparison](README.md) retains the projection to 217 variables,
445 constraints and three output selectors. A second Lean evaluator reads
the original 249 main columns and the [generated AIR](../Hash/Generated/ShaCompress.lean).
It checks all 445 constraints, every active Byte send against the
[receiver relation](../Lookup/Proofs.lean), and the four read limbs of the
Memory send after multiplication by its multiplicity in KoalaBear.

## Reproduction

With the VM prerequisites installed, run the following from the repository root.
An existing stage with the original tagged main columns and projected Lean
results needs only the first and last commands.

```sh
lake build +Projects.Ziren.ZkmCoreMachine.Hash.Generated.ShaCompress
lake env python3 Projects/Ziren/ZkmCoreMachine/Trace/native.py --stage .work/sha --chip ShaCompress
lake env python3 Projects/Ziren/ZkmCoreMachine/Trace/full.py --stage .work/sha
```

The last command recompiles the local Lean dependencies in a fresh temporary
directory, using Lake's external dependencies. The [Lean runner](FullRun.lean)
reads only `rows/ShaCompress.top.main`. The checker independently reconstructs
all expected words from Rust `eval` and the receiver table, and checks the
original witness, algebraic verdict, constraints and three selectors. It
publishes `rows/ShaCompress.top.full` by atomic rename after all checks and
axiom audits pass. The projected `.lean` file remains unchanged. A failed run
exits nonzero and leaves any prior result untouched.

Each output line preserves the input tag followed by ` | ` and 1,391
space-separated decimal words in this order.

| Zero-based words | Meaning |
| --- | --- |
| 0–444 | AIR constraints |
| 445–1273 | 119 sends then two receives, each multiplicity followed by the payload |
| 1274–1389 | 116 Byte membership bits in send order, including disabled sends as true |
| 1390 | Local verdict, including gated Memory bounds |

## Evidence and limits

The default check pins the main inputs, mutation tags and first failed send
indices. There are 96 accepted real rows, one rejected zero probe and 256
mutations. Of the mutations, 55 pass both checks, 166 fail both and 35 pass
only the algebraic projection. Their first failed lookups are 27 ANDs and
eight XORs. The checker deliberately corrupts a constraint, multiplicity,
Byte bit and verdict on one such row and requires rejection at the altered word.

[Full.lean](Full.lean) proves equivalence to the local validity predicate,
including membership in the extracted table, and that full acceptance implies
algebraic acceptance. For each of the 35 inputs the checker constructs a
separate theorem proving both algebraic acceptance and full rejection. Lean
kernel reduction recomputes the algebraic checks and the offending send from
the concrete input. The supplied send index only identifies the witness.
The checker audits all eight shared theorems and all concrete theorems against
the repository axiom allowlist. All other row comparisons are finite tests.

Use `--any-corpus` for a different seed or sample count. This skips only the
fixed corpus pins and counts, retaining per-row comparison and kernel proofs
for every projection discrepancy found. Local validity omits cross-row
message balance, memory history and the complete precompile specification.

When both audits are selected, `native.py` builds the six shared support
modules once in a fresh temporary directory. ShaCompress and the Jump and
MemoryBump checks still evaluate their own raw inputs, compare every output
and audit their own declarations. The directory is discarded on success or
failure. Standalone commands build the same dependency graph from scratch.

`native.py --proof-workers 2` splits each concrete audit into two disjoint
sets after row comparison. Each Lean process reads the same freshly built
support modules and writes only to its own temporary directory. Each audits
the shared declarations as well as its assigned concrete theorems. A failed
worker fails the check before publication of that chip's outputs. The default
is one process. Reserve memory for two Lean processes when opting in.
