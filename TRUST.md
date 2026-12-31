# Scope and trust boundaries

## What Lean checks

[Arithmetic.lean](Claims/Arithmetic.lean) proves two computations successful in the Aeneas `RustM` model. The tape computes with checked u128 operations. The Plonky3 path constructs two Montgomery elements, dispatches to the extracted scalar operator and calls `from_monty`. For every u32 input pair below the KoalaBear modulus, `canonical_agreement` proves equality of the resulting natural numbers and the canonical output bound. The witness-based `arithmetic_agrees` also applies to existing canonical Montgomery words representing the same inputs.

[Encoding.lean](Claims/Encoding.lean) proves the success and exact byte lists for the extracted Ziren loop, the specialized key encoder and the projected range encoder. The specifications use the Aeneas big-endian byte primitives. The key specification quantifies over every eight-word array, including arbitrary u32 values. The range specification quantifies over every pair of projected records and makes no monotonicity assumption.

The [six audited claims](STATUS.md) depend only on `propext`, `Classical.choice` and `Quot.sound`. The audit checks dependencies of these six declarations. It says nothing about unrelated declarations in upstream libraries. The meaning of the models depends on the Lean kernel, pinned libraries and the trusted components described in [upstream TRUST.md](https://github.com/Plonky3/Plonky3-lean/blob/9ca9e91f2ec518fe9f6b02a6e829d028196a1065/TRUST.md).

## How the models relate to Rust

[The source builder](scripts/sources.py) checks SHA-256 digests, then selects pinned line ranges into four isolated `no_std` crate slices. Package names and Rust editions come from the checked Cargo manifests. The Metis aggregation slice depends on the DA slice. Ziren and Bitcoin retain their original `utils` and `binary_tape` module paths. It checks the three projects' `p3-field`, `p3-monty-31` and `p3-koala-bear` git sources and commits in their Cargo lockfiles. The [input manifest](sources.json) is the trust anchor. Changes to it require review of the new source, dependency revisions, line ranges and any adaptations.

|Boundary|Evidence|Remaining assumption|
|---|---|---|
|Project slices|The Ziren and Bitcoin slices retain the original functions. Native tests link both Metis crates in two versions, the unmodified function bodies with the full `sol!` declaration and Alloy `B256`, and the adapted pair used for extraction.|Moving the bodies into an isolated crate preserves their meaning under the relevant project features and imports.|
|DA and fixed bytes|The extraction retains the four u64 fields read by `range_word` and uses `[u8; 32]`. Rust tests check both forms against a shift-based oracle with the other fields defaulted in the full structure.|Projection and Alloy conversion preserve these values for all inputs. ABI serialization is outside the claim.|
|Key iteration|Aeneas build-41977a5 leaves the original mutable chunk iterator and `zip` as an external function. Only the extraction copy uses eight fixed slice writes. Rust tests compare both versions, the Ziren loop and an independent byte oracle.|Equivalence of the original iterator and the eight writes still needs a universal proof.|
|Scalar P3 arithmetic|For each hash-checked Plonky3 archive, the extractor compares 13 Montgomery and 5 KoalaBear declarations to the upstream Lean models. This includes the structures, constants, conversion and reduction functions, constructors and operators in [the list](scripts/extract.py). Rust tests independently call the public canonical decoder.|The pinned generator layout, surrounding namespaces, imported definitions, trait resolution and scalar compilation configuration give the matched declarations the same meaning. The comparison covers only the selected text.|
|Toolchain|The check enforces the Plonky3-lean revision, Hax commit and Charon and Aeneas versions. The project modules are regenerated and compared after relocating Lean imports, adding the DA import to the aggregation module and normalizing final newlines. The generated assumption modules contain no external function definitions.|Rust, Hax, Charon, Aeneas, CoreModels, the upstream stubs and the model of primitive operations faithfully represent the executed code. The extraction build can resolve additional Cargo dependencies. The native test graphs use the committed lockfiles.|

The [native tests](tests/native.rs) exercise the same 10,036 canonical pairs across three operations, 10,003 keys and 10,003 ranges on each Plonky3 revision. The byte oracles use shifts independent of the Rust big-endian conversion routines. These finite checks provide evidence for the adaptations. The Lean theorems quantify over the inputs of the extracted models.

The [negative controls](scripts/negative.py) shorten the Ziren loop, substitute the wrong Metis height field and replace Bitcoin multiplication with addition in temporary copies. Each mutation must produce a diagnostic inside the corresponding project theorem.

The scoped Plonky3 extraction starts from named functions and the parameter instance. The full trait graph includes recursive packed types beyond this check. The upstream extractor configuration leaves formatting opaque and excludes serde. The textual comparison skips source-location comments and reads the pinned generator's top-level declaration layout. It does not establish whole-crate equivalence.

Extraction targets `thumbv7em-none-eabi` to select portable scalar paths. On the reference run Charon used rustc's default sysroot after the optional Miri setup was unavailable. The native checks run on the host. Neither method proves equivalence to a specific compiled binary, optimized SIMD implementation or GPU kernel.

## What remains open

* **Ziren** — AIR constraints, the compression program, recursion and the verifier require further specifications and proofs.
* **Metis** — the original iterator, macro expansion, ABI, aggregation and settlement logic remain outside the Lean proof.
* **Bitcoin** — canonicality is a precondition. How the tape provides canonical operands, binary field operations, gate lowering and the complete verifier remain open.

The cross-project result supports reuse of the selected field lemmas and the Rust extraction workflow. It provides no end-to-end proof of any of the three systems.
