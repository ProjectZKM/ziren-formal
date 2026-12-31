# Ziren Formal

Ziren Formal studies how proofs about Rust functions and algebraic constraints can be composed into a proof about program execution. The development uses Lean 4 and [Plonky3-lean](https://github.com/Plonky3/Plonky3-lean). Its three case studies are [Ziren](https://github.com/ProjectZKM/Ziren), [ziren-metis](https://github.com/ProjectZKM/ziren-metis) and [bitcoin-stark-verifier](https://github.com/GOATNetwork/bitcoin-stark-verifier).

**Under what assumptions does verifier acceptance imply that a given program has a valid execution with the claimed public values?**

The architecture separates the semantics of the implementation, the validity of an execution trace and the assumptions of the proof system. Each connection requires its own theorem or an explicit assumption.

Phase 1 establishes [six theorems](STATUS.md) about scalar KoalaBear arithmetic and byte encodings. The [trust analysis](TRUST.md) records the assumptions behind extraction and source correspondence. Verification of the virtual machine (VM), recursive compression and the complete verifiers remains open.

[Architecture](#target-architecture) · [Proof obligations](#proof-obligations) · [Case studies](#phase-1-results) · [Reproduction](#reproduction)

## Target architecture

The design follows [Plonky3-lean](https://github.com/Plonky3/Plonky3-lean/tree/9ca9e91f2ec518fe9f6b02a6e829d028196a1065) in separating extracted models, specifications, proofs and public claims. It distinguishes two roles for Rust code. Some functions compute a value directly. Others construct an algebraic intermediate representation (AIR) or a recursion program. In the latter case, a proof must account for both the behavior of the builder and the semantics of its output.

Solid arrows show dependencies exercised in Phase 1. Dashed arrows mark proposed extensions. Each translation step has a separate [trust boundary](TRUST.md).

```mermaid
flowchart TD
    S["Pinned Rust sources and build configuration"] --> H["Hax, Charon and Aeneas"]
    H --> R["Lean models of Rust functions"]
    S -.-> B["AIR and recursion program builders"]
    B -.-> E["Emitted constraints and instructions"]
    L["Plonky3-lean, CompPoly and mathlib"] --> D["Mathematical specifications"]
    R --> F["Function refinement proofs"]
    D --> F
    E -.-> T["Trace and program refinement proofs"]
    D -.-> T
    F -.-> T
    T -.-> V["Execution and recursive composition theorems"]
    A["Proof-system assumptions"] -.-> V
    F --> C["Audited claims and trust assumptions"]
    V -.-> C
```

### Module boundaries

The following names describe the target organization. The last column identifies the corresponding artifacts in the current tree.

| Module | Responsibility | Phase 1 implementation |
|---|---|---|
| `Extraction/<Project>/<Crate>` | Preserve source identity, model the selected Rust definitions and record any transformations applied before extraction. | [Source selection](scripts/sources.py), [extraction checks](scripts/extract.py) and [Kernels](Kernels) |
| `Spec` | Define the mathematical objects that give meaning to outputs, traces and public statements. Keep the specification independent of the algorithm used to compute them. | Upstream KoalaBear specification, `fieldOp`, `keyBytes` and `rangeBytes` in [Formal](Formal) |
| `Lib` | Share lemmas about machine integers, slices, field representations and iteration across projects. | Imported Plonky3-lean lemmas and local auxiliary results in [Encoding.lean](Formal/Encoding.lean) |
| `Proofs/<Project>` | Prove that a particular implementation satisfies a specification. Make the input domain and representation invariants explicit. | [Arithmetic.lean](Formal/Arithmetic.lean) and [Encoding.lean](Formal/Encoding.lean) |
| `Claims` | Identify the externally stated results, their hypotheses, source revisions and logical dependencies. | [Claim registry](claims.toml), [axiom audit](tests/Audit.lean), [status report](STATUS.md) and [trust analysis](TRUST.md) |

The current [Kernels/Extraction](Kernels/Extraction) directory takes its name from `kernels`, the temporary Rust crate in which the source builder assembles four functions. Hax derives the Lean module name from that crate. The Lean kernel checks proofs about the generated definitions. The target layout preserves each project's crate boundaries so that a theorem can be traced back to its source without relying on a shared temporary namespace.

### Source correspondence

The unit of reuse is a theorem with a specified domain and representation. Reusing a theorem across forks requires evidence that each implementation satisfies its hypotheses. For example, comparing a Montgomery word directly with a canonical integer would compare two different representations of a field element. The arithmetic proof first relates both values to the same field and then proves agreement after decoding.

The extraction workflow operates on pinned source copies. For an unsupported construct, the intended policy is to preserve the original source, document the adaptation and state a separate equivalence obligation. The Metis iterator below is an example where that obligation remains open. A change in a dependency revision also requires reviewing the selected declarations, the surrounding types and the assumptions used by the proof.

## Proof obligations

The formulas below are specification schemas. [STATUS.md](STATUS.md) enumerates the instances checked in Lean. The VM and recursion examples identify future proof obligations at a fixed Ziren revision.

### 1. Functional refinement

Let $M$ be an extracted function, $D$ its admissible input domain and $R$ the relation between an input and an acceptable result. For a function that must succeed on its domain, the obligation is

```math
\forall x,\quad D(x) \Longrightarrow
\exists y,\quad M(x)=\mathrm{ok}(y) \land R(x,y).
```

The success condition rules out failure in the modeled computation on admissible inputs. For a verifier that is expected to reject some inputs, the specification must also distinguish rejection from execution failure. An acceptance theorem alone gives no guarantee about termination or completeness on valid inputs.

In [`canonical_agreement`](Formal/Arithmetic.lean#L108-L121), the inputs are two unsigned 32-bit integers below the KoalaBear modulus. The tape widens them to 128 bits. The Plonky3 path constructs Montgomery elements, applies the corresponding operator and decodes the result. The theorem establishes success of both computations, equality of the returned integers and the canonical output bound.

### 2. VM constraints and execution semantics

An AIR describes valid traces by constraints over a finite field. Let $u$ denote the visible input and output of a machine step, $w$ the auxiliary trace data, $C(u,w)$ satisfaction of the constraints and $S(u)$ the intended step relation. Under explicit interface hypotheses $H(u)$, the two directions are

```math
\begin{aligned}
\text{Constraint soundness}\quad
  &\forall u,w,\quad H(u) \land C(u,w) \Longrightarrow S(u),\\
\text{Constraint completeness}\quad
  &\forall u,\quad H(u) \land S(u) \Longrightarrow \exists w,\ C(u,w).
\end{aligned}
```

For Ziren's [`AddSubChip::eval`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/core/machine/src/alu/add_sub/mod.rs#L196-L239), a first local theorem would relate the four byte equations to arithmetic modulo $2^{32}$ on rows with an active write gate. The statement must account for byte ranges, opcode selectors and writes to the zero register. A machine-level proof must then discharge the local hypotheses using the instruction frame, lookup relations and consistency of register and memory accesses across rows.

Constraint completeness establishes the existence of a witness. Correctness of the [trace generator](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/core/machine/src/alu/add_sub/mod.rs#L94-L133) requires the stronger result that the witness it actually produces satisfies the constraints.

### 3. Recursive compression

A VM proof concerns an execution segment. A compression proof concerns the relationship between the statements of its children and the statement it exports. Their common interface is a specification of public values, including program identity, boundary states and the data needed to compose adjacent segments.

Ziren's [`build_compose_program`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/machine/programs.rs#L110-L140) constructs operations and compiles them into a recursion program. The target proof separates three questions.

1. Which assertions and public outputs does the **builder** emit for a fixed configuration? The model must retain the selected verification-key checks and public-value digest mode.
2. Does **compilation** preserve the assertions and observable outputs of the builder operations? This requires a formal semantics for each representation and a correspondence theorem.
3. Does **composition** enforce compatible boundaries and the correct parent statement? A proof by induction over the composition tree would extend the result from individual segments to the root.

For the execution segments of a fixed program $P$, let $V_P(s)$ mean that some valid segment has public summary $s$. Let $J_P(\vec{s},t)$ express the checks and output relation of a composition node with ordered child summaries $\vec{s}$ and parent summary $t$. The inductive step for such a node has the form

```math
\left(\bigwedge_{i=1}^{n} V_P(s_i)\right) \land J_P(\vec{s},t)
\Longrightarrow V_P(t).
```

The base case requires the VM theorem and a proof that normalization preserves the segment summary. The composition proof must derive boundary compatibility from the checks in the program. Other kinds of recursive statements, such as deferred proofs, require their own invariants and composition rules.

For example, [`assert_complete`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/machine/complete.rs#L19-L60) constrains the completion flag to be Boolean. When the flag is one, it requires a zero next program counter and a starting shard index of one, among other conditions. A local proof of those implications must be complemented by a proof that the root requires completion and that the [committed public values](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/machine/compress_jagged.rs#L665-L695) are the values to which the assertions apply.

### 4. From acceptance to execution

The intended composition argument has two distinct parts. A protocol soundness statement relates verifier acceptance to the existence of a satisfying witness, with its own assumptions and error bound. A deterministic refinement theorem must show that every such witness describes a valid execution of the specified program with the claimed public values. The verifier configuration, program identity and encoding of public values must agree at the interface. Phase 1 proves selected arithmetic and encoding lemmas that can serve as premises of the second argument.

## Phase 1 results

| Pinned implementation | Checked statement in the Lean model | Remaining obligation |
|---|---|---|
| Ziren [`words_to_bytes_be`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/prover/src/utils.rs#L170-L177) | For every array of eight `u32` words, the loop terminates and writes the exact 32-byte big-endian concatenation. | Relate these bytes to the public statement consumed by the verifier. |
| Metis [`range_word` and `vkey_commitment`](https://github.com/ProjectZKM/ziren-metis/blob/c81d3a277b15b63262e8b3759a43791074123791/crates/aggregation/src/lib.rs#L300-L323) | The projected range encoder writes the first start height, last end height, first start time and last end time in order. The specialized key encoder agrees with Ziren on every input. | Prove that projecting the [DA record](https://github.com/ProjectZKM/ziren-metis/blob/c81d3a277b15b63262e8b3759a43791074123791/crates/da/src/lib.rs#L85-L119), replacing Alloy `B256` and expanding the mutable `zip` iterator into eight writes preserve the relevant behavior. |
| Bitcoin [`KbOp::apply`](https://github.com/GOATNetwork/bitcoin-stark-verifier/blob/82a7b505b668038704ef90ddca1bed2191863d14/whir-gc/src/binary_tape.rs#L84-L103) | On canonical inputs, addition, subtraction and multiplication modulo 2,130,706,433 agree with the decoded scalar Plonky3 results. | Establish canonicality of operands supplied by the tape and relate tape evaluation to the generated circuit. |

### Evidence for reuse

Ziren and Metis pin the same Plonky3 fork. The Bitcoin project and Plonky3-lean each pin a different upstream revision. [The extraction check](scripts/extract.py) found identical generated declarations for **13 Montgomery and 5 KoalaBear definitions** at all three revisions. This comparison covers the selected scalar declarations. Applying the upstream proofs also relies on their interpretation in the surrounding Lean environment.

[`monty_correct` and `tape_correct`](Formal/Arithmetic.lean#L28-L85) establish the two implementations' agreement with field arithmetic. [`arithmetic_agrees`](Formal/Arithmetic.lean#L88-L96) composes the results for related representations. [`range_correct`](Formal/Encoding.lean#L83-L99) and [`key_agrees`](Formal/Encoding.lean#L169-L197) reuse Plonky3-lean lemmas for iteration and array operations. The [axiom audit](STATUS.md#checked-theorems) reports only `propext`, `Classical.choice` and `Quot.sound` for the six claims. Assumptions about Rust translation and source adaptations are recorded separately in [TRUST.md](TRUST.md).

Each of the three revisions passed the same deterministic [native test corpus](tests/native.rs) of 10,036 canonical pairs across three operations, 10,003 key encodings and 10,003 range encodings. The byte oracles use shifts independent of the native `to_be_bytes` calls. These finite tests exercise the original Metis iterator and Alloy types alongside the extraction copy. Universal agreement of the original and adapted Rust implementations remains open.

## Reproduction

Use Git, Make, Python 3.12 or later and [elan](https://github.com/leanprover/elan). Run commands from the repository root. `lean-toolchain` selects Lean 4.35.0. `lake-manifest.json` locks the Lean dependency graph. The following checks the committed models and proofs.

```sh
lake exe cache get
make proof
```

For the full check on Linux, also install curl, rustup and the build dependencies for Cargo. The tool versions come from the pinned [extractor configuration](https://github.com/Plonky3/Plonky3-lean/blob/9ca9e91f2ec518fe9f6b02a6e829d028196a1065/toolchain.toml). Use a dedicated Cargo installation directory if you already have a different version of cargo-hax.

```sh
rustup toolchain install nightly-2026-09-17 --profile minimal \
  --component rustc-dev --component llvm-tools --component rust-src \
  --target thumbv7em-none-eabi
export RUSTUP_TOOLCHAIN=nightly-2026-09-17
export PATH="$PWD/.work/tools/bin:$PATH"
cargo install --locked --root "$PWD/.work/tools" --git https://github.com/cryspen/hax \
  --rev 721d1a2710b1d7020a0b32de7291fe791885d215 cargo-hax
python3 scripts/sources.py
(cd .work/kernels && cargo hax tools install)
make check
make negative
```

`make check` runs the following steps in sequence.

1. Build the Lean modules, check all six `#print axioms` results against [claims.toml](claims.toml) and reject a stale status report. Run `make status` to regenerate the report after reviewing a claim change.
2. Check the hashes of project sources and Cargo lockfiles against [sources.json](sources.json). Check the Plonky3 package revisions in each lockfile. Generate the original and projected Rust slices. Run [native tests](tests/native.rs) against each Plonky3 archive in a separate locked Cargo graph.
3. Re-extract the projected Rust with Hax, Charon and Aeneas. Compare all five compiled project modules under [Kernels](Kernels) after normalizing final newlines. Re-extract the selected Plonky3 definitions from each of the three archives and compare them to Plonky3-lean. See [extract.py](scripts/extract.py) for the exact declaration list.

`make negative` is an independent control. It first checks the original proofs, then changes multiplication to addition in a temporary copy of the extracted tape operation. It requires the build to fail inside `tape_correct`.

The initial run needs network access to GitHub and Cargo dependencies. Source archives, temporary Rust crates and Hax logs live in `.work/`. Lean packages and build products live in `.lake/`. Both directories are ignored. The scripts never write to any of the three project trees.
