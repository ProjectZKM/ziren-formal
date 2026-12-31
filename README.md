# Ziren Formal

Ziren Formal uses Lean 4 and [Plonky3-lean](https://github.com/Plonky3/Plonky3-lean) to verify Rust implementations against mathematical specifications. The long-term goal is to relate verifier acceptance to a valid execution of the specified program with the claimed public values.

[Roadmap](#module-boundaries-and-roadmap) · [Verified claims](STATUS.md) · [Trust assumptions](TRUST.md) · [Reproduction](#reproduction)

## Verification architecture

Hax translates Rust functions into Lean through Charon and Aeneas. For recursion programs, a separate extractor runs the Ziren builder and records its field operations and assertions. Lean checks both kinds of models against explicit specifications.

Solid arrows show current dependencies. Dashed arrows show planned extensions.

```mermaid
flowchart TD
    R["Pinned Rust crates"] --> E["Extraction by project and crate"]
    E --> P["Implementation proofs"]
    S["Specifications"] --> P
    L["Shared lemmas"] --> P
    P --> C["Audited claims"]
    R --> B["Recursion builder"]
    B --> D["Field assertions"]
    D --> P
    B -.-> T["Trace and program semantics"]
    R -.-> T
    S -.-> T
    P -.-> T
    T -.-> V["Execution and composition theorems"]
    A["Proof-system assumptions"] -.-> V
    V -.-> C
```

### Module boundaries and roadmap

| Module | Current implementation | Next milestone |
|---|---|---|
| [Extraction](Extraction) | Translate Rust functions, the [Compose fold](Extraction/Ziren/ZkmRecursionCircuit/Compose.lean) and [Shrink checks](Extraction/Ziren/ZkmRecursionCircuit/Shrink.lean). | Extract child proof verification and transcript inputs. |
| [Spec](Spec) | Specify [field operations](Spec/Arithmetic.lean), [encodings](Spec/Encoding.lean) and [segment composition](Spec/Ziren/Compose.lean). | Specify VM transitions and shard verification. |
| [Lib](Lib) | Provide [byte lemmas](Lib/ByteWrites.lean) and [field assertion semantics](Lib/FeltAssertion.lean). | Prove that the original Metis iterator and its eight fixed writes are equivalent. |
| [Proofs](Proofs) | Prove each implementation correct against its specification. | Verify Ziren shard checks, add/subtract constraints and Bitcoin tape operand bounds. |
| [Claims](Claims.lean) | Audit [arithmetic](Claims/Arithmetic.lean), [encoding](Claims/Encoding.lean) and [recursion](Claims/Recursion.lean) results. | Compose segment proofs into an execution theorem under explicit protocol assumptions. |

### Projects and crates

| Pinned source | Lean model | Verification scope |
|---|---|---|
| Ziren [`zkm-prover`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/prover/src/utils.rs#L170-L177) | [Ziren.ZkmProver](Extraction/Ziren/ZkmProver.lean) | [`words_to_bytes_be`](Proofs/Ziren/ZkmProver.lean) writes eight 32-bit words in big-endian order. |
| Ziren [`zkm-recursion-circuit`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/machine/complete.rs#L19-L73) | [Ziren.ZkmRecursionCircuit](Extraction/Ziren/ZkmRecursionCircuit/AssertComplete.lean) | [`assert_complete`](Proofs/Ziren/ZkmRecursionCircuit/AssertComplete.lean) enforces the specified boundary conditions when the completion flag is set. |
| Metis [`metis-da`](https://github.com/ProjectZKM/ziren-metis/blob/c81d3a277b15b63262e8b3759a43791074123791/crates/da/src/lib.rs#L85-L119) | [ZirenMetis.MetisDa](Extraction/ZirenMetis/MetisDa.lean) | The projected `DaPublicValues` supplies the four 64-bit fields read by the range encoder. |
| Metis [`metis-aggregation`](https://github.com/ProjectZKM/ziren-metis/blob/c81d3a277b15b63262e8b3759a43791074123791/crates/aggregation/src/lib.rs#L300-L323) | [ZirenMetis.MetisAggregation](Extraction/ZirenMetis/MetisAggregation.lean) | [`range_word` and `vkey_commitment`](Proofs/ZirenMetis/MetisAggregation.lean) implement the specified field order and key encoding in the adapted model. |
| Bitcoin STARK verifier [`whir-gc`](https://github.com/GOATNetwork/bitcoin-stark-verifier/blob/82a7b505b668038704ef90ddca1bed2191863d14/whir-gc/src/binary_tape.rs#L84-L103) | [BitcoinStarkVerifier.WhirGc](Extraction/BitcoinStarkVerifier/WhirGc.lean) | [`KbOp::apply`](Proofs/BitcoinStarkVerifier/WhirGc.lean) agrees with [Plonky3 Montgomery arithmetic](Proofs/Plonky3/P3Monty31.lean) on canonical KoalaBear inputs. |

Import `Claims` for the audited `Formal.*` theorems. Individual proofs can be built separately, for example with `lake build +Proofs.Ziren.ZkmProver`.

## Proof obligations

### Functional refinement

For an extracted function $M$, input condition $D$ and specification $R$, successful execution requires

```math
\forall x,\quad D(x) \Longrightarrow
\exists y,\quad M(x)=\mathrm{ok}(y) \land R(x,y).
```

[`canonical_agreement`](Claims/Arithmetic.lean#L39-L52) compares the Bitcoin tape result with the decoded Montgomery result. [`key_agrees`](Claims/Encoding.lean#L16-L21) derives equality of the Ziren and Metis outputs from two independent proofs of the same byte specification.

### VM constraints

An algebraic intermediate representation (AIR) defines constraints $C(u,w)$ over visible state transitions $u$ and auxiliary data $w$. Let $S(u)$ denote the intended transition and $H(u)$ its interface assumptions. The target obligations are

```math
\begin{aligned}
\text{Soundness}\quad
  &\forall u,w,\quad H(u) \land C(u,w) \Longrightarrow S(u),\\
\text{Completeness}\quad
  &\forall u,\quad H(u) \land S(u) \Longrightarrow \exists w,\ C(u,w).
\end{aligned}
```

For [`AddSubChip::eval`](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/core/machine/src/alu/add_sub/mod.rs#L196-L239), the local proof must relate byte constraints to arithmetic modulo $2^{32}$ under the appropriate range and selector assumptions. The machine proof must discharge those assumptions. A separate proof must show that the [trace generator](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/core/machine/src/alu/add_sub/mod.rs#L94-L133) produces a satisfying witness.

### Recursive compression

[`assert_complete_iff`](Claims/Recursion.lean) characterizes the 43 assertions emitted by Ziren's compression builder. Let $c$ be the completion flag and $p$ the public values read by the function.

```math
\mathrm{AllHold}(\mathrm{assert\_complete}(p,c))
\iff c = 0 \lor (c = 1 \land \mathrm{Complete}(p)).
```

[`Complete`](Spec/Ziren/Complete.lean) specifies the terminal program counter, shard boundaries, deferred digests, global chain and zero global sum. A nonzero proof-of-work witness also requires the chain digest to equal the global challenge digest.

[`caller_commit`](Claims/Recursion.lean) proves that Normalize and Compose commit the checked row. The `ReduceToRootStatement` variant retains 59 of the 248 slots and zeros the rest. Every mode preserves the completion flag.

[`root_complete_iff`](Claims/Recursion.lean) combines the assertions with the [Shrink guard](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/machine/wrap.rs#L521-L524) or a host verifier's completion test. If the consumer reads the committed flag, the combined checks hold exactly when the flag is one and the checked row satisfies [`Complete`](Spec/Ziren/Complete.lean). Intermediate nodes may use zero.

[Shrink](Spec/Ziren/Shrink.lean) checks completion, the optional key root and the child digest. [`shrink_iff` and `shrink_valid`](Proofs/Ziren/ZkmRecursionCircuit/Shrink.lean) specify the output in all four modes and prove that it preserves the root statement inputs and carries the correct digest.

[Key paths](Proofs/Ziren/ZkmRecursionCircuit/KeyPaths.lean) link the [verification key checks](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/machine/vkey_proof.rs#L73-L90) to Merkle openings. With key comparisons enabled, Boolean directions and aligned inputs, every expected digest opens to the supplied root.

[`compose_iff`](Proofs/Ziren/ZkmRecursionCircuit/Compose.lean) proves that the [Compose loop](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/machine/compress_jagged.rs#L394-L672) implements ordered segment composition for every list of child rows. The specification covers continuity, execution shard selection, digest updates and global accumulation.

[`compress_shrink`](Claims/Recursion.lean) links the finalized Compose row to the [Shrink input](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/machine/wrap.rs#L521-L576). Given transport of the reduce digest and binding for the two encodings, the theorem derives equality of the rows and completion of the checked segment. A root digest covers only 49 statement fields.

For a fixed program $P$, let $V_P(s)$ mean that a valid execution segment has public summary $s$. Let $J_P(\vec{s},t)$ describe the checks relating ordered child summaries to a parent summary. The target composition theorem is

```math
\left(\bigwedge_{i=1}^{n} V_P(s_i)\right) \land J_P(\vec{s},t)
\Longrightarrow V_P(t).
```

The base case requires VM and normalization proofs. The inductive step requires child verification under authorized keys, a semantic interpretation of segment summaries and preservation of the [builder constraints](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/machine/programs.rs#L110-L140) through compilation.

Relating acceptance to a satisfying witness additionally requires a protocol soundness argument with explicit assumptions and an error bound.

## Reproduction

### Lean proofs

Install Git, Make, Python 3.12 or later and [elan](https://github.com/leanprover/elan). Run from the repository root. The [toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json) pin Lean and its dependencies.

```sh
lake exe cache get
make proof
```

### Source and model checks

On Linux, install curl, rustup and the native build prerequisites for Ziren, including a C++20 compiler. The tool versions follow the pinned [Plonky3-lean configuration](https://github.com/Plonky3/Plonky3-lean/blob/9ca9e91f2ec518fe9f6b02a6e829d028196a1065/toolchain.toml).

```sh
rustup toolchain install nightly-2026-09-17 --profile minimal \
  --component rustc-dev --component llvm-tools --component rust-src \
  --target thumbv7em-none-eabi
export RUSTUP_TOOLCHAIN=nightly-2026-09-17
export PATH="$PWD/.work/tools/bin:$PATH"
cargo install --locked --root "$PWD/.work/tools" --git https://github.com/cryspen/hax \
  --rev 721d1a2710b1d7020a0b32de7291fe791885d215 cargo-hax
python3 scripts/sources.py
(cd .work/projects/Ziren/zkm-prover && cargo hax tools install)
make check
make negative
```

- `make proof` builds the Lean libraries and checks the [claim registry](claims.toml), [axioms](tests/Audit.lean) and [status report](STATUS.md).
- `make check-complete` builds the recursion claims, runs the [native assertion tests](tests/assert_complete.rs) and reproduces the recursion models from the pinned Ziren source. It requires the pinned Rust toolchain and no Hax installation.
- `make check` also verifies [source pins](sources.json), runs [native tests](tests/native.rs), reproduces all 21 generated Lean modules and compares 18 scalar declarations across three Plonky3 revisions.
- `make negative` checks that each project's proof rejects a deliberate change in its extracted model.

After a reviewed source update, run `python3 scripts/extract.py --write-projects` to regenerate project modules. Inspect the diff and rerun `make check negative`. Run `make status` when the claim registry or source revisions change.
