# What is proved about the soundness of the WHIR opening: gap analysis against ArkLib

Status: analysis, 2026-12-31. ArkLib commit `eb55e25` (Lean v4.37.0, Apache-2.0).
This repository builds on Lean v4.35.0.

## Short answer

Not yet proved end to end. This repo proves that the recursive WHIR verifier inside Compress and Shrink checks a specified
set of equations (`Spec/WhirRounds.lean` `Batches`, `Composition/Ziren/Whir.lean`,
`Claims/Whir.lean` `whir_programs`). The statement "these equations accept only proofs of true
openings, except with small probability" is assumed. ArkLib proves that statement for an idealized
WHIR (`acfy24_rbrKnowledgeSoundness`, `acfy24_fiatShamir_knowledgeSoundness`,
`ArkLib/ProofSystem/Whir/Instances/ACFY24.lean:911,1012`). The two cannot be connected by a
single theorem today. The protocols differ in the items below, and the two projects cannot be
built together. The repository has a checked, field-free bridge for the parameters
(`Composition/Ziren/ACFY24.lean`). Everything else remains a gap.

Legend: **same** = identical up to encoding, **covered** = ArkLib's theorem applies after a
mechanical mapping, **gap** = ArkLib's theorem does not apply. The last column says what would
close the gap.

## 1. Protocol and event order

| | ArkLib | Ziren (this repo) | Verdict |
|---|---|---|---|
| Level order | Eager `levelStep`: fold rounds, commit, `s` OOD points drawn as a block (`oodMode := .block s`), `t` positions, read, then one batching seed (`ACFY24.lean:180-195`). The paper's order (positions and seed together) is related by `ACFY24Reschedule.lean` (`Plan`, lines 147-196) | Per message `a, b, c, work, challenge`; per layer `commitment, samples, queryWork, queries, rho` (`Generated/Transcript.lean:8-13`; events `Spec/Transcript.lean:55-61`) | **same order** apart from grinding. The positions come before `rho`, as in the eager script |
| Sum-check message | `(c0, c1+2c0)`, with `omitCoeff` codec relating it to `(c0,c2)` (`ACFY24.lean:70-77`) | Full `(a,b,c)`; the check `h(0)+h(1)=claim` is explicit (`Spec/WhirRounds.lean:37-55`, `RoundEquations`) | **same** decision. An encoding lemma would be needed |
| OOD sample | One field element `z`, weight `powMultilinear` (`(z, z², z⁴, …)`) on the next domain (`ACFY24.lean:187`, `OutOfDomainSample.lean:255`) | Each OOD sample draws `rem` **independent** field elements and absorbs one answer (`Spec/Transcript.lean:61`), and its claim has the Lagrange (equality) weight at that multilinear point (`Spec/WhirRounds.lean:54`) | **gap**. The weight is still linear, but the OOD code differs: the collision bound becomes Schwartz–Zippel `rem/|F|` per sample, not `(2^c-1)/|F|`. ArkLib's generic `OutOfDomainSample` (`OutOfDomainSample.lean:110-162`) accepts a new instance with a `CollisionBound`. That instance and its proof do not exist. This does not appear to be a soundness defect: the multilinear bound is smaller |
| Batching | `BatchSchedule.power (1+s+t)`: powers of one seed (`ACFY24.lean:195`) | `y + Σ rho^i` from exponent 1 over OOD answers, then query answers (`Spec/Mixing.lean:17-26`, `Claims/Whir.lean` `whir_mix`) | **covered** if exponent 0 carries the running claim, as in ArkLib. Not yet checked line by line |
| First round | One input oracle (an interleaved word with `k` row bits) and one `LinearClaim` (`whirInRel`, `ACFY24.lean:911-917`) | Several commitments (`Source.initial roots counts`, `Spec/Query.lean:41,55-66`). Stripes are combined by powers of `lambda` (`Spec/WhirRounds.lean:60-65`), and `batchWork` grinding comes before `lambda` (`Generated/Transcript.lean:9`) | **gap**. This is a batched, multi-commitment WHIR. ArkLib has no batching front end for the ACFY24 instance. Closing it needs a proximity-gap (correlated-agreement) step for the `lambda` combination of several committed words, then reduction to a single `whirInRel` |
| Start OOD | ArkLib's input claim is given | `startOod = 0` (`Spec/Layout.lean:90`) | **same** |

## 2. Weights

ArkLib covers claims `⟨Ŵ, m⟩ = σ` for an arbitrary evaluable multilinear weight `Ŵ`
(`Claim.lean:50`, `Weight.lean`). It excludes weights of higher degree in `Z`
(`ACFY24.lean:36-44`). Ziren's terms (`Spec/Whir.lean:27-37`) are:

* Lagrange: `coeff · eq(head, challenges) · multilinear(poly, tail)`. This is the equality
  weight at a point, so it is linear in the claimed value. It is **covered** as a weight. For the
  initial evaluation claim, it is the standard WHIR weight.
* Monomial: `coeff · Π(1 + y(x-1)) · expansion(poly, tail)`. This is the power weight of a
  query point. It is linear and **covered**. The bit order must be mapped: ArkLib reads bit `i` with
  weight `2^i`, lowest first (`Weight.lean:10-13`), and Ziren's `monomial` reverses the point
  (`Spec/Whir.lean:21`).

So the weights are an instance of ArkLib's linear weights. Neither side has an equality proof,
because the two projects cannot be compiled together (§8). Only the OOD *sampling* (§1) is a
real difference.

## 3. Code, domains, field

* ArkLib: `SmoothCosetFftDomain m F` is an injective homomorphism `Multiplicative (Fin 2^m) →* Fˣ`
  with a coset shift (`Data/Domain/CosetFftDomain/Defs.lean:57-61,335`). `F` is any finite field
  with decidable equality. `ACFY24Params` (`ACFY24.lean:229-241`) gives one domain per word, and
  the next domain `D'` is a free parameter.
* Ziren: the domain is a power-of-two subgroup of KoalaBear, `gen (rem + rate)`
  (`Spec/WhirRounds.lean:50`). Challenges lie in the quintic extension `E`.
  The fold factor and rate per round come from `Config` (`Spec/Layout.lean:10-25`).
* Field: `|E^×| = p^5 - 1` has 2-adic valuation 24. This is proved here:
  `Composition.Ziren.ACFY24.quintic_two_adicity`. Every domain therefore needs at most 24 bits,
  which is `Shape.Smooth 24`. A base-field subgroup is a subgroup of `E^×`, so ArkLib's domain
  requirement is met whenever the domain fits. **Covered** up to building the concrete
  `CosetFftDomain`.
* Shape: **bridged**, see §9.

## 4. Sponge and transcript

* ArkLib: `acfy24_fiatShamir_knowledgeSoundness` compiles with a **random oracle**
  (`world.prod (.cached _)`, `ACFY24.lean:1035`). A duplex-sponge compiler with soundness theorems
  exists separately (`Interactive/FiatShamir/DuplexSponge/Soundness.lean:160,206`). It is generic
  and not instantiated for WHIR. It models the permutation as ideal.
* Ziren: a Poseidon2 duplex (`Spec/Duplex.lean:16-45`). Its agreement with the host model is
  `Formal.duplex_agrees`.
* **Gap**: instantiate `duplexSpongeFiatShamir_soundness_of_rbrSoundness` for `acfy24Whir`,
  with a codec matching Ziren's absorb and squeeze layout. The idealization of Poseidon2 stays an
  assumption under any approach. The paper states it as such (`065_security.tex:34,197`).

## 5. Merkle commitments

ArkLib's WHIR theorems are about the **oracle** verifier (`oracleVerifier (acfy24Whir P)`), with
ideal oracles. Merkle binding is proved separately: `Commitments/FunctionalCommitment/MerkleBinding.lean:128,276`
(collision on win; birthday bound). Nothing composes it with WHIR in the BCS sense.
Ziren authenticates leaves against roots (`Formal.whir_leaf`). **Gap**: a BCS compiler theorem
that composes the two, which is not in ArkLib's tree.

## 6. Grinding

ArkLib has Fiat–Shamir with grinding (`Interactive/FiatShamir/Grind.lean:108-210`,
`withGrinding`). It is generic and not applied to WHIR. Ziren grinds per fold message, per query
phase, at the batch and at the end (`Spec/Transcript.lean:29-43`, `Generated/Layout.lean:34-37`).
**Gap**: inserting grinding nodes into `acfy24WhirSpec`. The paper's bounds credit grinding bits
(`jagged.rs`: `query_grinding_bits` 22, `whir_batch_grinding_bits` 14), and ArkLib's
ACFY24 bound does not.

## 7. Jagged and stacked layers

ArkLib's tree has no jagged PCS and no stacked PCS. A search for `jagged|stacked` finds nothing
relevant. The stacked layer is `Stacked` (`Projects/Ziren/ZkmRecursionCircuit/Spec/Stack.lean:22-30`).
Its checker proof is `Projects/Ziren/ZkmRecursionCircuit/Proofs/Stack.lean`. The jagged
reduction is specified in `Projects/Ziren/ZkmRecursionCircuit/Spec/Reduction.lean` and composed
over the recursion tree in `Composition/Ziren/Jagged.lean` (`jagged_tree`). These files prove
that the circuit checks the specified equations. ArkLib has no soundness proof for either layer.
This repository has a counting bound for the jagged reduction (section 12) and for the
randomized step of the stacked layer (section 10). **Gap.** `Stacked` reads the batch openings at the first `height` coordinates and combines
the stripe values multilinearly at the remaining coordinates. It also multiplies the claim by
`Π (1 - e)` over the extra sampled coordinates `e`. The jagged reduction is a sum-check against a
branching-program evaluation. ArkLib's `ProofSystem/Sumcheck` could serve as a base, but only
under ArkLib's toolchain. Section 12 proves the reduction natively instead.

## 8. Toolchain

| | this repo | ArkLib |
|---|---|---|
| Lean | v4.35.0 | v4.37.0 |
| Mathlib | `56a00585` | `b19a33db` |
| CompPoly | `06686e4c` | `565d0759` |
| VCVio | not used | `f245a817` |

A combined build is **not possible** without moving this repo to v4.37.0 and ArkLib's pins. That
change is not made here. ArkLib was also **not built**.
As a result, `#print axioms` for ArkLib theorems was **not run**.

Bridge design: two projects with a checked interface.
1. `Composition/Ziren/ACFY24.lean` states the field-free mirror `Shape` of `ACFY24Params` and
   of the bit conditions of `ACFY24Cert.Secure`, and proves Ziren's schedule satisfies them.
2. `tools/arklib_bridge.py` pins the SHA-256 of the source text of `ACFY24Params`,
   `ACFY24Cert`, `ACFY24Cert.Secure` and the statements of the two soundness theorems in the
   ArkLib checkout, and fails when the text changes. It also scans the import closure for
   `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `extern` and `implemented_by`.
3. Still missing: an ArkLib-side file, built under v4.37.0, that constructs
   `ACFY24Params` from a `Shape` plus domains, and a CI job that builds it.

Text scan result (no build): 703 modules in the import closure of `ACFY24.lean` (ArkLib 367,
VCVio 112, PolyFun 98, CompPoly 51, ToMathlib 42, ToCslib 18, Cslib 15) contain **no**
occurrence of those keywords outside comments. Mathlib, Batteries and Lean core were not scanned.
A text scan is weaker than `#print axioms`: it cannot see axioms introduced by macros.

## 9. What is proved here

See `Composition/Ziren/ACFY24.lean` and claim `Formal.whir_acfy24_shape`. The schedule that
Compress and Shrink load from the configuration (`Loaded`) has exactly the shape computed from the
configuration. That shape satisfies the index equations of `ACFY24Params.level` and the
conditions `c ≤ n` of `ACFY24Cert.Secure`. The first word has `n` variables on a domain of
`n + startRate` bits, and its folded domain is the extracted `firstDomain`. Every sampled index has
the bit length of its folded domain. The KoalaBear quintic field has 2-adicity 24.

Still not proved: list-size certificates (`ListBoundCert`, unique-decoding or Johnson), a
numeric error bound for the core, compress and shrink schedules, and anything in §1, §4–§7 marked
as a gap. Ziren's concrete schedules come from floating-point code with environment overrides
(`crates/pcs/src/whir/jagged.rs:135-330`). They are not extracted into Lean, so no error bound
was computed. The paper's regime assumptions (`065_security.tex:52`: unique decoding for the
first oracle, Johnson with `m = 3` with an untraced list-size formula) are exactly the inputs a
`ListBoundCert` would have to supply.

## 10. Bounds proved natively (Lean v4.35.0, Mathlib only)

These bounds are for the **interactive, idealized** protocol. Challenges are uniform over the
whole field, and every prover strategy is covered by quantifying over arbitrary message
functions. They say nothing about Fiat–Shamir with Poseidon2, Merkle binding, or grinding.

| Gap | Status | Theorem | Bound |
|---|---|---|---|
| Sum-check rounds (`RoundEquations`) | **proved** for any honest decomposition of degree `d`. `Formal.sumcheck_function_sound` (`Soundness/Cube.lean`) derives the decomposition from any function of degree at most `d` in each coordinate | `Formal.sumcheck_sound`, `Formal.sumcheck_quintic_sound` (`Composition/Ziren/Soundness/Sumcheck.lean`) | `#accepting ≤ (n+1)·d·|F|^n`. Over `|F| = p^5` with ≤ 32 rounds of degree 2: `< 2^-148` |
| Stacked layer (`Stacked`, `Spec/Stack.lean:22-30`) | **partly proved**. The randomized step is proved. The identity `multilinear padded batch = V·Π(1-e)` for a correct batch opening and a zero-padded stack is the hypothesis `truth` and is not derived. The batch opening is the WHIR opening | `Formal.stacked_sound`, `Formal.stacked_deterministic` (`Composition/Ziren/Soundness/Stack.lean`) | `#accepting extra vectors ≤ k·|F|^(k-1)` for `k` extra coordinates. With `k = 0` the check is deterministic |
| Multilinear OOD sampling (section 1) | **proved**: the collision bound ArkLib's `OutOfDomainSample.CollisionBound` would need for Ziren's sampling. The list size `L` is an input, and building the ArkLib instance needs the ArkLib build | `Formal.multilinear_agree`, `Formal.ood_collision`, `Formal.ood_collision_quintic_sound` (`Composition/Ziren/Soundness/Ood.lean`) | `≤ m·|F|^(m-1)` per pair, `≤ C(L,2)·(m·|F|^(m-1))^s` over `s` samples. Over `p^5` with `m ≤ 32`: `C(L,2)·2^(-149 s)` |
| Lambda batching of stripes (section 1, first round) | **partly proved**: the algebraic step. The proximity-gap (correlated-agreement) step for committed words is **open** | `Formal.lambda_batching` (`Composition/Ziren/Soundness/Lambda.lean`) | `≤ #stripes - 1` values of `lambda` |
| Jagged reduction (section 12) | **proved** above the stacked opening: indicator, batching, both sum-checks and their composition. The stacked opening, the column layout and Fiat–Shamir are premises | `Formal.jagged_indicator`, `Formal.jagged_batching`, `Formal.jagged_reduction_sound`, `Formal.jagged_verifier_sound` (`Composition/Ziren/Soundness/{Branching,Cube,Jagged,Reduction}.lean`) | `#accepting·|F| ≤ (κ + 2m + 4n)·|F|^(κ+m+2n)` for `κ` column variables, `m` stacked variables and `n`-bit prefix sums |
| Event order, weights, domains | **no new proof**. Sections 1-3 and 9 are unchanged | | |
| Sponge, Merkle, grinding | **open**. See section 11 | | |

## 11. Comparison with leanPCS's formal proof

leanEthereum/leanPCS at `1028715` (Lean v4.36.0, MIT/Apache-2.0) proves a WHIR-based PCS end to
end in `formal/`. Nothing was copied from it. It is used here as the model for the open items:
sponge, Merkle and grinding.

| | leanPCS | this repo |
|---|---|---|
| Model | Keccak-f[1600] as a random permutation `π`, `π⁻¹` (`formal/Security/Rpm.lean`). Every bound is at an adversary of `Q` calls | Interactive protocol with uniform challenges. No hash model |
| Statement | `Extraction extractor` (`formal/Security/LeanPcs.lean:118`): an accepted opening whose claim fails on the words a straight-line extractor reads from the call log has probability ≤ `extractionBound Q = (Q+2^15)/2^160 + (Q+2^15)^2/2^319` (line 111) | Separate counting bounds per layer (section 10). No composed statement |
| Fiat–Shamir | Over the sponge, as a chain of transcript states (`formal/Proofs/pcs/PcsUse/Chain.lean`) | Open. Duplex agreement with the host only (`Formal.duplex_agrees`) |
| Merkle | Collisions and root hits charged inside the same game (`formal/Proofs/leanpcs/LeanPcs/Sound/RootHit.lean`) | Open. Leaf authentication only (`Formal.whir_leaf`) |
| Grinding | Fold grinding charged in the bound (`Sound/FoldGrind.lean`) | Open |
| Stacking | Stack claim (`Sound/StackClaim.lean`) | Randomized step proved (`Formal.stacked_sound`) |
| Field | Binary field | KoalaBear quintic extension |

What closing items 4–6 would take, after leanPCS: fix one idealized permutation model for
Poseidon2. Restate the round-by-round bounds of section 10 as errors of challenge nodes. Then
prove a chain lemma: each squeezed challenge is uniform given the transcript unless a capacity
collision occurs. Merkle root hits and collisions are charged in the same game, and each grinding
node takes `2^-bits` per call. This is several thousand lines in leanPCS. It is not attempted here.

## 12. The jagged reduction

### What the verifier does

Sources at the pin: `crates/recursion/circuit/src/recursive_jagged_pcs.rs`
(`reduce_evaluations`, lines 200-375), `jagged_eval.rs` (lines 146-210),
`jagged_eval_primitives.rs` (branching program and prefix-sum weight), `sumcheck.rs`, and the
host side in `crates/pcs/src/jagged*.rs`. The paper describes the same protocol in
`docs/paper/sections/05_pcs.tex`.

* **Layout.** There are `K` columns. Column `k` has height `h_k`, at most the row cube
  `2^(4 + ℓ)` where the row point has one skip coordinate (16 values) and `ℓ` ordinary
  coordinates. The prefix sums are `t_0 = 0`, `t_(k+1) = t_k + h_k`. The stacked table `Q` is
  the concatenation of the columns, so column `k` occupies the indices `t_k ≤ B < t_(k+1)`. `Q`
  has `2^m` entries. Rounds are committed separately in stripes of `2^21` entries, and each
  round is filled with zero padding columns. The verifier receives the prefix sums as bit
  lists of one length `n`.
* **Incoming claims.** One value `y_k` per column, with zero for a padding column:
  `y_k = Σ_(r < h_k) ψ(r) · Q[t_k + r]`. Here `ψ(r) = L_(r mod 16)(z_0) · eq(z_hi, r / 16)` is
  the row weight after the univariate skip (`rowWeight`).
* **Batching.** The verifier samples a column point `z_col` of `κ = ⌈log2 K⌉` coordinates and
  forms `T = Σ_k eq(k, z_col) · y_k`.
* **First sum-check.** `m` rounds of degree 2 for `T = Σ_B Q[B] · W[B]`, where
  `W[B] = Σ_k eq(k, z_col) · [t_k ≤ B < t_(k+1)] · ψ(B - t_k)`. It ends at a point `z` with
  the check `value = v_Q · v_W`. The prover supplies `v_W`. The stacked opening supplies `v_Q`.
* **Second sum-check.** `2n` rounds of degree 2 for
  `v_W = Σ_(c,d ∈ {0,1}^n) (Σ_k eq(k, z_col) · eq((d,c), (t_(k+1), t_k))) · BP(z_row, z, c, d)`.
  It ends at `ρ` with the product of the prefix-sum weight at `ρ` and the branching-program
  evaluation at `ρ`. The branching program has width 4. It reads one bit of the row index `a`,
  of the stacked index `b`, of the start `c` and of the end `d` per layer, and accepts when
  `a + c = b` and `b < d`.
* **Outgoing claim.** `Q̃(z) = v_Q`, passed to the stacked layer and from there to WHIR.

### What is proved

All statements are in `Composition/Ziren/Soundness/` and count challenge vectors for an
arbitrary field. They use Mathlib only.

1. **Indicator** (`Branching.lean`, `Formal.jagged_indicator_pairs`, `Formal.jagged_indicator`).
   For Boolean `c`, `d` the evaluation `Spec.Ziren.Jagged.evaluation` at `(z_row, z, c, d)`
   equals `Σ_(A,B) ψ(A) · eq(z, B) · [A + c = B ∧ B < d]`. For a column with `c ≤ d`,
   `d - c ≤ 2^|z_row|` and `d ≤ 2^|z|` this is the multilinear extension at `z` of the table
   that holds `ψ(B - c)` on `c ≤ B < d` and zero elsewhere. The evaluation is also affine in
   each coordinate of `c` and `d` (`evaluation_set_cur`, `evaluation_set_next`).
2. **Batching** (`Jagged.lean`, `Formal.jagged_batching`). If one claim differs from the true
   column evaluation, the batched values agree for at most `κ·|F|^(κ-1)` column points.
3. **Sum-check with derived messages** (`Cube.lean`, `Formal.coordinate_degree_zeros`,
   `Formal.sumcheck_function_sound`). For a function of degree at most `d` in each of `N`
   coordinates, a wrong claimed sum passes on at most `N·d·|F|^(N-1)` challenge vectors. A
   prover message may depend on every challenge except the one of its own round.
4. **Composition** (`Jagged.lean`, `Formal.jagged_reduction_sound`). Fix `Q`, the layout and
   claims of which one is wrong. For every prover, the challenges `(z_col, z, ρ)` on which
   both sum-checks pass with `v_Q = Q̃(z)` number at most
   `(κ + 2m + 4n)·|F|^(κ+m+2n-1)`. The proof splits acceptance into three events: the batched
   claim is accidentally true, the first sum-check ends in a true product although its claim is
   false, and the second sum-check passes with a false `v_W`.
5. **The extracted equations** (`Reduction.lean`, `Formal.jagged_verifier_sound`). The same
   bound for `Spec.Ziren.Jagged.Inner`, the equations that `Formal.jagged_inner` shows the
   recursive verifier model to check. The proof identifies `Logup.multilinear` with the
   extension by index, the prefix polynomial with the prefix-sum weight, and the two point
   orders.

### Premises of item 5

* `opened`: the predicate `stacked point value` implies `value = Q̃(point)` for one fixed table
  `Q`. This stands for the soundness of the stacked layer and the WHIR opening and for the
  binding of the commitment. None of these is proved (sections 1-6, 10).
* `geo` (`Geometry`): the prefix sums are Boolean lists of length `n ≤ max(|z_row|, m) + 1`,
  increasing, with heights at most the row cube and the last prefix sum at most `2^m`. The
  theorem takes the bits as Boolean lists. `Inner` states that they are Boolean only for the
  chip path. The recursive verifier checks field-level facts about heights and areas
  (`Spec/Opening.lean` `ChecksOpening`, `Proofs/Heights.lean`, `Proofs/Area.lean`). The
  passage from those checks to `geo`, which needs no-overflow arguments in KoalaBear, is not
  proved. That the heights are the ones fixed by the statement being verified is also a
  premise.
* `Transcript` and `Prover.Fair`: the proof is a function of uniform challenges, each
  sum-check message has at most three coefficients and does not depend on the challenge of its
  own round. This is the interactive protocol. Fiat–Shamir is not covered. The coefficient
  count is not part of `RoundEquations`. In the circuit it is fixed by the shape of the proof.
* `wrong`: some claim differs from the evaluation of its column of `Q`. Claims of padding
  columns are zero in `entries`, so the statement covers a `Q` that is not zero on a padding
  column.

### Not covered

The masked (zero-knowledge) variant with the extra challenge `rho`, the row-count and padding
checks themselves, and the number of rounds as a function of the configuration. The bound is
stated for `m` and `n` as they occur in the transcript.

