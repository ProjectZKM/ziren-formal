# What is proved about the soundness of the WHIR opening: gap analysis against ArkLib

Status: analysis, 2027-01-02. ArkLib commit `eb55e25` (Lean v4.37.0, Apache-2.0).
Sections 1 to 12 were written on Lean v4.35.0 without ArkLib as a dependency and describe the
gaps at that point. Sections 13 and 14 were written after ArkLib became a dependency; where they
close an item of sections 1 to 12, they say so. Section 13.12 lists the evaluated figures.
Section 15 is the native bound for the jagged reduction.
Section 16 relates the transcript to ArkLib's spec and states the sponge premise.
`docs/pcs-link.md` connects the opening to the jagged and stacked layers and to the shard verifier.

## Short answer

Proved in ArkLib's model, not for Ziren's own sponge. The repository builds with ArkLib `eb55e25`
as a Lake dependency (section 8) and instantiates ArkLib's WHIR with Ziren's parameters, domains,
multilinear out-of-domain samples, monomial encoding and grinding bits (section 13). Three kinds
of result hold:

* **Refinement** (14.8, 14.13). For one or several roots, Ziren's opening equations `Batch`
  accept exactly when its sum checks and Merkle authentications hold and ArkLib's verifier
  accepts the encoded transcript (`Formal.whir_single_refinement`,
  `Formal.whir_multi_refinement`). Merkle binding is the premise `Single.Binding` of these
  theorems.
* **Batch openings** (14.17, 14.18). `Formal.core_batch_sound`, `Formal.shrink_batch_sound` and
  `Formal.compress_batch_sound`: if the batch relation of the committed stripes fails, then with
  `λ` uniform, ArkLib's Fiat–Shamir verifier with Ziren's grinding bits accepts the
  `λ`-combined statement from a prover with `Q` queries with probability at most
  `N/|F| + (Q + 37)·2^-128` for core and shrink and `N/|F| + (Q + 38)·2^-128` for compress,
  where `N` counts the exceptional `λ`. For an opening that passes the layout checks at the
  stacking height 21, with a committed area below `p`, the number of stripes is below 768 and
  the `λ` node meets `2^-128` with each schedule's `batchPow` (`Formal.checked_batch_nodes`).
* **A verifier whose decision is Ziren's** (14.19). `Formal.ziren_verifier_sound`: in the same
  experiment, a statement without witness and a proof accepted by Ziren's `Batch` equations,
  with Merkle binding part of the event, occur with probability at most `(Q + 37)·2^-128` for
  core and shrink and `(Q + 38)·2^-128` for compress. Merkle binding, which 14.11
  reduces to "binding or a collision", rests on the collision resistance of Poseidon2 over
  KoalaBear with digests of 8 elements, `8 · log2(2^31 − 2^24 + 1) ≈ 247.9` bits. A generic
  collision costs about `2^124` evaluations (the birthday bound), so the commitment gives about
  124 bits against collisions, below the `2^-128` per-node figures of the model, and the opening
  as a whole rests on the smaller of the two. This is a property of the digest size, not of the
  code.

The model is ArkLib's cached random oracle, with the out-of-domain points of a level drawn as one
block. That is the order of the pinned Ziren `bf38a7e`, since Ziren PR #670 (16.1). What remains
is named: that the duplex sponge acts as that oracle (`SpecTranscript.SpongeAsOracle`, 16.3, with
no value of the loss proved); Merkle binding against an adaptive prover (14.11: binding or a
collision, with no probability bound); `λ` drawn uniformly after the commitments, where Ziren
derives it from the sponge after a proof-of-work check (14.17, item 3); and a proof that carries
the committed words, where Ziren's carries roots and openings (14.19). The wrap settings and the
zero-knowledge variant have no WHIR bound; the wrap proof is outside the claim of this
repository, which ends at the compress and shrink proofs. `docs/pcs-link.md` composes the opening
with the shard verifier. Sections 1 to 12 keep the comparison as it was made before ArkLib was a
dependency.

Legend: **same** = identical up to encoding, **covered** = ArkLib's theorem applies after a
mechanical mapping, **gap** = ArkLib's theorem does not apply. The last column says what would
close the gap.

## 1. Protocol and event order

| | ArkLib | Ziren (this repo) | Verdict |
|---|---|---|---|
| Level order | Eager `levelStep`: fold rounds, commit, `s` OOD points drawn as a block (`oodMode := .block s`), `t` positions, read, then one batching seed (`ACFY24.lean:180-195`). The paper's order (positions and seed together) is related by `ACFY24Reschedule.lean` (`Plan`, lines 147-196) | Per message `a, b, c, work, challenge`; per layer `commitment, points, answers, queryWork, queries, rho` (`Generated/Transcript.lean:9-13`; events `Spec/Transcript.lean`, `layerEvents`). All OOD points of a round are drawn before its first answer is absorbed | **same order** apart from grinding. The OOD points form one block, as in `.block s`, and the positions come before `rho`, as in the eager script |
| Sum-check message | `(c0, c1+2c0)`, with `omitCoeff` codec relating it to `(c0,c2)` (`ACFY24.lean:70-77`) | Full `(a,b,c)`; the check `h(0)+h(1)=claim` is explicit (`Spec/WhirRounds.lean:37-55`, `RoundEquations`) | **same** decision. An encoding lemma would be needed |
| OOD sample | One field element `z`, weight `powMultilinear` (`(z, z², z⁴, …)`) on the next domain (`ACFY24.lean:187`, `OutOfDomainSample.lean:255`) | Each OOD point is `rem` **independent** field elements with one answer, and its claim has the Lagrange (equality) weight at that multilinear point (`Spec/WhirRounds.lean:54`) | **gap**. The weight is still linear, but the OOD code differs: the collision bound becomes Schwartz–Zippel `rem/|F|` per sample, not `(2^c-1)/|F|`. ArkLib's generic `OutOfDomainSample` (`OutOfDomainSample.lean:110-162`) accepts a new instance with a `CollisionBound`. That instance and its proof do not exist. This does not appear to be a soundness defect: the multilinear bound is smaller |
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
* Section 16 states the map from Ziren's absorb and squeeze calls to the messages and
  challenges of ArkLib's spec, and the premise that replaces this instantiation.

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
This repository has a counting bound for the jagged reduction (section 15) and for the
randomized step of the stacked layer (section 10). **Gap.** `Stacked` reads the batch openings at the first `height` coordinates and combines
the stripe values multilinearly at the remaining coordinates. It also multiplies the claim by
`Π (1 - e)` over the extra sampled coordinates `e`. The jagged reduction is a sum-check against a
branching-program evaluation. ArkLib's `ProofSystem/Sumcheck` could serve as a base, but only
under ArkLib's toolchain. Section 15 proves the reduction natively instead.

## 8. Toolchain

The repository and ArkLib build together, on one toolchain:

| | this repo and ArkLib |
|---|---|
| Lean | v4.37.0 |
| Mathlib | `b19a33db` |
| CompPoly | `565d0759` |
| VCVio | `f245a817` |
| ArkLib | `eb55e25` |

`Composition/Ziren/Ark/Interface.lean` restates the constructors of `ACFY24Params` and
`ACFY24Cert`, the clauses of `ACFY24Cert.Secure` (by `Iff.rfl`), and the statements of
`acfy24_rbrKnowledgeSoundness` and `acfy24ErrorSum_le`, and fails to compile if any of them
changes. ArkLib's axioms are checked by `#print axioms` on the claims that use it
(`tests/AuditArk.lean`). Before ArkLib became a dependency, a text pin
(`tools/arklib_bridge.py`) followed these definitions; it is removed.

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

## 10. Bounds proved natively (Mathlib only, without ArkLib)

These bounds are for the **interactive, idealized** protocol. Challenges are uniform over the
whole field, and every prover strategy is covered by quantifying over arbitrary message
functions. They say nothing about Fiat–Shamir with Poseidon2, Merkle binding, or grinding.

| Gap | Status | Theorem | Bound |
|---|---|---|---|
| Sum-check rounds (`RoundEquations`) | **proved** for a polynomial: for `p` of individual degree `d`, the honest messages are built and checked (`honest`, `honest_passes`). Also proved for the folding product `f·w` (degree 2) and the zerocheck rounds `eq·c` (degree 4, five coefficients). `Formal.sumcheck_function_sound` (`Soundness/Cube.lean`) derives the decomposition from any function of degree at most `d` in each coordinate. The univariate skip round of `SkipSumcheck` is not covered | `Formal.sumcheck_sound`, `Formal.sumcheck_quintic_sound`, `Formal.sumcheck_poly_sound`, `Formal.sumcheck_product_sound`, `Formal.sumcheck_zerocheck_sound` (`Composition/Ziren/Soundness/{Sumcheck,Poly}.lean`) | `#accepting ≤ (n+1)·d·|F|^n`. Over `|F| = p^5` with ≤ 32 rounds of degree 2: `< 2^-148` |
| Stacked layer (`Stacked`, `Spec/Stack.lean:22-30`) | **partly proved**. The randomized step is proved. The identity `multilinear padded batch = V·Π(1-e)` for a correct batch opening and a zero-padded stack is the hypothesis `truth` and is not derived. The batch opening is the WHIR opening | `Formal.stacked_sound`, `Formal.stacked_deterministic` (`Composition/Ziren/Soundness/Stack.lean`) | `#accepting extra vectors ≤ k·|F|^(k-1)` for `k` extra coordinates. With `k = 0` the check is deterministic |
| Multilinear OOD sampling (section 1) | **proved**: the collision bound ArkLib's `OutOfDomainSample.CollisionBound` would need for Ziren's sampling. The list size `L` is an input, and building the ArkLib instance needs the ArkLib build | `Formal.multilinear_agree`, `Formal.ood_collision`, `Formal.ood_collision_quintic_sound` (`Composition/Ziren/Soundness/Ood.lean`) | `≤ m·|F|^(m-1)` per pair, `≤ C(L,2)·(m·|F|^(m-1))^s` over `s` samples. Over `p^5` with `m ≤ 32`: `C(L,2)·2^(-149 s)` |
| Lambda batching of stripes (section 1, first round) | **partly proved**: the algebraic step. The proximity-gap (correlated-agreement) step for committed words is **open** | `Formal.lambda_batching` (`Composition/Ziren/Soundness/Lambda.lean`) | `≤ #stripes - 1` values of `lambda` |
| Jagged reduction (section 15) | **proved** above the stacked opening: indicator, batching, both sum-checks and their composition, and the column layout from the height and area checks. The stacked opening, the shape of the proof and Fiat–Shamir are premises | `Formal.jagged_indicator`, `Formal.jagged_batching`, `Formal.jagged_reduction_sound`, `Formal.jagged_verifier_sound`, `Formal.jagged_layout`, `Formal.jagged_verifier_checked` (`Composition/Ziren/Soundness/{Branching,Cube,Jagged,Reduction,Layout}.lean`) | `#accepting·|F| ≤ (κ + 2m + 4n)·|F|^(κ+m+2n)` for `κ` column variables, `m` stacked variables and `n`-bit prefix sums |
| Stacked opening identity | **proved** in `docs/pcs-link.md` for the dense table of the committed stripes (`Formal.stacked_identity`, `Formal.stacked_extra_sound`). It was the hypothesis `truth` of `Formal.stacked_sound` | | |
| Event order, weights, domains | **no new proof**. Sections 1-3 and 9 are unchanged | | |
| Duplex transcript (`Spec/Duplex.lean`) | **partly proved** in a simplified game: a random function instead of the permutation, a fixed query set and per-query statements. Still open: the permutation switching term, adaptivity, and conditional uniformity given the transcript | `Formal.model_squeeze_uniform`, `Formal.model_capacity_collision`, `Formal.model_capacity_koalabear` (`Composition/Ziren/Soundness/Model.lean`) | squeeze exactly uniform; capacity collision `≤ C(Q,2)/p^8 < C(Q,2)·2^-247` |
| Merkle binding (`Authenticated`, `Spec/Query.lean`) | **proved** deterministically: two leaves at one index and root give an `H` or `C` collision. The collision probability for a fixed query set is `model_capacity_collision` applied to `C`. An adaptive bound is open | `Formal.model_merkle_extract` | `C(Q,2)/|Digest|`, `|Digest| = p^8` |
| Grinding | **partly proved**: one grind node with a fixed nonce set. Composing a grind with the error of the following challenge node is open | `Formal.model_grind` | `#nonces / 2^bits` |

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

## 12. One WHIR opening in the interactive model: what is proved and what is assumed

This is a union bound written out here. It is **not** a single Lean theorem: the folding and
query terms have no proof in this repo, so a Lean statement would only add up hypotheses. The
error of one opening is at most the sum of the following terms.

| Term | Status | Bound used | Paper, Table `tab:components` (Ziren `72bd054`, `065_security.tex`), core |
|---|---|---|---|
| Sum-check rounds of the opening and zerocheck | proved (`sumcheck_poly_sound`, `sumcheck_zerocheck_sound`) | `(n+1)·d/p^5`. With about 22 rounds of degree 4 that is about `2^-148` | zerocheck 140.00 bits |
| Jagged reduction | proved above the stacked opening (`jagged_verifier_sound`, `jagged_verifier_checked`, section 15) | `(κ + 2m + 4n)/p^5` | 147.00 bits |
| OOD samples | proved for multilinear samples (`ood_collision`). Needs a list size `L` | `C(L,2)·(m/p^5)^s`. With `m ≤ 32` and `s = 2` that is `C(L,2)·2^-298` | 268.00 bits |
| Stripe batching, algebraic step | proved (`lambda_batching`) | `(#stripes-1)/p^5` | 139.00 bits (includes the proximity gap) |
| Stripe batching, proximity gap | **hypothesis**: correlated agreement for committed words | none | (in the above) |
| Folding rounds | **hypothesis**: ArkLib `acfy24FoldErr_le_unique` / `_le_johnson`, which needs the ArkLib build and an instance for multilinear OOD | none | 124.41 bits |
| Query phases | **hypothesis**: ArkLib's miss error `(A/2^n)^t` with a list-size certificate (`ListBoundCert`) | none | 126.83 bits |
| List-size certificate for Johnson-counted oracles | **hypothesis**. The paper uses `(m+1/2)/√ρ` and says it has not traced this to a numbered statement (`065_security.tex:52`) | none | none |
| Fiat–Shamir, Merkle, grinding | simplified random-function game only (`Soundness/Model.lean`) | `C(Q,2)·2^-247` per capacity or Merkle collision; `Q/2^bits` per grind node | not in the table; the BCS bound of section `iopp-layers` |

Comparison: every term proved here is at least as strong as the paper's figure for the same
group. Sum-check about 148 bits against 140. OOD about 298 bits minus `log C(L,2)` against 268.
The terms that set the paper's level of 124.17 bits are the folding and query terms. Here they
are assumptions, and this repo neither confirms nor refutes them. The numeric parameters of the
core schedule come from floating-point Rust with environment overrides
(`crates/pcs/src/whir/jagged.rs`). They are not extracted, so the round counts above are
estimates from the paper, not computed from an extracted configuration.

## 13. ArkLib instantiated with Ziren's parameters (Lean v4.37.0)

`Composition/Ziren/Ark/Params.lean` turns a `Shape` into real ArkLib `ACFY24Params` over
CompPoly's `KoalaBear.Ext5` (`KoalaBear[X]/(X^5+X^2-1)`). The domains are the powers of a unit of
order `2^j` (`ext5Domain`, coset shift 1). They exist for every `j ≤ 24` because
`|Ext5| - 1 = 2^24 · m` with `m` odd (`ext5_unit_order`). Plonky3's base-field domain lemma
(`Lib.Pcs.KoalaBearDomain`) cannot be imported next to `KoalaBear.Ext5`, because Plonky3-lean
and CompPoly both declare `KoalaBear.quinticPoly`. The two general lemmas are restated instead.

A certificate takes one threshold `A` and one list bound `L` per word (`toCert`).
`toCert_secure` proves that `ACFY24Cert.Secure` holds when four conditions are met:

- the shape is `Chained`;
- it `Fits`;
- it is `Sampled`, meaning every level has at least one OOD sample;
- every word `(k, c, n)` has a `ListBoundCert (2^n) (2^c - 1) A L`.

The two regimes of the paper are the two constructors. `unique_cert` gives unique decoding, which
needs `2^n + 2^c - 1 < 2A` and `L = 1`. `johnson_cert` gives the Johnson regime, which needs
`A ≥ (√ρ₋ + η) 2^n` and `L ≥ 1/(2η√ρ₋)`.

`Formal.whir_arklib_rbr` composes this with `whir_acfy24_shape`. It covers any schedule that
Compress or Shrink loads, provided three conditions hold:

- its domains have at most `2^24` points;
- it samples out of domain at every level;
- its words are certified.

For such a schedule, `acfy24_rbrKnowledgeSoundness` holds for the ArkLib protocol with that
schedule's parameters, with ArkLib's error `whirRbrError`. The axioms are the three standard ones.

What this does **not** say:

- It is about ArkLib's ACFY24 protocol, not Ziren's. That protocol draws univariate OOD points (section 13.1 removes this difference)
  (`powMultilinear`), uses a single committed word and has no stacking, jagged layer or lambda
  batching. Section 14 covers the refinement to Ziren's equations.
- The three conditions above are hypotheses. Whether the pinned core, compress and shrink
  schedules meet them is shown in 13.2, 13.6 and 13.10, and what the error evaluates to in
  13.12.
- The sampler of `KoalaBear.Ext5` is `SampleableType.ofFintype`, which is uniform. The
  interactive model is the one ArkLib proves. The Fiat–Shamir step is a separate ArkLib theorem;
  13.7 and 13.10 instantiate its version with grinding.

### 13.1 Multilinear out-of-domain samples

ArkLib's `LevelSpec` takes any `OutOfDomainSample`. Its `LevelSecurity` asks only for the sample's
`CollisionBound`, together with the answer-index cover. ArkLib also ships the multilinear sample
Ziren uses, `OutOfDomainSample.eq F κ`. Its challenge is a point of `F^κ` and its weight is the
equality polynomial. It comes with `eq_collisionBound`, at most `κ |F|^(κ-1)` collisions per
pair, which is the bound of `Formal.ood_collision`.

`Composition/Ziren/Ark/Multilinear.lean` makes four changes to ArkLib's ACFY24 levels, all
confined to the OOD fields (challenge type, sample, answer indices, mode). It also re-proves
`LevelSecurity` with the multilinear bound. The proof is ArkLib's own, with one field changed.
ArkLib's generic `whir_rbrKnowledgeSoundness` then applies without further hypotheses
(the former `mle_rbrKnowledgeSoundness`, replaced in 13.8). For loaded Ziren schedules see `Formal.whir_arklib_mle_rbr`,
under the same three hypotheses as `whir_arklib_rbr`.

The collision term of each level becomes `C(L', 2) (κ/|F|)^s`. ArkLib's univariate term is
`C(L', 2) ((2^κ - 1)/|F|)^s`, so the multilinear term is smaller.

### 13.2 The pinned schedules

`tools/ark_schedules.py --write` unpacks the pinned Ziren source archive, whose digest it
checks, adds the example `tools/ark/dump_schedules.rs` to `zkm-pcs`, and runs it with every
`ZIREN_*` variable removed. It records the core, compress and shrink schedules at log
stacking height 21 in `Composition/Ziren/Ark/Generated/Schedules.lean`. The check, which
runs in `make check-composition`, re-renders the file from the JSON it records and compares
the digest of the schedule sources in the archive. The values recorded for the pin `bf38a7e`
are those printed at `72bd054` and `0d7c47d`: the schedule sources are the same at the three
commits.

| schedule | start rate | folds | queries | final queries | OOD per level |
|---|---|---|---|---|---|
| core | 2^-1 | 3, 6, 6 | 256, 60 | 33 | 2 |
| compress | 2^-5 | 2, 4, 4, 4 | 45, 28, 20 | 16 | 2 |
| shrink | 2^-2 | 3, 6, 6 | 157, 47 | 29 | 2 |

`Composition/Ziren/Ark/Schedules.lean` computes the ArkLib shapes by evaluation:

- core: `(3,18,19) → (6,12,16) → (6,6,13)`;
- shrink: `(3,18,20) → (6,12,17) → (6,6,14)`.

It proves that both are admissible. `Formal.whir_pinned_admissible` states this for any loaded
schedule with either configuration. For those two schedules, `whir_arklib_rbr` and
`whir_arklib_mle_rbr` therefore need only the list-size certificates of the three words. The
certificates are unique decoding for the first word and Johnson for the others.

### 13.3 Evaluating ArkLib's error bound

`Composition/Ziren/Ark/Bound.lean` reduces ArkLib's closed form `acfy24ErrorBound` for a shape
to a real expression `boundR`, which `norm_num` can evaluate (`errorBound_le`). For each word
the fold term is bounded in one of two ways.

- **Unique decoding** (`foldBound_unique`): the term is `2^n/|F|`.
- **Johnson** (`foldBound_johnson_le`): the threshold must be at least `(7/6)·hi·2^n` for a
  rational `hi ≥ √ρ₋`. Then ArkLib's multiplicity is exactly 3, and the term is at most the
  exception count with `μ = ⌈(7/2)/lo⌉ − 1` for a rational `lo ≤ √ρ₋`, divided by `|F|`.

Both proofs are kernel-checked over rationals; neither uses `native_decide`. Section 13.12 gives the
value of `boundR` for the three pinned schedules.

### 13.4 Grinding against a query-bounded prover

`Composition/Ziren/Soundness/Grind.lean` proves the counting core of the grinding argument in a
lazy-sampling model, in which the prover's `Q` fresh oracle queries receive independent uniform
answers.

- `Formal.grind_adaptive_union`: suppose the prover, before each query, picks a winning set of
  at most `m` answers. The set may depend on every other answer but not on that query's own.
  Then the prover wins at some query with probability at most `Q·m/|answers|`.
- `Formal.grind_rounds`: suppose an answer is a challenge plus `w` work bits, and a query aimed
  at round `r` wins only when its challenge is bad (at most `ε_r|C|` bad challenges) and its
  top `b_r` work bits are zero. Then the prover wins with probability at most
  `Q · max_r ε_r 2^(−b_r)`. The bound takes the maximum over rounds, not the sum, because each
  query is aimed at one round.

Two steps are **not** proved: that lazy sampling equals a random oracle on fresh queries, and
the reduction from a Fiat–Shamir prover to this event, the round-by-round-to-state-restoration
step. ArkLib's `acfy24_fiatShamir_knowledgeSoundness` covers the Fiat–Shamir step without
grinding. Its error is `whirSRError Q = Q · sup_node ε + sup_path Σ ε`.

### 13.5 List sizes and fold terms

ArkLib's `ListBoundCert.johnson` takes a list bound `L ≥ 1/(2η√ρ₋)`. This is the combinatorial
Johnson bound for interleaved codes, from `card_candidates_le_johnson` via
`Code.card_interleavedAgreementList_le_johnson`. Ziren's accounting instead uses
`(m+½)/√ρ`, which it takes from SWIRL; the paper notes it has not traced that bound to a
numbered statement. ArkLib `eb55e25` does not contain the Guruswami–Sudan-type count behind
`(m+½)/√ρ`, so no tighter certificate can be built here without new list-decoding work.

In ArkLib's error, `L` appears only in three places: the claim term `2L/|F|` of each fold, the OOD
collision term and the batching term. The Johnson fold term itself is ArkLib's proved scalar
correlated-agreement bound (`johnsonExceptionCount/|F|`), which does not depend on `L`. Ziren
bounds the same step with BCHKS25 Theorem 4.2.

### 13.6 Interleaved domains (compress)

Ziren's interleaved commitment (`crates/pcs/src/whir/interleaved.rs`) reshapes a polynomial of
`v` variables into `2^ff` columns and encodes each column on a two-adic subgroup of
`2^(v−ff+rate)` points. The Rust asserts `lsh + rate ≤ ff + 24`. No domain of `2^(v+rate)`
points is ever formed.

ArkLib's parameters ask for exactly that larger domain: a `SmoothCosetFftDomain (k+n)`. They use
it only through `foldedDomain`, though. `Composition/Ziren/Ark/Interleaved.lean` restates the
levels with an arbitrary embedding `Fin (2^n) ↪ F`, and `foldedCode_eq` shows that ArkLib's
code is the special case `foldedDomain D`. Security is re-proved with ArkLib's lemmas, and
ArkLib's generic theorem gives `interleaved_rbrKnowledgeSoundness`.

`Formal.whir_interleaved_rbr` applies this to loaded schedules whose folded domains have at
most `2^24` points. `Formal.whir_compress_admissible` shows that the compress schedule meets that
hypothesis and fails `Smooth 24`.

### 13.7 Fiat–Shamir with grinding (ArkLib)

ArkLib `eb55e25` already contains the grinding reduction:

- `ArkLib/Interactive/ProtocolSpec/Grind.lean` defines `withGrinding`, which inserts a nonce
  before each challenge; the oracle answers with a proof-of-work word and the challenge.
- `ArkLib/Interactive/FiatShamir/Grind.lean` proves knowledge soundness of its Fiat–Shamir
  transform from round-by-round knowledge soundness, in the cached random-oracle model. The
  error is `(Q + k) · e` with `ε_c · Pr[pass_c] ≤ e`.

`Formal.whir_fiatShamir_grinding` composes this with ArkLib's generic WHIR theorem and its
plain-verifier transfer (`toPlain_rbrKnowledgeSoundness`), so the reduction from a Fiat–Shamir
prover with query budget `Q` to node errors scaled by `2^-b` is proved. Lazy sampling is internal
to ArkLib's cached oracle. The counting lemmas of 13.4 are an elementary version of the same
step.

The following remain hypotheses:

1. Ziren's challenges come from a duplex sponge over a permutation, not from a random oracle
   keyed by statement and prover messages.
2. ArkLib inserts a nonce at every challenge node. Ziren grinds only some phases, which
   corresponds to `GrindingCheck.powWord 0` at the others, but the transcript layout differs.
3. The query budget counts every keyed query (`hcounts`).

### 13.8 Encoding replaced

The earlier models used ACFY24's multilinear-table encoding `ProductEncoding.powMultilinear`. Ziren,
like Plonky3, commits in the coefficient basis, which is ArkLib's `ProductEncoding.monomial`: see
`Formal.refine_final_expansion`. Both encodings have the same Reed–Solomon code as range
(`ProductEncoding.range_enc`), but they read a message differently, so the final check of the old
model did not match Ziren's.

`Composition/Ziren/Ark/Interleaved.lean` now takes the encoding as a parameter (`Encoder`) and
proves the security hypotheses for every product encoding. Ziren's claims use
`monomialEncoder`:

- `Formal.whir_arklib_rbr` is the generic statement over any encoder.
- `Formal.whir_interleaved_rbr` and `Formal.whir_arklib_mle_rbr` are the monomial instances, the
  second for smooth schedules.

The per-stage errors (`whirErrors`) take no encoding argument, so every evaluated bound is
unchanged. The ACFY24 multilinear-OOD file (`Multilinear.lean`) was removed.
`Params.lean` keeps ArkLib's own ACFY24 instance only as the source of the parameter mapping and
the error bound of `Bound.lean`.

### 13.9 The evaluated bound applies to the claimed model

`Composition/Ziren/Ark/IBound.lean` defines `iErrorBound`, which is ArkLib's `acfy24ErrorBound`
formula read off the interleaved parameters. It proves two bounds:

- `Formal.whir_interleaved_error_sum`: the round-by-round errors of the interleaved model sum to
  at most `iErrorBound` along every path, for any encoder.
- `Formal.whir_interleaved_bound_real`: `iErrorBound` is at most `Bound.boundR`.

Ziren's multilinear OOD sample has the collision term `C(L,2)·κ^s/q^s`. That is at most the
univariate `C(L,2)·(2^κ−1)^s/q^s` used in the formula (`ood_le`). The scalar fold errors on any
interleaved domain are at most ArkLib's `acfy24FoldBound` (`scalarMcaError_le_foldBound`). The
proof uses only ArkLib's public unique-decoding and Johnson theorems.

### 13.10 Grinding per challenge node

`NodeBound.whirBits` gives each challenge node of ArkLib's WHIR protocol a number of proof-of-work
bits. It follows the protocol's structure:

- per level: the fold pre-challenges get 0 bits, the fold challenges get `fb j`, the OOD sample 0,
  the positions `qb`, and the batching seed 0;
- the closing stage has the same layout, without OOD or seed.

`whir_node_good` (claim `Formal.whir_node_bound`) proves
`whirRbrError c · 2^-(whirBits c) ≤ 2^-128` at every node, given per-stage conditions
(`WhirGood`). `IGood.holds_of_shapeGood` reduces these conditions, on the interleaved model, to
real inequalities on a shape (`ShapeGood`).

`ScheduleBits.schedBits` reads the bits from the generated schedule:

- level `i` gets Ziren's round `i`. ArkLib's loop counts down, so its round `j` of a `k`-round
  level gets `foldPow[k - 1 - j]`;
- the queries get `queryPow`;
- the closing stage gets the last round's `foldPow`, and `finalPow` at the final queries.

`Grind/Core.lean`, `Grind/Shrink.lean` and `Grind/Compress.lean` hold the list-size certificates
and prove `ShapeGood` for each schedule. The claims `Formal.core_fiatShamir_grinding`,
`Formal.shrink_fiatShamir_grinding` and `Formal.compress_fiatShamir_grinding` state the
Fiat–Shamir theorem with these bits on Ziren's domains:

| schedule | challenges per path `k` | error at query budget `Q` |
|---|---|---|
| core | 37 | `(Q + 37) · 2^-128` |
| shrink | 37 | `(Q + 37) · 2^-128` |
| compress | 38 | `(Q + 38) · 2^-128` |

The initial batching grinding (`batchPow`) comes before the WHIR rounds and is not part of these
claims; section 13.11 models it.

### 13.11 `batchPow` and the transcript layout

`Composition/Ziren/Ark/Layout.lean` completes the grinding layout and compares the two
transcript orders.

**Ziren's order** is the extracted event list `Spec.Ziren.Whir.events`
(`Formal.whir_event_order`, verified against the circuit on the base of this branch):
the claims, a `batchPow` check, `λ`, a discarded squeeze; per layer the round messages
`(a, b, c)` each followed by a check and a challenge, the next root, the out-of-domain samples
(point, then answer, one sample at a time), a check, the query indices, `ρ`; then the final
rounds, the final polynomial, a check and the final indices.

**ArkLib's order** per level is the folding rounds (pre-challenge, message, challenge), the
commitment, the out-of-domain stage, the positions and the batching seed, and in the closing
stage the folding rounds, the final message and the positions (`Whir.levelSpec`,
`Whir.closeSpec`, `Whir.foldRoundOf`).

- `Formal.whir_layout`. `Layout.nodes bs tr w` lists nodes in ArkLib's stage order, with the
  claims and `λ` in front. `Layout.expand` maps a node to Ziren's events with values erased:

  | node | Ziren events | bits |
  |---|---|---|
  | claims | one absorb per claimed value | — |
  | `λ` | check, draw, discard | `batchPow` |
  | fold pre-challenge | none | 0 |
  | fold message | three absorbs | — |
  | fold challenge | check, draw | `foldPow` of the round |
  | commitment | root | — |
  | OOD point | one draw per coordinate | 0 |
  | OOD answer | absorb | — |
  | positions | check, one index per query | `queryPow`, `finalPow` |
  | seed `ρ` | draw | 0 |
  | final message | one absorb per entry | — |

  The theorem states that the erased event list is the concatenation of the expansions. It has
  no hypothesis. So the absorbed messages and sampled challenges come in the same order on both
  sides under `expand`.
- `Formal.whir_layout_bits`. For a `Loaded` schedule the `λ` node has `batchPow` bits, the final
  positions have `finalPow`, and the folding and query inputs have the bits of the slots that
  `Assigned` reads from `Config.widths`. These are the bits `ScheduleBits.schedBits` uses.
- `Formal.batch_pow_node`. The `λ` node meets the per-node target of 13.10: the fraction
  `(l + 2^n·l)/|F|` of exceptional `λ` (14.17) times `2^-batchPow` is at most `2^-128`, for core
  with `l ≤ 2^21` and shrink with `l ≤ 2^20`.

- `Formal.opening_batch_node`, `Formal.batch_node_counts`: the stripe count. The batch has one
  claim per stripe of every committed round (`Grouped`). The pinned Ziren source
  (`bf38a7e`) fixes the stacking height at 21 and admits at most 32 preprocessed and 512 main
  stripes for a core shard (`MAX_ROUND_LOG_AREA = 30`, test
  `committed_stripe_bound_over_both_rounds`), and `2 · 2^27 / 2^21 = 128` stripes for a
  recursion proof (`RECURSION_PINS`). These counts are far inside the limits of
  `batch_pow_node`. The compress case bounds the `λ` node of compress word 0 (14.18) for a total
  area of at most `768 · 2^h` and for up to 768 stripes. In `opening_batch_node` the total area
  bound is a hypothesis on natural numbers.
- `Formal.checked_area`, `Formal.checked_batch_nodes`: the area bound from the checks. Building a
  recursion program asserts that its rounds commit fewer than `MAX_COMMITTED_CELLS = 3 · 2^29`
  cells (`recursive_jagged_pcs.rs`, `bind_prefix_sums`), and a bundle whose stacking height is
  not `DEFAULT_LOG_STACKING_HEIGHT = 21` is rejected when it is decoded for verification
  (`jagged_pcs.rs`). The circuit asserts that every column start and the total are below
  `3 · 2^29` (`StartBound`). Under `ChecksOpening`, with `3 · 2^29 + 2^ρ < p` and a committed
  area below `p`, the last bit row is the sum of the heights and that sum is the committed area
  (`Soundness.prefix_exact`), so the area is below `3 · 2^29` (`checked_area`). At stacking
  height 21 that is fewer than `768` stripes, and the `λ` node meets the target for core,
  shrink and compress (`checked_batch_nodes`). The premises are those of
  `Formal.jagged_verifier_checked`: the bit width of the rows, the row cube, a committed area
  below `p` (implied by the builder's assertion) and the stacking height 21, which the decoder
  enforces on the host side; the area itself is no longer a hypothesis.

- `Formal.shrink_stripe_count`: the count for the shrink proof, in place of the round number
  1024 of `batch_node_counts`. `tools/ark_stripes.py` extracts the frozen shape of the shrink
  proof from the pinned source into `Generated/ShrinkShape.lean`: the row counts are the
  table of `shrink_shape()` (`crates/prover/src/wrap.rs`), the preprocessed and main widths
  are printed by `tools/ark/dump_shrink_widths.rs` run against `zkm-recursion-core` at the
  pin. The check in `make check-composition` compares the rows and a digest of the source with
  the pin. A round commits the sum of `rows · width` over the chips, rounded to stacking
  blocks by `committed_dense_len`. The claim proves: the preprocessed round has 46 399 648
  cells and 24 stripes, the main round at the frozen rows has 71 565 328 cells and 40 stripes;
  any main round below the `2^30`-cell limit of the verifier has at most 512 stripes; and the
  `λ` node at `24 + 512 = 536` stripes meets the per-node target. Three parts are a hand
  model reviewed against the pinned lines and not extracted: `committedBlocks` for
  `committed_dense_len` (`crates/pcs/src/jagged.rs`, lines 299–307), the cell formula (the
  one of the pinned test `wrap_committed_stripes_are_pinned`, applied to the shrink machine),
  and the reading that the verifier bounds the main area and takes the preprocessed round
  from the verifying key (`crates/pcs/src/shard_level/verifier.rs`, line 563). The
  zero-knowledge variant of compress, which opens under the shrink schedule with mask columns,
  is not covered.

What remains, each named:

1. **Node order of the ArkLib object.** Closed in section 16.1: `Formal.whir_spec_moves`
   derives the node list from the paths of `whirSpec`, and `Formal.whir_layout_of_config`
   and `Formal.pinned_layout_agrees` tie `Layout.nodes` to it through the generated
   configurations. The count agrees with `whirChallenges` once `λ` is left out: 37, 37 and 38
   in block mode, where the out-of-domain samples of a level are one node, and 39 for core and
   shrink in sequential mode.
2. **Out-of-domain order.** The pinned Ziren (`bf38a7e`, since Ziren PR #670) draws all points
   of a level before it absorbs their answers. That is ArkLib's `OodMode.block`, the order of
   the model behind 13.10. Before PR #670 Ziren drew a point and absorbed its answer for each
   sample in turn, which is ArkLib's `OodMode.seq`. The two transcripts differ
   (`Claims/Ark.lean` has the case). The rest of this item analyses the sequential order; it
   describes Ziren before PR #670.
   `Composition/Ziren/Ark/Seq.lean` repeats the interleaved model with `OodMode.seq` and
   nothing else changed. ArkLib's round-by-round error of a sequence is the collision error
   of one sample, `C(L, 2) · κ · |F|^(κ-1) / |F|^κ`, at the challenge of the first step, and 0
   at the later steps; the product over the samples is not used. With the single-sample
   condition `Seq.OodShape` (`C(L, 2) · κ / |F| ≤ 2^-128` at every level) the Fiat–Shamir claim
   holds for the sequential model (`Formal.seq_fiatShamir_of_conditions`). Core and shrink
   meet the condition: `Formal.seq_fiatShamir_grinding` gives 39 challenges per path and
   error `(Q + 39) · 2^-128` for both. For compress the condition fails at two
   levels (13.12), so the sequential claim at `2^-128` is not established; the block-mode claim
   of 13.10 is the only one for that schedule, and it is the claim for the pinned code.
   A sharper state function would track the pairs of candidates that still collide: the state
   is lost after a point when `T` or more surviving pairs collide there. Its step errors are
   `#pairs · κ/(T·|F|)` (Markov) and, at the last point, `(T-1)·κ/|F|`
   (`Formal.ood_split_count`). With `T = 2^20` both are at most `2^-128` at every
   out-of-domain stage of the three schedules (`Formal.ood_split_good`). This is not composed
   into a Fiat–Shamir claim: ArkLib fixes the state function and the errors of the
   out-of-domain stage in `Whir.oodStageKnowledgeStateFunction` and `Whir.oodStageError`
   (`Protocol/SampleSecurity.lean`), and the sequence relation `Whir.oodSeqRel`
   (`Security/Sample.lean`) has no intermediate relation for surviving pairs. Those three
   definitions would have to take the state function as a parameter.
3. **`λ` is outside ArkLib's protocol.** The Fiat–Shamir step for the claims and `λ` is not
   proved. `batch_pow_node` is the node bound that step would use. The bounds on the exceptional `λ` are in 14.17 and
   14.18.
4. **Nonces.** ArkLib's `withGrinding` sends a nonce and reads a proof-of-work word at every
   challenge node. Ziren absorbs a witness only where the bits are positive, and checks the low
   bits of the next squeezed base-field element. At a 0-bit node the word has one value and
   the check passes it (`Formal.zero_bit_node`), and the Fiat–Shamir claims hold for every
   nonce type, so they hold with the one-valued nonce at these nodes. ArkLib's
   `Verifier.withGrinding_powWord_zero_verify` removes the checks when all nodes have 0 bits;
   no theorem removes the nonce and word of a 0-bit node from the protocol spec and its
   random-oracle keys when other nodes grind.
5. **Round message.** Ziren absorbs three coefficients; ArkLib's scalar round has a two-entry
   message (`Formal.refine_sumcheck_codec`).
6. **Positions.** ArkLib draws the positions of a stage as one uniform challenge. Ziren takes the
   low bits of one squeezed base-field element per query, which is not exactly uniform.
7. **Discarded squeeze** after `λ`: five base-field elements are sampled and dropped.
8. **Sponge.** ArkLib's challenge is a random-oracle value keyed by the statement and the
   messages so far. Ziren's is the output of a duplex sponge whose state chains all events.
   Section 16.2 gives the map between the two sequences and 16.3 names the assumption that
   is left.

### 13.12 Evaluated figures

`Composition/Ziren/Ark/Evaluated.lean`. Every figure in this section is an inequality between
rational numbers that `norm_num` evaluates and the kernel checks; none uses `native_decide`.
"Bits" is `-log2` of the value. The decimal figures in the tables are read off the checked
brackets.

**The interactive bound, with no grinding.** `Formal.core_interactive_bound`,
`Formal.shrink_interactive_bound` and `Formal.compress_interactive_bound`: along every path of the
interleaved model on Ziren's domains, for any encoder, ArkLib's round-by-round errors sum to at
most the value in the second column.

| schedule | error sum along a path, at most | bits | the evaluated expression is above | largest term |
|---|---|---|---|---|
| core | `0.828 · 2^-105` | 105.27 | `0.827 · 2^-105` | queries of level 1, `(3/4)^256`, 106.25 bits |
| shrink | `0.643 · 2^-105` | 105.64 | `0.642 · 2^-105` | queries of level 1, `(5/8)^157`, 106.46 bits |
| compress | `0.883 · 2^-102` | 102.18 | `0.882 · 2^-102` | queries of level 1, `(3460189/2^24)^45`, 102.49 bits |

All three are below 128 bits. The fourth column is a lower bound on `Bound.boundR`, the
expression that is evaluated, with the list sizes and fold bounds of `Grind/`. It shows that
this evaluation cannot give a better figure. It is not a lower bound on the error of the
protocol, and it is not an attack. The "largest term" column is computed outside Lean.

These figures are for uniform challenges and no proof of work. Ziren grinds at the fold and
query nodes, and the claims of 13.10 are about the Fiat–Shamir transform with those bits.

**The weakest node after grinding.** The claims of 13.10 need every stage term, times `2^-bits`
of its node, to be at most `2^-128` (`IGood.ShapeGood`). `Formal.grinding_node_margins` states
the same condition with every term multiplied by a factor `r` (`Evaluated.ShapeGoodBy`; at
`r = 1` it is `ShapeGood`):

| schedule | holds with `r` | fails with `r` | weakest node, bits |
|---|---|---|---|
| core | 1.188 | 1.189 | 128.25 |
| shrink | 1.372 | 1.373 | 128.46 |
| compress | 1.405 | 1.406 | 128.49 |

In every schedule the weakest node is the query node of the first level. The margin over
`2^-128` is between a quarter and a half of a bit, so the claims of 13.10 do not hold with a
target of `2^-129`.

**Sequential out-of-domain samples on compress (the order before Ziren PR #670).**
`Formal.compress_seq_ood`. ArkLib's
round-by-round analysis of `OodMode.seq` charges, at the first sample of a level, the collision
bound of one sample, `C(L, 2) · κ / |F|`, where `L` is the list size of the next word and `κ`
the number of variables (13.11, item 2). The claim proves that this expression is ArkLib's
`collisionProbBound` of the multilinear sample, and evaluates it at the three levels of
compress:

| level | `L` | `κ` | term | bits |
|---|---|---|---|---|
| 1 | 769 | 19 | at most `2^-128` | 132.52 (computed outside Lean) |
| 2 | 6145 | 15 | in `(2.194, 2.195] · 2^-128` | 126.87 |
| 3 | 49493 | 11 | in `(104.3, 104.4] · 2^-128` | 121.29 |

So the single-sample condition `Seq.OodShape` fails for compress
(`¬ Seq.OodShape`, part of the claim), and `Formal.seq_fiatShamir_of_conditions` does not apply
to it.

What this means, stated plainly:

- Ziren before PR #670 (for example `0d7c47d`) drew each out-of-domain point and absorbed its
  answer before it drew the next point. That is the sequential order. The pinned Ziren
  (`bf38a7e`) has the block order, so the figures 126.87 and 121.29 bits of the table describe
  the old order and not the pinned code.
- For core and shrink the Fiat–Shamir claim at `(Q + 39) · 2^-128` is proved in that order
  (`Formal.seq_fiatShamir_grinding`).
- For compress in that order, no Fiat–Shamir claim at `2^-128` is proved here. With ArkLib's
  state function for a sequence, the out-of-domain nodes of levels 2 and 3 have errors of
  126.87 and 121.29 bits, and these nodes have no proof of work.
- What is proved for compress in that order is a claim at the weaker target:
  `Formal.compress_seq_fiatShamir_grinding` gives Fiat–Shamir knowledge soundness with error
  `(Q + 41) · 105 · 2^-128`, which is below `(Q + 41) · 2^-121`. The factor 105 bounds the
  level-3 term of the table; every other stage term meets `2^-128` as in block order. The
  general statement is `Formal.whir_fiatShamir_nodeBits_at`: if every stage term times
  `2^-bits` of its node is at most a target `T`, the error is `(Q + challenges) · T`
  (`NodeRel.lean`, `SeqAt.lean`).
- No attack is known. The figures come from the proof method: ArkLib's state function for a
  sequence declares the state lost as soon as two candidates collide at the first sample and
  does not use the second sample. A prover gains from a collision only if it also holds at the
  second sample, and no prover message other than the forced answer lies between the two. The
  counting lemmas `Formal.ood_split_count` and `Formal.ood_split_good` (13.11) show that a
  state function that tracks the surviving pairs has step errors of at most `2^-128` at every
  out-of-domain stage of the three schedules. That state function is not composed with
  ArkLib's theorem, so this is an argument and not a proved claim.
- In block order, where the points of a level are drawn together, compress is proved at
  `(Q + 38) · 2^-128` (`Formal.compress_fiatShamir_grinding`, 13.10). Block order is what the
  pinned Ziren implements.

## 14. Refinement: what remains between Ziren's equations and the ArkLib verifier

For one commitment the refinement is proved, with Merkle binding as a hypothesis
(`Formal.whir_single_refinement`, Section 14.8): under an encoding map `enc`,
`Batch h gen tr [root] point [b]` holds iff Ziren's sum checks and Merkle authentications hold and
the ArkLib verifier `(oracleVerifier (whir (Interleaved.whirSpec' monomialEncoder P))).verifyWith`
accepts the transcript `enc tr`, reading the committed words as oracles. The items below are what
that statement needed. Items 2 to 5 are now proved. Item 1 is the binding hypothesis of the
theorem. The multi-commitment step and Fiat–Shamir stay outside that theorem; the two paragraphs
after the list say where they are treated.

1. **Oracle versus Merkle openings.** ArkLib's verifier queries an ideal oracle for the fiber
   chart of each committed word. Ziren authenticates Merkle paths under a hash (`Queries`,
   `Authenticated`). Equivalence holds only conditionally on the paths authenticating against the
   committed roots, with the oracle defined as the committed table. Turning that into soundness
   needs the extraction argument of `Formal.model_merkle_extract`.
2. **Sumcheck codec.** Ziren's round messages are degree-two `(a, b, c)` triples, checked by
   `RoundEquations`. ArkLib's scalar fold receives a polynomial message and checks it in its own
   basis. The map between the two bases and the evaluation-at-0/1 convention must be shown to
   preserve the check.
3. **Bit order.** ArkLib folds the first `k` row bits of `Fin (2^(k+c))`, and positions are
   `Fin (2^n)`. Ziren folds variables in transcript order and indexes positions by bit lists
   (`Positioned`). The permutation must be fixed and shown to commute with folding and with
   `foldedDomain`.
4. **Batching exponents.** ArkLib batches the `1 + s + t` claims of a level with
   `BatchSchedule.power` (`1, ρ, ρ², …`). Ziren adds `powers l.rho 1 (ood ++ answers)` to the
   running claim and keeps Lagrange or monomial terms (`termsAt`). The exponent offsets, and the
   handling of the running claim as the power-0 term, must agree.
5. **Final check.** ArkLib's closing stage reads `t` positions and checks the final message
   directly. Ziren's `Closing` evaluates the accumulated terms against `tr.poly`.

**Multi-commitment step (lambda).** Ziren's first oracle is several roots, each a batch of
stripes, combined by `powers tr.lambda 0 batches.flatten` before the first fold. ArkLib's protocol
starts from one committed word. Extending the refinement needs either an ArkLib batching stage in
front, with its proximity-gap error (`Formal.lambda_batching` gives only the algebraic count), or
a reduction showing that the λ-combination of the stripe words is the single word ArkLib folds,
with the combined list bound. Neither exists in ArkLib `eb55e25`. Section 14.13 extends the
refinement to several roots, and 14.17 and 14.18 bound the exceptional `λ`; the two are not
composed.

**Fiat–Shamir and grinding.** The ArkLib theorems used here are in the interactive model with
uniform challenges. Ziren derives its challenges from a duplex sponge and grinds query, fold and
batch challenges. ArkLib's Fiat–Shamir theorem with grinding is instantiated in 13.7 and 13.10,
and 14.14 and 14.15 move the refinement to that verifier. The identification of Ziren's sponge
with ArkLib's oracle stays open (14.14).

### 14.1 Refinement pieces proved (single commitment)

`Composition/Ziren/Ark/Refinement.lean`:

- **Sum-check codec** (`Formal.refine_sumcheck_codec`). Ziren sends the coefficients `(a, b, c)`
  of `a + bX + cX²` and checks `p(0) + p(1) = σ`. ArkLib's scalar round sends `(a', b')` with no
  check and moves to `scalarFoldValue σ r a' b'`. Under `(a, b, c) ↦ (a, b + 2a)`, Ziren's round
  equations hold iff every message passes its sum check and ArkLib's claim chain ends at the
  final claim. On check-passing messages the codec is a bijection onto ArkLib's messages
  (`codec_decode`, `codec_injective`), so Ziren's extra check excludes no ArkLib transcript.
- **Batching exponents** (`Formal.refine_batch_exponents`). `y + Σ_i ρ^(1+i)·v_i` equals
  `BatchSchedule.power` applied to `y :: vs`. For each level, `vs` is the OOD answers followed by
  the query answers.

The other items of the list in Section 14 are proved in 14.3 to 14.5 and assembled in 14.8:

1. **Oracle reads versus opened leaves.** ArkLib queries ideal oracles; Ziren checks Merkle
   paths (`Queries`, `Authenticated`). Binding is the hypothesis `Single.Binding` of 14.8. In the
   random-function model, `Formal.model_merkle_extract` quantifies it; that theorem is not
   connected to `Single.Binding` here.
2. **Bit order.** Proved in 14.4 and used in 14.8 (`Single.foldList_eq`, `Single.posOf`).
3. **Claim order.** Proved in 14.4 and used in 14.8 (`Single.levelOut_enc`).
4. **Weights.** Proved for the whole run by the invariant `Single.Inv` (14.8).
5. **Final check.** Proved in 14.8: ArkLib's "final claims" check is Ziren's final-query check,
   and ArkLib's "direct sum" check is `Closing` (`Single.closing_iff`).

### 14.2 Multi-commitment step

`Formal.multi_commit_union` (`Composition/Ziren/Soundness/MultiCommit.lean`) reduces Ziren's batch
opening to the single-word protocol with a union bound. With `λ` and `ω` uniform, the acceptance
probability is at most `(#stripes − 1)/|F| + e/|Ω|`.

The hypotheses that remain, each named:

- `single`: when the combined claim is false, the single-word verifier accepts at most `e` inner
  outcomes. Section 14.17 derives its probabilistic form from ArkLib's theorem for core and
  shrink.
- The proximity-gap step: if one committed word is far from the code, the `λ`-combination is far
  too. Sections 14.7 and 14.17 prove it in the unique-decoding regime (core and shrink), and
  14.18 in the Johnson regime (compress).
- Merkle binding for each commitment (`Formal.model_merkle_extract`).
- The refinement items of 14.1.

### 14.3 Final check

`Formal.refine_final_expansion`: Ziren's final-query check `z.1 = expansion poly (point g bits n)`
evaluates `poly` in the coefficient basis at `y = g^index`. That is the codeword of ArkLib's
`ProductEncoding.monomial` at `y`, so a refinement has to use that encoding.

### 14.4 Bit order, weights and claim order

`Composition/Ziren/Ark/Weights.lean`. A list entry `i` is a table entry `i`, and a point entry `l`
is variable `l`, the lowest first.

- **Bit order** (`Formal.refine_bit_order`). Ziren's `vertices` puts the most significant bit at
  the head and pairs it with the last point coordinate. So `multilinear vs p` is ArkLib's
  `tableEval`, and Ziren's leaf fold `answer` is ArkLib's oldest-first column fold on the lowest
  row bit. Ziren's interleaved commitment puts the column index in the low `ff` variables, and
  ArkLib's rows are the lowest bits.
- **Query weights** (`Formal.refine_query_weight`). A monomial term at the power point of `y`
  contributes its coefficient times `⟨foldAll rs (y^w), poly⟩`. Here `foldAll` applies ArkLib's
  `partialEvalLow` with the term's challenges, oldest first. One fold step maps `y^w` to
  `(1 + r(y−1))·(y²)^w`, which is Ziren's `fold` factor.
- **OOD weights** (`Formal.refine_ood_weight`). The same holds with the equality table of `z`. One
  step contributes the factor `1 − z₀ − r + 2 z₀ r` of Ziren's `equality`.
- **Claim order** (`Formal.refine_claim_order`). The new terms of a level have coefficients
  `ρ^1, …, ρ^(s+t)`, OOD terms first. ArkLib batches `[folded] ++ OOD ++ reads` with `ρ^i`
  (`BatchSchedule.power`), so the order and the exponents match without any permutation.

Section 14.8 assembles these pieces, the sum-check codec (14.1) and the final check (14.3) into
one iff. The Merkle reads (`Queries`, `Authenticated`) stay a named hypothesis there.

### 14.5 Domain identification

`Formal.refine_domain`: if `g` has order `2^m`, Ziren's query point `point g bits n` is the
power point of position `index bits` of the embedding `i ↦ g^i`. `index` reads the bits least
significant first, and the position is in range. The security theorems hold for any embedding, so
the model can use the domains `i ↦ h.cast (gen j)^i`. The remaining premise is that Ziren's
generator `gen j` has order `2^j`; `orderOf_map` carries that order through `h.cast`.

### 14.6 Ziren's generators

`Formal.ziren_gen_order`: Ziren's `gen j` is CompPoly's `KoalaBear.twoAdicGenerators[j]`, and it
has order `2^j` in `KoalaBear.Ext5` for `j ≤ 24`. `Formal.koalabear_two_adic_table`, in the
Plonky3 environment, proves that Plonky3's `TWO_ADIC_GENERATORS` equals that CompPoly table.
Every ring hom from `ZMod p` agrees with Ziren's `h.cast` (`GenOrder.cast_eq`).

The registered WHIR claims (`whir_arklib_rbr`, `whir_interleaved_rbr`, `whir_arklib_mle_rbr`,
`whir_interleaved_bound_real`) now use the domains `i ↦ gen j ^ i` (`GenOrder.zirenDomain`) and
no longer a chosen primitive root.

What is not proved here: that `two_adic_generator(j)` returns entry `j` of the table. That is the
Plonky3 implementation, checked only by reading the code.

### 14.7 The lambda step and the batch-opening bound

`Composition/Ziren/Soundness/LambdaGap.lean` covers the batching of several committed words.

- `Formal.lambda_combined_curve`: Ziren's combination `powers λ 0` is ArkLib's
  `Curve.polynomialCurveEval`.
- `Formal.lambda_far_count`: the contrapositive of ArkLib's BCIKS20 Theorem 6.1
  (`large_agreement_set_on_curve_implies_correlated_agreement`, unique-decoding regime). Without
  correlated agreement, at most `n·l` values of `λ` make the combined word close to the code.
- `Formal.batch_opening_count`: the top counting bound for one batch opening,
  `(l + n·l)·|Ω| + |F|·e`. It replaces the open proximity-gap hypothesis of 14.2. Its hypothesis
  `single` is the single-word bound: at most `e` accepted inner outcomes when the combined word
  is far from the code, or close to a codeword whose value differs from the combined claim.
- `Formal.word0_radius`: word 0 has unique-decoding radius `1/4` (core) and `3/8` (shrink). These
  equal the distances of the word-0 certificates, so `δ` can be taken at the radius
  (`Word0.core_batch_opening`).

Compress is in the Johnson regime at word 0; see 14.18. The committed words of
`batch_opening_count` are single Reed–Solomon words. Section 14.17 treats Ziren's interleaved
stripes and removes the premise `single`.

### 14.8 The single-commitment refinement

`Composition/Ziren/Ark/Eval.lean`, `NatTable.lean` and `Single.lean`.

**ArkLib's verifier in closed form** (`Formal.whir_arklib_accepts_iff`). On the interleaved
instance, for any product encoding, the oracle verifier accepts the transcript of the moves `d`
iff `Eval.Accepts` holds. `Accepts` is a recursion over the levels: each level replaces the claim
by the batched claim `[folded] ++ OOD ++ reads` with coefficients `ρ^i`, and the word by the next
word. At the end every read claim and the folded claim must hold on the final message. The
"history length" and "batch arity" checks of ArkLib's script hold for every transcript
(`Eval.levelStep_checks`). Every transcript is the transcript of some moves
(`Eval.toTr_surjective`).

**The refinement** (`Formal.whir_single_refinement`). Fix parameters `P : IParams F k c n`, a
schedule `tr`, one root, a point and the claimed values `b`. Let `o` be the first word and `w`
the words of the later levels. The hypotheses are:

- `Single.Shaped`: the schedule has the shape of `P`. Every level has `k` sum-check messages,
  `p.ood` out-of-domain points of the right length and `p.queries` sampled indices of at most `n`
  bits; the closing stage has `finalLog = c`, `2^c` final coefficients and `t` indices; and each
  domain of `P` is `i ↦ h.cast (gen j)^i` for Ziren's generator of that round.
- `point.length = k + c`.
- `Single.Binding`: for each source, every packing of the opening buffer that authenticates
  shows, at each sampled index, the column of that source's word. For the first source the shown
  column is the combination by `lambda` of the opened rows. This is Merkle binding. It is a
  hypothesis and is not proved.

The conclusion is: `Batch h gen tr [root] point [b]` holds iff

- `Single.Side` holds: every sum-check message passes `p(0) + p(1) = σ` against the running
  claim, and every opening buffer authenticates against its source; and
- ArkLib's oracle verifier for `whirSpec' monomialEncoder P` accepts the transcript
  `Single.enc tr P tr.layers w` on the input claim "the equality weight of `point` has value
  `powers lambda 0 b`", with `o` as the input oracle.

The encoder sends a sum-check message `(a, b, c)` to ArkLib's `(a, b + 2a)` and drops `c`. The
sum check determines `c`, and ArkLib's scalar round has no such check, so the sum checks are in
`Side` and not in ArkLib's acceptance. The Merkle authentication is in `Side` for the same
reason: ArkLib's verifier reads ideal oracles. The proof keeps the invariant `Single.Inv`:
ArkLib's weight table is the sum of Ziren's terms, each folded by the challenges drawn since the
term was created.

`Single.Tiny` is an instance with one fold round, no query and one final coefficient. Its
hypotheses hold, and `Claims/Ark.lean` has one accepted and one rejected transcript for it.

What the theorem does not cover:

- Merkle binding (`Single.Binding`) is assumed. It is not derived from collision resistance or
  from `Formal.model_merkle_extract`.
- Several commitments are treated in 14.13.
- Soundness of Ziren's equations. The iff is about acceptance of one transcript.
- Fiat–Shamir, the sponge and grinding.

### 14.9 The refinement for a loaded schedule

`Composition/Ziren/Ark/SingleLoaded.lean`. `Formal.whir_single_refinement_loaded` replaces
`Single.Shaped` by `Loaded cfg n p tr w` and `(shape tr tr.layers tr.firstRate).Folded 24`. The
parameters are `SingleLoaded.paramsOf`: the schedule's shape on the domains
`i ↦ h.cast (GenOrder.gen j)^i`, which are the parameters `GenOrder.zirenP` of the soundness
claims. `shaped_of_sized` derives `Shaped` from `Sized` (`loaded_shape`): every sampled index has
exactly as many bits as its domain, so the bound on the bit length holds with equality, and every
out-of-domain point has the remaining dimension. The generators in `Batch` are `GenOrder.gen`.
That the circuit's generator lookup returns these values is the trusted reading of Section 14.6.

### 14.10 An instance with queries

`Composition/Ziren/Ark/SingleExample.lean` (`Single.Queried`): two variables, one level with one
fold and one query, a closing stage with one fold and one final query. Both domains have one
point, so each index is the empty bit list and each Merkle path is empty; a leaf authenticates
when its hash is the root, and the roots are defined as those hashes. `shaped` and `binding`
hold, `side` holds for every last message, and `batch_iff'` shows that `Batch` holds exactly for
the honest last message. `Claims/Ark.lean` derives through the refinement that ArkLib's verifier
accepts the honest transcript and rejects one whose last message passes its sum check with a
wrong constant coefficient. The instance has no out-of-domain sample, and its Merkle trees have
depth zero.

### 14.11 Merkle binding or a collision

`Composition/Ziren/Ark/SingleMerkle.lean`, `Formal.whir_binding_or_collision`. `Single.Binding`
is reduced to `Formal.model_merkle_extract`:

- `Single.Committed` says that each word is committed under the root of its source at the
  sampled indices. For a folded source, the limbs of the word's column at each sampled index
  have an authenticated opening. For the first source there are rows of width `2^k`, as many as
  the batch, with an authenticated opening, whose combination by `lambda` is the column.
- If `Committed` holds, the limb encoding is injective of fixed length (`Single.LimbsInj`) and
  the parameters have at least one level, then `Binding` holds or there is a collision of the
  leaf hash or of the compression function (`Single.Collision`).

The proof compares each opening in the proof with the committed opening at the same index. If
the hashed words differ, `merkle_extract` gives the collision. If they agree, the fixed limb
length and the fixed row width give equal values.

What remains idealized:

- `Committed` itself. Nothing here produces the words from the roots. In the random-oracle
  model an extractor reads the tree from the prover's hash queries; that extractor is not
  formalized, and neither is the case of a root the prover never opened consistently.
- The probability of a collision. `Formal.model_capacity_collision` counts collisions of a
  random function on a fixed query set; an adaptive prover is not covered.
- `LimbsInj` is a hypothesis on `h.limbs`.
- The level requirement. `Valid` checks the row widths of the first source only when it is not
  the last source, so the reduction is stated for parameters with at least one level. The pinned
  schedules have several rounds.

### 14.12 Composition with the soundness claims

`Formal.whir_batch_interactive` puts the refinement next to `Formal.whir_interleaved_rbr` for
the same verifier `V`: ArkLib's oracle verifier with the parameters `GenOrder.zirenP` of the
loaded schedule and the monomial encoding.

- `V` is round-by-round knowledge sound with ArkLib's per-stage errors.
- If `Batch` holds on a schedule, for words bound to its openings, then `V` accepts the encoded
  transcript. This part is deterministic.

What this gives: the set of transcripts that Ziren accepts is, after encoding, a subset of the
transcripts that `V` accepts. A bound on `V` accepting in a given experiment is therefore a
bound on `Batch` holding in that experiment.

What it does not give:

- The experiment of the first part is ArkLib's interactive game: at each challenge node the
  challenge is uniform and independent of the earlier moves. Ziren's challenges come from a
  duplex sponge over the transcript. No theorem here says that the sponge's outputs are
  distributed as in that game, so no probability bound for Ziren's verifier follows.
- The Fiat–Shamir claims (`Formal.whir_fiatShamir_grinding` and the per-schedule
  `core_`, `shrink_`, `compress_fiatShamir_grinding`) concern
  `((oracleVerifier (whir W)).toPlain.withGrinding g Nonce).fiatShamir` in ArkLib's cached
  random-oracle model. That verifier receives the words in the clear, checks ArkLib's
  proof-of-work predicate and derives challenges from ArkLib's oracle. The refinement is proved
  for the oracle verifier `V` only. Its transfer to the plain verifier with grinding, and the
  identification of ArkLib's oracle with Ziren's sponge and of ArkLib's proof-of-work check
  with Ziren's, are not proved.
- A witness. Knowledge soundness of `V` gives an extractor in ArkLib's game. No extractor for
  Ziren's verifier is constructed.

### 14.13 Several commitments

`Composition/Ziren/Ark/SingleMulti.lean`.

- `Formal.whir_multi_refinement`: the refinement for a first source with several roots. The
  induction `Single.rounds_iff` does not depend on the source, so the statement and the proof
  are those of 14.8, with the source `.initial roots (batches.map List.length)`, the claim
  `powers lambda 0 batches.flatten` and the extra conjunct `roots.length = batches.length`.
  ArkLib's run still starts from one word `o`: the word the first source binds to.
- `Formal.whir_binds_of_stripes`: if every authenticated query opens the rows of stripe words
  `U` at its position, the first source binds to `combineRows U lambda`, the combination of
  the stripes by powers of `lambda`, entry by entry. This is the combined word of the
  batch-opening bounds of 14.17 and 14.18 (`Formal.virtual_combine_rows`).

Not covered: the soundness of the combination step. ArkLib's theorem applies to the combined
word. That a false claim about some stripe makes the combined claim false, except for few
`lambda`, is `Formal.batch_opening_count` (14.7) and `Formal.batch_false_accept` (14.17). Both
are stated for the same combined word as this refinement; no theorem composes them with it. The stripe hypothesis of
`whir_binds_of_stripes` is Merkle binding per stripe and is assumed.

### 14.14 The plain verifier with grinding and Fiat–Shamir

`Composition/Ziren/Ark/SinglePlain.lean`. The per-schedule Fiat–Shamir claims are about
`((oracleVerifier (whir W)).toPlain.withGrinding g Nonce).fiatShamir`. Three deterministic steps
move the refinement to that verifier, each from ArkLib's own lemma:

- `Formal.whir_plain_grind_accepts_iff`: the plain verifier with grinding accepts a transcript
  iff every proof-of-work word passes (`Verifier.withGrinding_verify`) and the oracle verifier
  accepts the transcript without nonces and words, its queries answered by the words in the
  transcript (`OracleVerifier.toPlain_verify`).
- `Single.fiatShamir_accepts`: if the cache of ArkLib's random oracle holds every challenge of
  a transcript at the key (statement, challenge node), the Fiat–Shamir verifier's completion of
  the transcript's prover messages returns the transcript (`complete_cached`), so the
  Fiat–Shamir verifier decides as the interactive one on it.
- `Formal.whir_batch_fiatShamir`: the composition with the refinement. If `Batch` holds, the
  transcript with grinding encodes the schedule and the words, its words pass and the cache
  holds its challenges, then ArkLib's Fiat–Shamir verifier with grinding accepts the proof.
  `Formal.whir_grinded_exists` gives such a transcript above every oracle transcript.

In ArkLib's model of grinding, the prover sends a nonce before each challenge node and the
challenge is a pair: a proof-of-work word and the challenge of the protocol, both answers of the
oracle at that node. The verifier tests the word. In ArkLib's Fiat–Shamir, the key of a
challenge is the statement together with the prover messages sent before it. For the plain WHIR
verifier the statement is the input claim with the first word, and the prover messages are the
nonces, the sum-check messages, the committed words in full, the out-of-domain answers and the
final message.

What remains between this and Ziren's challenger, by reference to the order of
`Formal.whir_layout` (13.11: claims and `λ` first; per level
the folding rounds with witness, message and challenge, then the commitment, all out-of-domain
points and then their answers, the positions and the seed; then the closing rounds,
the final message and the final positions):

1. **Keys.** Before each challenge Ziren's duplex challenger has absorbed the claimed values,
   the roots, the messages, the answers and the witnesses so far. ArkLib's key holds the words
   themselves where Ziren absorbs their roots, and the equality weight of the point where Ziren
   has the point. A map from ArkLib's keys to Ziren's absorbed prefixes exists (hash each word
   to its root). It is injective on the keys a prover queries only if no two queried words have
   the same root, which is the collision event of 14.11. The map and this argument are not
   formalized.
2. **Node by node.** That the nodes of ArkLib's plain protocol with grinding, in order, are the
   nodes of `Layout.nodes` is not proved here. Known differences: ArkLib's folding round has a
   pre-challenge that Ziren does not draw; Ziren has the claims and the `λ` node before the
   protocol; Ziren draws one seed where ArkLib's batching stage draws its seed; Ziren draws
   positions as bit strings after one proof-of-work check for the whole query set.
3. **Proof of work.** Ziren observes the witness and tests sampled bits. ArkLib tests a word
   that the oracle returns together with the challenge at the node after the nonce. The
   identification of the witness with the nonce and of the tested bits with the word is not
   proved. Nodes that Ziren does not grind need the check `GrindingCheck.powWord 0`.
4. **The oracle.** `hit` speaks of a cache of ArkLib's keyed random oracle. That Ziren's sponge
   behaves as that oracle on the absorbed prefixes is the random-oracle idealization. ArkLib has
   a duplex-sponge Fiat–Shamir framework (`Interactive/FiatShamir/DuplexSponge`); it is not
   instantiated for Ziren's challenger here.

### 14.15 The composed statement

`Formal.whir_batch_fiatShamir_sound` states two facts about one verifier `V`: the Fiat–Shamir
transform of ArkLib's plain verifier with grinding for `whirSpec' monomialEncoder P`.

1. Under the hypotheses of `Formal.whir_fiatShamir_grinding` (`WhirSecurity`, a counting
   predicate that counts every challenge query, and `e` bounding every node error times its
   pass probability), `V` is knowledge sound in ArkLib's cached random-oracle model with error
   `(Q + whirChallenges W)·e` against provers with `Q` counted queries.
2. If `Single.Shaped`, `Single.Committed`, `Single.LimbsInj` and `Single.HasLevel` hold, a
   transcript with grinding encodes the schedule and the words, its proof-of-work words pass,
   `Batch` holds, and the oracle's cache holds every challenge of that transcript at its key,
   then `V` accepts the proof or the hash or the compression function has a collision.

For the pinned schedules, `Formal.core_fiatShamir_grinding`, `shrink_` and `compress_` supply
the hypotheses of part 1 with `e = 2^-128`; this theorem is stated for general parameters and
is not instantiated at them here.

What this is not. It is not one inequality `Pr[a Q-query prover makes Ziren accept a false
claim] ≤ (Q + challenges)·e + Pr[collision]`. Section 14.19 states one inequality for a verifier
whose decision is Ziren's, inside ArkLib's experiment, with binding as part of the event. The
inequality for Ziren's own experiment needs Ziren's verifier to run against the same oracle as
`V`, with these named hypotheses discharged inside the experiment:

- `hit`: Ziren's challenges and tested proof-of-work bits are the oracle's answers at ArkLib's
  keys. This is the identification of 14.14 (keys, node order, proof of work, sponge).
- `henc`: the prover's messages are the encoding of the schedule and of the full words. Ziren's
  proof carries roots and openings, not words; the words come from `Committed`, which is
  assumed (14.11).
- `Committed`, `LimbsInj`, `HasLevel`, `Shaped`: as in 14.8, 14.9 and 14.11.
- A bound on the collision event against an adaptive prover.
- "False claim": for part 1 it means that no witness of `whirInRel` exists for the input claim
  and the first word. That a false Ziren claim about one committed polynomial gives such a
  statement uses the distance threshold `A` and is not proved.

### 14.16 An instance with a Merkle path and an out-of-domain sample

`Composition/Ziren/Ark/SingleExample2.lean`, namespace `Single.Deep`. Two variables, for any
field with `1 ≠ -1`. The level has one fold, one out-of-domain sample at `[z]` and one query on
the domain `{1, -1}`; the opening is at the index `[true]` and its Merkle path has one sibling,
so `Valid` uses the compression function. The closing stage has one fold and one final query.
`shaped`, `binding` and `side` hold, and `batch_iff'` says `Batch` holds iff the last message
has the honest value `q + ρ(1 - z)q + ρ²q`. Two examples in `Claims/Ark.lean` apply
`Formal.whir_single_refinement`: ArkLib's verifier accepts the honest run and rejects the run
with that value plus one, where every sum check and authentication still passes.

### 14.17 The batch opening from ArkLib's theorem (core and shrink)

`batch_opening_count` and `multi_commit_union` assume the single-word bound `single` in counting
form. ArkLib's theorem is a probability statement about an adaptive prover in the cached
random-oracle model, so the composition is stated in `ENNReal`. The counting theorems are kept.

`Composition/Ziren/Soundness/InterleavedGap.lean` (no ArkLib protocol types):

- `Formal.interleaved_lambda_count`. A stripe is an interleaved word: one value per position
  and row, with Reed–Solomon rows. Stripes are combined with powers of `λ` row by row
  (`combineRows`, Ziren's `Whir.virtual`). For a linear injective encoder onto the stacks of
  Reed–Solomon rows and a threshold `A` with `n + deg ≤ 2A`: if the batch relation `BatchRel`
  fails, the single-word relation `OneRel` holds for the combined claim and word at no more than
  `l + n·l` values of `λ`. `BatchRel` asks for messages with the claimed values whose codewords
  agree with all stripes on `A` common positions. The proof applies BCIKS20 Theorem 6.1 to each
  row, identifies the close codeword by unique decoding, and bounds the positions where a
  stripe disagrees by double counting.

`Composition/Ziren/Ark/BatchSound.lean`:

- `Formal.narg_false_accept`. ArkLib's `NARG.Verifier.knowledgeSoundness` with error `err`
  gives, for every prover within the query budget `Q`:
  `Pr[chosen statement has no witness ∧ verifier accepts with a valid output] ≤ err Q`.
  This is the probabilistic form of `single`, with no extra hypothesis.
- `Formal.batch_false_accept`. For a knowledge-sound non-interactive WHIR verifier of a product
  encoding with `2^n + 2^c ≤ 2A`: if `BatchRel` fails, then with `λ` uniform and a prover
  `adv λ` of budget `Q` for each `λ`,
  `Pr[adv λ chooses the λ-combined statement ∧ valid acceptance] ≤ (l + 2^n·l)/|F| + err Q`.
- `Formal.core_batch_sound`, `Formal.shrink_batch_sound`. The instances for the pinned
  schedules, composed with `core_fiatShamir_grinding` and `shrink_fiatShamir_grinding`.

| schedule | word 0 (rows, message bits, positions) | threshold `A` | bound at budget `Q`, `l + 1` stripes |
|---|---|---|---|
| core | `2^3`, 18, `2^19` | 393216 | `(l + 2^19·l)/|F| + (Q + 37)·2^-128` |
| shrink | `2^3`, 18, `2^20` | 655360 | `(l + 2^20·l)/|F| + (Q + 37)·2^-128` |

**What the conclusion means.** The relation is the batch relation on the committed stripes:
there are messages `m_j` of `2^21` entries with `⟨w, m_j⟩ = cs_j` whose interleaved codewords
agree with all stripes on at least `A` common positions. Here `w` is the claim weight, which is
the equality table of the opening point for Ziren. The theorem bounds the probability of
accepting a statement outside the language of that relation. It is the soundness form of
knowledge soundness in the unique-decoding regime, where the witness is determined by the
stripes. It does not exhibit an extractor for the batch. "Valid" is ArkLib's
`OutputJudgement.valid`; for the decoder that returns the unit witness on every acceptance it
is acceptance by the verifier. `Q` counts the prover's queries selected by `counts`, which
includes every keyed random-oracle query. The term `(l + 2^n·l)/|F|` is below `2^-128` for
`l ≤ 2^8` (core) and `l ≤ 2^7` (shrink) before any grinding.

The premises of the two schedule theorems are the falsity of the batch relation and the
parameters of ArkLib's model. None is a soundness claim. The statements are about ArkLib's
verifier, and they idealize or leave open the following:

1. **Random oracle.** Challenges come from ArkLib's cached random oracle keyed by the statement
   and the prover's messages. Ziren uses a duplex sponge over a permutation.
2. **Oracle words.** The stripes and every later word are oracles that are part of the
   statement or the transcript. Ziren commits to them with Merkle trees; binding is
   `Formal.model_merkle_extract` in a separate model.
3. **The `λ` round is interactive.** `λ` is uniform and drawn after `w`, `cs` and `U` are fixed.
   The Fiat–Shamir step for `λ`, with Ziren's `batchPow` grinding, is not proved (see 13.11 for
   the per-query bound it would use).
4. **Refinement.** Sections 14.8 and 14.13 relate Ziren's `Batch` equations to ArkLib's oracle
   verifier under a binding hypothesis. That refinement is not composed with these bounds.
5. **Jagged and stacking layers** reduce Ziren's opening to this batch and are outside the
   theorem.

### 14.18 Interleaved rows, and the compress schedule

`Composition/Ziren/Soundness/Virtual.lean` identifies the word of 14.17 with Ziren's equations.

- `Formal.virtual_combine_rows`. At a position of the first oracle Ziren opens one leaf row per
  stripe, each with `width = 2^k` entries, and `Whir.virtual` combines the rows with powers of
  `λ` entry by entry. Read stripe `j` as the interleaved word `U j : position → row → F`, where a
  leaf entry is an ArkLib row. Then the virtual leaf lists `combineRows U λ` at that position.
- `Formal.combine_rows_curve`. Row `r` of `combineRows U λ` is ArkLib's polynomial curve through
  the rows `r` of the stripes. This is the word to which `lambda_far_count` (Theorem 6.1) is
  applied, once per row, in `interleaved_lambda_count`.

A Ziren leaf "row" is one stripe; its entries are the rows of ArkLib's interleaved word.
Not proved: that the opened leaves are the committed stripes (Merkle binding), and the cast of
base-field leaves into the extension (`h.cast`), which is applied entrywise before `virtual`.

**Compress.** Word 0 of the compress schedule, `(2, 19, 24)`, is certified in the Johnson regime
(`Grind/Compress.lean`), so 14.17 does not apply to it. Two steps of the argument of 14.17 use
unique decoding:

1. **Rows to positions.** Unique decoding identifies the close interleaved codeword with the
   combination of the row codewords, which makes the agreement sets common to all rows.
2. **Claims.** The single-word relation holds for some close codeword at `λ`; unique decoding
   makes it the combination of the decoded stripes.

`Composition/Ziren/Soundness/JohnsonGap.lean` replaces both.

- `Formal.interleaved_lambda_mca`. Hypotheses: `enc` linear and injective with codewords the
  stacks of Reed–Solomon rows; for every row `r` a set `bad r` outside which ArkLib's exact
  power agreement holds for the rows `r` of the stripes at threshold `A` (every close
  polynomial is the `λ`-combination of polynomials whose common agreement set is its agreement
  set); a finite list `Lst` that contains every tuple of messages in joint agreement with the
  stripes on at least `A` positions; the batch relation fails. Conclusion: the single-word
  relation holds at no more than `Σ_r #(bad r) + #Lst · l` values of `λ`.
- `Formal.interleaved_lambda_johnson`. With `deg = D + 1` and `A ≥ (√ρ₋ + η)·n`, ArkLib's
  `exists_johnson_curve_exactPowerAgreement_of_fintype` supplies the sets `bad r`, and the
  count is at most `|R| · l · johnsonSuccExceptionCount n D A η + #Lst · l`.
- `Formal.compress_lambda_node`. For compress word 0 (`2^2` rows, `2^19` entries per row, `2^24`
  positions, threshold `3460189`) the exception count is at most `2^36`, so the exceptional
  `λ` number at most `4 · l · 2^36 + #Lst · l`. With at most `2^14 + 1` stripes and
  `#Lst ≤ 2^36`, the fraction of exceptional `λ` times `2^-batchPow` (`batchPow = 27`) is at
  most `2^-128`. The pinned verifier admits at most 128 stripes for a recursion proof (13.11),
  and every checked opening at stacking height 21 has fewer than 768
  (`Formal.checked_batch_nodes`).

- `Formal.stripe_tuple_list`. The list hypothesis is discharged. A tuple of stripes in joint
  agreement is one codeword of the interleaved code with rows `Fin (l + 1) × Fin (2^k)`, and
  ArkLib's Johnson bound for interleaved agreement lists holds for any row index type. So the
  bound `1/(2 η √r)` of a single word holds for the tuples, for any number of stripes.
- `Formal.compress_lambda_closed`. For compress word 0 the bound is 97, the exceptional `λ`
  number at most `(4·2^36 + 97)·l`, and the `λ` node meets `2^-128` with `batchPow` for up to
  `2^14 + 1` stripes, with no list hypothesis. The stripe count `l + 1 ≤ 2^14 + 1` is a
  hypothesis of this claim; `Formal.batch_node_counts` and `Formal.checked_batch_nodes`
  discharge it for up to 768 stripes and for every opening that passes the layout checks.
- `Formal.compress_batch_sound`. The probability form of 14.17 for compress, in block mode:
  `(4·2^36 + 97)·l/|F| + (Q + 38)·2^-128`. As in 14.17 the `λ` step is interactive; the
  per-node statement with `batchPow` is `compress_lambda_closed`.
- `Formal.seq_batch_sound`. The statements of 14.17 for core and shrink on the sequential model
  (13.11), with 39 challenges.
- `Formal.batch_accept_of_count` is the common step: a count `N` of exceptional `λ` and a
  knowledge-sound verifier give `N/|F| + err Q`.

`Formal.compress_fiatShamir_grinding` is unaffected: it is the single-word statement.

### 14.19 One probability statement for the Ziren-side verifier

`Composition/Ziren/Ark/ZirenVerifier.lean`. Sections 14.12 to 14.15 state two facts about
ArkLib's verifier. Here the bound is stated for a verifier whose decision is Ziren's.

**The verifier.** `ZirenVerifier.Accepts h gen P stmt tr` is Ziren's decision on a statement
(a linear claim and a first word) and a transcript of ArkLib's plain WHIR protocol. It holds
when there are a Ziren schedule `sch`, words `w`, roots, a point and batches of claimed values
such that:

- `Single.Shaped`: the schedule has the shape of `P`, and the point has `k + c` coordinates;
- `Single.Binding`: the openings of the schedule show columns of the words `w` and of the first
  word of the statement;
- the claim of the statement is "the equality weight of the point has value
  `powers lambda 0` of the claimed values";
- the transcript is the encoding `Single.enc` of the schedule and the words;
- Ziren's opening equations `Batch h gen sch roots point batches` hold.

`ZirenVerifier.zirenV h gen P` is ArkLib's plain verifier restricted to `Accepts`: it rejects
when `Accepts` fails. `Formal.ziren_verifier_accepts_iff` proves that, with proof-of-work checks
`g`, it accepts a transcript iff every proof-of-work word passes and `Accepts` holds. ArkLib's
verifier does not occur on the right-hand side: by the refinement of 14.13 it accepts whenever
`Accepts` holds.

**The bound.** A restriction of a verifier keeps its knowledge state function
(`ZirenVerifier.restrict_rbr`: only the full-transcript condition mentions the verifier, and a
restriction makes its premise stronger). So ArkLib's Fiat–Shamir theorem with grinding applies
to `zirenV` with the errors of 13.7 (`Formal.ziren_verifier_knowledge_sound`, for any
parameters `P` under the hypotheses of `Formal.whir_fiatShamir_grinding`).

`Formal.ziren_verifier_sound` instantiates it for the pinned schedules with Ziren's domains,
generators and grinding bits: for every prover that makes at most `Q` counted queries in
ArkLib's cached random-oracle model,

`Pr[the prover's statement has no witness ∧ the Fiat–Shamir transform of zirenV with grinding
accepts its proof] ≤ (Q + 37) · 2^-128` for core and shrink, and `(Q + 38) · 2^-128` for
compress.

It has no hypothesis other than a `Hashing` structure over `KoalaBear.Ext5`.

**What the statement is about, and what it is not about.**

1. **The experiment is ArkLib's.** The prover outputs a statement and the prover messages of
   ArkLib's plain protocol with grinding: nonces, two-entry sum-check messages, the words in
   full, the out-of-domain answers and the final message. The challenges and the tested
   proof-of-work words are the answers of ArkLib's random oracle at ArkLib's keys. Ziren's
   proof carries roots and openings, not words, and Ziren derives challenges from a duplex
   sponge (14.14, items 1 to 4). Nothing here relates the two experiments.
2. **Block order.** The out-of-domain points of a level are drawn together. The pinned Ziren
   (`bf38a7e`, since Ziren PR #670) draws them in the same way (16.1). Ziren before PR #670 drew
   them one at a time; for that order see 13.11 and 13.12. The refinement `Single.enc` is
   defined for the block-order specification.
3. **Binding is part of the event.** The event bounded is "Ziren's equations hold and the
   openings show the words of the proof". An accepted opening whose openings do not show those
   words is outside it; by 14.11 that gives a hash collision when the words are committed.
   The probability of a collision is not bounded here.
4. **Ziren's data are existentially quantified.** The Merkle paths, the third sum-check
   coefficients and the roots are not in ArkLib's transcript. `Accepts` asks that some Ziren
   schedule with that encoding satisfies `Batch`.
5. **"No witness"** means that no message whose interleaved codeword agrees with the first word
   on at least `A` positions satisfies the claim (`whirInRel`). The statement, including `λ`
   and the first word, is chosen by the prover: the `λ` step is outside (14.17, 14.18).
6. **"Valid output"** is ArkLib's `OutputJudgement.valid` for the decoder, as in 14.17. For
   Ziren's schedules the terminal mode is `.direct`, where `whirOutRel` holds for every output,
   and with ArkLib's unit decoder, which returns `()` on every accepted run, a valid output is
   acceptance. `Formal.ziren_verifier_accepts_sound` states the bound in that form: the
   probability that the prover's statement has no witness and the Fiat–Shamir transform of the
   Ziren-side verifier with grinding accepts is at most `(Q + 37) · 2^-128` for core and shrink
   and `(Q + 38) · 2^-128` for compress.

## 15. The jagged reduction

### What the verifier does

Sources at the pin: `crates/recursion/circuit/src/recursive_jagged_pcs.rs`
(`reduce_evaluations`, lines 205-452), `jagged_eval.rs` (lines 146-210),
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

6. **The layout from the checks** (`Layout.lean`, `Formal.jagged_layout`,
   `Formal.jagged_verifier_checked`). The premise `geo` of item 5 follows from the checks of
   the recursive verifier on the layout, and the bound of item 5 holds for `ChecksOpening`
   with `geo` replaced by numeric premises on the shape of the proof. See "The layout from the
   checks" below.

### Premises of item 5

* `opened`: the predicate `stacked point value` implies `value = Q̃(point)` for one fixed table
  `Q`. This stands for the soundness of the stacked layer and the WHIR opening and for the
  binding of the commitment. None of these is proved (sections 1-6, 10).
* `geo` (`Geometry`): the prefix sums are Boolean lists of length `n ≤ max(|z_row|, m) + 1`,
  increasing, with heights at most the row cube and the last prefix sum at most `2^m`. The
  theorem takes the bits as Boolean lists. `Inner` states that they are Boolean only for the
  chip path. Item 6 derives `geo` from the checks of `ChecksOpening`. That the heights are the ones fixed by the statement being verified is a
  premise of both items.
* `Transcript` and `Prover.Fair`: the proof is a function of uniform challenges, each
  sum-check message has at most three coefficients and does not depend on the challenge of its
  own round. This is the interactive protocol. Fiat–Shamir is not covered. The coefficient
  count is not part of `RoundEquations`. In the circuit it is fixed by the shape of the proof.
* `wrong`: some claim differs from the evaluation of its column of `Q`. Claims of padding
  columns are zero in `entries`, so the statement covers a `Q` that is not zero on a padding
  column.

### The layout from the checks

Sources at the pin: `recursive_jagged_pcs.rs` lines 295-452 (row counts, padding split, prefix
scan, round ends, final area) and `shard_level_witness.rs` lines 1075-1156
(`lift_jagged_bundle_generic`, the bit rows of the prefix sums).

What the circuit checks, all in the base field `F_p` with `p = 2^31 - 2^24 + 1`:

* **Heights.** Every chip height and every padding height `h` has a decomposition into
  `ρ + 1` Boolean digits with `(h - low) · low = 0`, where `2^ρ` is the row cube. This gives
  `h ≤ 2^ρ` as a number (`Proofs/Heights.lean`, `Heights`).
* **Prefix scan.** The running total starts at zero. Before column `k` it equals the value of
  bit row `k`, then the height of column `k` is added. At the end of each round it equals the
  committed area of the rounds so far, a constant of the program. At the end it equals the
  value of the last bit row (`Proofs/Area.lean`, `Aligned`).
* **Bit rows.** Each row is produced by `num2bits_be` from the running total. Up to 30 bits
  the row is hinted. On the Shrink and Wrap path every bit is asserted Boolean. On the Core,
  Deferred and Compress path the rows of the column starts are asserted Boolean by the
  prefix-sum chip, and the lift asserts only the row of the total. At 31 bits the row is the
  canonical decomposition `num2bits_v2_f`, and longer rows are zero above bit 30
  (`Spec/Opening.lean` `PrefixRows`, `Model/Opening.lean` `bitChecks`, `Digits` for the chip).
* **Starts.** In a row of more than 30 bits the scan asserts that the bits above bit 30 are zero
  and that the product of bits 30 and 29 is zero (`Spec/Opening.lean` `StartBound`,
  `Model/Opening.lean` `startCheck`). Every row, the total included, then has a value below
  `3 · 2^29`. A Boolean row of at most 30 bits is below `2^30` without this check.

What is proved (`Layout.lean`). Let `3 · 2^29 + 2^ρ < p`, which the recursion asserts when it
builds a program. If row `k` has the value `t_k` as a number, then `t_k + h_k < 3 · 2^29 + 2^ρ < p`,
and row `k + 1` has a value below `3 · 2^29` that equals `t_k + h_k` in the field, so it equals
`t_k + h_k` as a number (`val_step`, `walk_exact`). By induction row `k` is the sum of the first
`k` heights, and the heights sum to the committed area when that area is below `p`
(`prefix_exact`). `layout_geometry` concludes `Geometry` for the Boolean lists of the rows, and
`checked_count` the bound of item 5 for `ChecksOpening`, with the false claim stated against the
column evaluations for the heights the opening carries (`columnEval`). No premise concerns the
sum of the heights, and the bit width of the rows is arbitrary.

Numeric premises of `Formal.jagged_verifier_checked`. They concern the shape of the proof,
which is fixed when the recursion program is built, and not the values in it:

| Premise | Meaning | Discharged for |
|---|---|---|
| `dim` | every bit row has `n` bits, and the second sum-check has `2n` rounds | premise; the circuit builds all rows with `bits_per_entry` bits |
| `hbits` | `n ≤ max(ρ, m) + 1`, so the branching program reads every bit | premise; `area_recursion` gives `29 ≤ max(20, 28) + 1` |
| `cube` | `3 · 2^29 + 2^ρ < p` | `cube_core` (`ρ = 22`), `cube_recursion` (`ρ = 20`); the program builder asserts it |
| `area`, `areaP` | the committed area of all rounds is at most `2^m` and below `p` | `area_recursion`: two rounds of `2^27` cells are `2^28` cells, with `m = 28`. The program builder asserts an area below `3 · 2^29` |

The sizes `22`, `20`, `21` (stacking height), `27` and `3 · 2^29` are constants of
`Model/Opening.lean`, and the source check of that model reads them from the pinned
`CORE_MAX_LOG_ROW_COUNT`, `RECURSION_MAX_LOG_ROW_COUNT`, `DEFAULT_LOG_STACKING_HEIGHT`,
`RECURSION_PINS` and `MAX_COMMITTED_CELLS`. The values of `n`, `m` and the stripe counts of a
given program are not extracted. They remain premises.

Limits:

* The heights are those carried by the opening (`o.rounds`). That they are the heights of the
  statement, through the geometry hash of the commitment, is not part of the theorem.
* The program also bounds the cells of the trace rounds without their padding by `2^30`
  (`assert_trace_area_bound` in `core_jagged.rs`). This bound limits the number of lookups of a
  shard. It is not modelled.
* Three coefficients per round message remains a premise (`Prover.Fair`). The circuit has no
  assertion on it. The number of coefficients is the length of the vectors the program reads,
  fixed when the program is built from the shape of a host proof.
* `Formal.jagged_layout_example` shows that the layout checks, the shape premises and the
  prover premises hold together for one round with columns of heights 3 and 1. It does not
  exhibit a challenge on which all of `ChecksOpening` holds.
* The outer circuit (`lift_jagged_bundle_outer`) takes its prefix sums and heights as
  constants of the circuit and is outside this model.

### Not covered

The masked (zero-knowledge) variant with the extra challenge `rho`, and the number of rounds as a
function of the configuration. The bound is stated for `m` and `n` as they occur in the transcript.

## 16. The transcript as an instance of ArkLib's spec, and the sponge premise

`Composition/Ziren/Ark/SpecMoves.lean`, `SpecLayout.lean` and `SpecTranscript.lean`.

### 16.1 The layout and the parameters of the claims are the same

Before this section the node list `Layout.nodes` was written by reading ArkLib's stage
definitions, and the Fiat–Shamir claims of 13.10 and 14.19 were about `whirSpec` at parameters
built from a shape. Three theorems connect them.

A **move** (`SpecLayout.Move`) is one node of the protocol with its sizes: a folding
pre-challenge, message or challenge with its bits; a commitment with its number of rows and
its domain; an out-of-domain block or single point with its number of coordinates, and its
answer; the positions with their count, domain and bits; the seed; the final message with its
number of variables. `Move.entry` maps a move to an ArkLib position (`OraclePos.message`,
`.challenge` or `.oracle` with the type of the value) and, at a challenge, the number of
proof-of-work bits.

- `Formal.whir_spec_moves`. `SpecMoves.moves` reads the position of every node along a path
  of a protocol spec, and the bits at its challenge nodes. For a chained shape on Ziren's
  domains, on **every path** of `whirSpec` the result is `shapeMoves` of the shape in typed
  form, with the bits `whirBits` that `ScheduleBits.checks` uses. This holds for the
  block-order spec `ScheduleBits.W` and for the sequential spec `Seq.W`. The proof unfolds
  `Whir.levelSpec`, `Whir.closeSpec`, the folding loop and the out-of-domain stage, so the
  list is derived from the ArkLib object and not from a reading of it.
- `Formal.whir_layout_of_config`. For every schedule the recursive verifier loads from a
  configuration `cfg` at height `n` (`Loaded`), `Layout.nodes` is the claims, `λ` and
  `cfgMoves cfg n` under `Move.nodes`. `cfgMoves` is computed from the configuration only:
  the shape `shapeOf cfg n` and the proof-of-work widths in the order the verifier reads them.
- `Formal.pinned_layout_agrees`. For `core`, `shrink` and `compress` of
  `Generated/Schedules.lean` (generated by `tools/ark_schedules.py` from the pinned source)
  at their heights: the shape is the one the claims are stated for (`Grind.*.S`);
  `cfgMoves` **is** the move list of the block-order spec with the bits of the claims; and the
  move list of the sequential spec has the same challenges with the same bits in the same
  order and the same prover messages in the same order. Both sides are computed from the
  same generated term and compared by `decide`.

So the sizes, the order and the grinding bits that the numeric bounds are evaluated at are
those of the deployed configurations. The bit order is part of this: ArkLib indexes the
folding rounds of a level from the last, the verifier reads the widths from the first, and a
configuration with the two exchanged fails the comparison (a negative case in
`SpecLayout.lean`).

The pinned Ziren (`bf38a7e`) draws all out-of-domain points of a level before it absorbs their
answers (Ziren PR #670), and the extracted event order `Spec.Ziren.Whir.events` follows it. So
the pinned order is the block order, and the claims at `(Q + 37/37/38) · 2^-128` are claims
for it. The sequential order, a point and its answer in turn, is the order of Ziren before
PR #670. It differs from the pinned order only in the out-of-domain stage;
`pinned_layout_agrees` states that its challenge list and its message list are those of the
pinned order. The claims for that order, `seq_fiatShamir_grinding` (core, shrink) and
`compress_seq_fiatShamir_grinding` (13.11, 13.12), are kept as the analysis of the old order.

### 16.2 The map from the challenger to the spec

The pinned verifier calls `observe` and `sample` on a duplex challenger. The extracted order
of these calls is `Spec.Ziren.Whir.events` (`Formal.whir_event_order`), and
`Formal.whir_transcript` replays it through the duplex. The map to ArkLib's spec has three
steps, each a function in Lean:

| spec move (`Move.entry`) | layout node (`Move.nodes`) | events (`Layout.expand`) | challenger calls (`tokOps`) |
|---|---|---|---|
| fold pre-challenge, `PUnit` | pre-challenge | none | none |
| fold message, `F × F` | message | three field elements absorbed | 15 absorbs |
| fold challenge, `F`, `b` bits | challenge | check of `b` bits, draw | absorb and squeeze if `b > 0`; 5 squeezes |
| commitment, oracle of rows | commitment | root | 8 absorbs |
| OOD point, `κ` coordinates | point | `κ` draws | `5κ` squeezes |
| OOD answer, `F` | answer | one field element absorbed | 5 absorbs |
| positions, `t` indices, `b` bits | positions | check of `b` bits, `t` indices | absorb and squeeze if `b > 0`; `t` squeezes |
| seed, `F` | seed | draw | 5 squeezes |
| final message, `2^c` values | final message | `2^c` field elements absorbed | `5 · 2^c` absorbs |

In front of the moves come the claimed values (absorbed), and `λ`: a check of `batchPow`
bits, a draw, and a discarded sample of five squeezes. They are outside ArkLib's protocol
(13.11, items 3 and 7).

- `Formal.whir_transcript_instance`. For a configuration that agrees with the model
  (16.1): on every path of the block-order spec the typed moves are
  `(cfgMoves cfg n).map Move.entry`, and for every loaded schedule the extracted events with
  values erased are the claims, `λ` and `(cfgMoves cfg n).flatMap Move.toks`. Both are the
  image of **one list**, in order. This is the sense in which the pinned order is an instance
  of the spec: the same messages and challenges, with the same sizes, in the same order.
- `Formal.whir_events_bound`, first part. If `c` is a move with the moves `pre` before it,
  the events of `c` come after the events of the claims, `λ` and all of `pre`. So every prover
  message that the spec places before a challenge is absorbed before that challenge is
  squeezed, and no challenge of the spec is squeezed before the messages it depends on.
  Second part: with five limbs per field element the calls of the replay, with values erased,
  are `tokOps` of the events.
- `Formal.duplex_sample_bound`. In the duplex, the element sampled directly after
  `observe x` is an output of the permutation applied to the state that holds the
  pending values and `x`: no output computed before an observation is returned after it.
  The outputs of a prefix of the calls are a prefix of all outputs, so a challenge does not
  depend on later calls.

Differences between the two sequences that the map does not remove:

1. **Three coefficients.** A fold message of ArkLib has two entries; Ziren absorbs three
   (`Formal.refine_sumcheck_codec` relates them).
2. **Roots.** ArkLib's commitment move is an oracle (or, in the plain protocol, the word in
   full). Ziren absorbs a Merkle root. Binding is 14.11.
3. **Nonces.** ArkLib's `withGrinding` has a nonce and a tested word at every challenge
   node. Ziren absorbs a witness and squeezes a word only where the bits are positive
   (13.11, item 4).
4. **Positions.** One uniform challenge in ArkLib; the low bits of one squeezed base-field
   element per index in Ziren (13.11, item 6).
5. **Claims, `λ` and the discarded sample** are in front of the protocol.
6. **Keys.** ArkLib's oracle is keyed by the statement and the messages so far. The duplex
   state chains every earlier call, including the squeezes.

### 16.3 The premise

ArkLib at the pinned commit has a duplex-sponge Fiat–Shamir development
(`ArkLib/Interactive/FiatShamir/DuplexSponge/`). Its theorem
`Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWithExtractor` proves: if the Fiat–Shamir
transform of a salted verifier is knowledge sound in the random-oracle model with error `ε`,
then the duplex-sponge transform is knowledge sound in the **ideal-permutation** model with
error `ε + (Q + L)² / |U|^C + Q · bias.max + bias.total`.

It is not applied here. Its hypotheses do not hold for the pinned verifier without further
modelling work:

- it needs a `StaticProtocol` and a `StaticCodec` whose challenges are aligned to the rate
  (`ChallengesAligned`); Ziren's layout absorbs and squeezes without padding to the rate, and
  squeezes buffered outputs across challenges;
- its prover messages are encoded in full into sponge units; Ziren absorbs Merkle roots in
  place of words, so the protocol it would apply to is the one with Merkle commitments, for
  which no ArkLib soundness theorem is instantiated here;
- it starts from the salted random-oracle verifier (`prependSaltVerifier`); the claims here
  are for the unsalted one;
- the items of 16.2 (nonces at 0-bit nodes, positions from low bits, `λ` and the discarded
  sample) have no counterpart in its codec;
- it is a statement about an ideal permutation, and Poseidon2 is a fixed public permutation.

What is stated in place of it is a named premise.

`SpecTranscript.SpongeAsOracle VO worldO countsO VS worldS countsS inRel outRel loss`:
for every error function `err`, if the random-oracle verifier `VO` is knowledge sound
(ArkLib's `NARG.Verifier.knowledgeSoundness`) with error `err` for every decoder, then the
verifier `VS` of the sponge world is knowledge sound with error `err Q + loss Q` for every
decoder. `VS`, its oracle world, its proof type, its query count and `loss` are parameters.

- `Formal.ziren_sponge_sound`. For the pinned schedules and every `VS` that satisfies the
  premise against the Fiat–Shamir transform of the Ziren-side verifier with grinding
  (the verifier of 14.19): a prover within the budget `Q` in the sponge world outputs a
  statement without witness and a proof that `VS` accepts with probability at most
  `(Q + 37) · 2^-128 + loss Q` for core and shrink and `(Q + 38) · 2^-128 + loss Q` for
  compress.

Stated plainly:

- The premise is an **assumption**. Nothing in this repository proves it for any sponge
  verifier, and no `VS` is constructed from the extracted circuit. The theorem is the
  bookkeeping that carries the bound across the premise. The premise is satisfiable (a
  verifier satisfies it against itself with loss 0; `Claims/Ark.lean` has the case), which
  says only that it is not contradictory in form.
- For the premise to be about the pinned verifier, `VS` has to be the verifier that runs the
  challenger on the call sequence of 16.2 and decides by Ziren's equations. 16.2 proves the
  properties of that sequence such an argument uses: the order, the binding of each
  challenge by the earlier messages, and the independence from later calls. It does not
  build the argument.
- The loss one expects from ArkLib's theorem has the form
  `(Q + L)² / |U|^C + Q · bias.max + bias.total`, with `|U|^C` the size of the capacity
  (`KoalaBear^8` for the width-16 state with rate 8, about `2^248`), plus the terms for the
  differences of 16.2. No value of `loss` is proved.
- The statement is the block-order one of 14.19, the order of the pinned Ziren, and inherits
  its limits (14.19, items 1 to 6). For the sequential order of Ziren before PR #670 the
  random-oracle claims are those of 13.11.
- That the Poseidon2 permutation behaves as an ideal permutation is a heuristic that no
  proof in this model can remove.
