# From the WHIR opening to the shard verifier

Status: 2027-01-02. Lean files `Composition/Ziren/Soundness/OpeningLink.lean`,
`Composition/Ziren/Soundness/ShardOpening.lean` and `Composition/Ziren/Soundness/OpeningExample.lean`,
claims in `Claims/OpeningLink.lean`. The statements count challenges in the interactive protocol
with uniform challenges, like the other bounds of `Composition/Ziren/Soundness/`.

`shard_sound` (`docs/shard-verifier.md`) takes the final zerocheck check in the form "the last
claim is the summand at the final point". The summand there is built from the true column
evaluations. The pinned verifier instead recomputes it from the column evaluations that the
prover sends, and checks those with the jagged reduction, the stacked layer and WHIR. This page
fixes what each layer speaks about, proves the algebra between the layers, and states the shard
theorem with the openings chosen by the prover. `shard_sound` itself is not changed.

## 1. What each layer speaks about

All points are lists of field elements, lowest coordinate first, as in `Jagged.lean`. `mle T pt`
is the multilinear extension of the table `T : ℕ → F` at `pt`:
`Σ_(B < 2^|pt|) T B · eq(pt, B)`.

| layer | polynomial or table | point | claimed value | where |
|---|---|---|---|---|
| shard, after LogUp-GKR | column `j` of chip `i` | the last GKR point `z` | `opening i j`, checked by the zerocheck batching (`zcWrong`) | `ShardLevel.lean` |
| shard, final zerocheck check | the summand `Ψ`, recomputed from column evaluations (`rlc_eval`) | the final point: skip challenge `r₀` and round challenges `w` | `fin x i j`, one per chip and column, sent by the prover | `verify_zerocheck_host`, `rlc_eval` (`docs/shard-verifier.md`, step 4.4) |
| committed column tables | `col k r`, column `k` of height `h_k` (the height of its chip) | the row point `row` of the final zerocheck point | `Σ_(r < h_k) rowWeight(row, r) · col k r` | `rowWeight` (`Soundness/Branching.lean`); rows past `h_k` are zero |
| jagged claims | the same columns, listed round by round (preprocessed first, then main) in `entries rs`, each round padded with zero columns | the row point | `y k = entries[k]`; a padding column claims `0` | `Spec/Reduction.lean`, `Spec/Inner.lean` |
| dense table | `Q`, the columns at their prefix sums `t_k`: `Q (t_k + r) = col k r` for `r < h_k` | — | — | `colEval` (`Soundness/Jagged.lean`) |
| jagged reduction | sum-check over the stacked index, then over the boundary bits | the stacked point `outer.point`, `m` coordinates | `expected`, claimed to be `mle Q outer.point` | `Inner`; `jagged_verifier_sound` |
| stacked layer | `Q` cut into `N` stripes of `2^h` entries, stripe `j` at `2^h·j + i` | `outer.point ++ samples`, `samples` of length `h + ⌈log₂ N⌉ - m`; the first `h` coordinates are the stripe point, the rest the batch point | stripe values `b_j`, claimed to be `mle (stripe j) stripePoint` | `Spec/Stack.lean`, `Stacked` |
| WHIR batch opening | the committed stripe words of every root (preprocessed root and main root), combined with powers of `λ` into one word | the stripe point | the `λ`-combination of the `b_j` | `openBatches`, `Spec/Query.lean`, `docs/pcs-soundness.md` 14.13-14.19 |

Notes on the table.

* **Several heights.** A chip's columns all have the chip's height. The jagged layout stores the
  columns of all chips one after the other, so a column of height `h_k` occupies
  `t_k ≤ B < t_(k+1)` of `Q`. The row weight reads the low four row bits with the sixteen
  skip weights at `r₀` and the other bits with the equality weight of the round challenges
  (`rowWeight`).
* **The stacked check.** `Stacked` multiplies the claim by `Π (1 - e)` over the samples that
  fall into the stripe point (`extra`, the first `h - m` samples). Samples that fall into the
  batch point are not multiplied. For a soundness argument the split does not matter: both
  sides of the check have degree at most one in each sample.
* **Preprocessed and main commitments.** `Grouped` (`Spec/Opening.lean`) fixes the number of
  stripes of each round. `batches` is one list per root; `batches.flatten` lists the stripes of
  all roots in order, which is the order of the stripes in the dense table.
* **Several commitments in the first WHIR round.** Ziren's first oracle is several roots. The
  stripes of all roots are combined with powers of `λ` before the first fold
  (`docs/pcs-soundness.md` 14.2, 14.13). ArkLib's protocol starts from one word.
* **Which verifier.** `ShardLevel.lean` is a hand model of the host shard verifier
  (`crates/pcs/src/shard_level/verifier.rs`). `Inner` and `Stacked` are the equations that the
  recursive verifier is proved to check. Using them for the host verifier's openings is an
  identification, not a theorem (section 5).

## 2. The algebra link

`Composition/Ziren/Soundness/OpeningLink.lean`, Mathlib only.

* `mle_append`: `mle T (a ++ b) = Σ_(j < 2^|b|) eq(b, j) · mle (block j of T) a`, where block
  `j` is the entries `2^|a|·j + i`.
* `stacked_dense` (claim `Formal.stacked_identity`): if `Stacked` holds and the stripe values
  are the evaluations of the committed stripes (`batches.flatten = stripeValues N U stripePoint`),
  then
  `mle (dense h N U) (outer.point ++ samples) = expected · Π (1 - extra)`. This is the identity
  that `Formal.stacked_sound` took as the hypothesis `truth`; here it follows from a definition
  of the stacked polynomial.
* `stacked_extra_count` (claim `Formal.stacked_extra_sound`): if `expected ≠ mle T outer.point`,
  the identity holds for at most `k · |F|^(k-1)` of the `|F|^k` sample vectors, for any number
  of extra samples. The proof
  compares the two sides as functions of the samples: both have degree at most one in each
  sample, and they differ at the zero vector.
* `stacked_opened`: from the two, `Inner` with the stacked check and correct stripe values gives
  `Inner` with the exact predicate `expected = mle Q outer.point`, or the samples are in the
  stacked bad set.
* `opening_link` (claim `Formal.opening_link`): the three bad sets are explicit Finsets,
  `badJagged`, `badStack` and `badPcs`. If `Inner` holds with `Stacked` and the WHIR predicate
  at the challenges `(c, e, wc)`, and `c ∉ badJagged`, `e ∉ badStack`, `wc ∉ badPcs`, then every
  column claim is the evaluation of its column of the dense table of the committed stripes.
  `column_of_stacks` (claim `Formal.column_stacks`) turns that into the evaluation of the
  committed column table.
* `badJagged_count` (claim `Formal.jagged_bad_sound`):
  `#badJagged · |F| ≤ (κ + 2m + 4n) · |F|^(κ+m+2n)`, by `inner_count` with the exact predicate. Its premises are those of `jagged_verifier_sound` without `opened`:
  the layout `Geometry`, the prover transcript and three-coefficient messages.
* `opening_count` (claim `Formal.opening_count`): the union bound over the three sets.

The WHIR bad set `badPcs` is bounded by the premise `PcsSound` (section 4).

## 3. The shard statement

`Composition/Ziren/Soundness/ShardOpening.lean`.

* `ShardAcceptOpen`: the checks of `ShardAccept`, with the final check replaced by
  `last claim = Φ(fin x)` at the final point, where `fin x` are the prover's column evaluations,
  and an opening check `Opens x o r₀ w` with further challenges `o`.
* `shard_open_accept` (claim `Formal.shard_open_accept`): with the premise
  `summand: Φ(Vat r₀ w) = Ψ(r₀, w)`, where `Vat` are the true evaluations, and the premise
  `sound`: outside a bad set `Bad x r₀ w`, `Opens` implies `fin x = Vat r₀ w`, an accepting run
  outside the bad set is an accepting run of `ShardAccept`. So `shard_sound` applies to it.
* `shard_open_count` (claim `Formal.shard_open_sound`): the verifier with openings accepts
  while the root fractions are wrong or a constraint fails for at most

  `shard_bound · |Ω| + |F|^(K+M+4) · B`

  challenge vectors, where `shard_bound` is the bound of `shard_sound`, with
  `(3K + k + R)·|F|^(K-1)·|F|^(M+4)` for LogUp-GKR and `|F|^K·bound·|F|^(M+3)` for the
  zerocheck, and `B` bounds the bad set at every final point.
* `openingBad_card`: the bad set at one final point is `badJagged ∪ badStack ∪ badPcs`, and its
  size is at most `openingBound`.
* `shard_pcs_count` (claim `Formal.shard_pcs_sound`): the instance where `Opens` is `Inner`
  with `Stacked` and the WHIR batch opening, the claims of the jagged reduction are the
  prover's openings (`claims`, `idx`), and `Vat` is the evaluation of the committed column
  tables. The bad set at a final point is `badJagged ∪ badStack ∪ badPcs`, of size at most

  `openingBound = (κ + 2m + 4n)·|F|^(κ+m+2n-1)·|F|^k·|W| + |F|^(κ+m+2n)·k·|F|^(k-1)·|W| + |F|^(κ+m+2n)·|F|^k·Bp`.

  As fractions of the challenges: LogUp-GKR `(3K + k + R)/|F|`, zerocheck `bound/|F|`, jagged
  `(κ + 2m + 4n)/|F|`, stacked `k/|F|`, WHIR `Bp/|W|`.

## 4. The premises that stay, one per open part

* **`PcsSound ob roots N U Bp`** (WHIR). For every context of earlier challenges, every stripe
  point and all stripe values that are not the evaluations of the committed stripes `U`, the
  WHIR batch opening accepts for at most `Bp` of the WHIR challenge vectors. This one premise
  stands for four parts, none of which is closed in a form that composes here:
  1. binding of the Merkle roots to the stripes `U` (14.11: binding or a collision, with no
     adaptive bound);
  2. the several-commitment first round, the `λ` combination of the stripes of all roots
     (14.7, 14.17, 14.18 bound the exceptional `λ`; the refinement of 14.13 is not composed
     with them);
  3. the WHIR rounds with unique decoding for the first word and Johnson-regime list sizes
     for the later ones (13.5, 14.17);
  4. the experiment. ArkLib's bounds for the core, compress and shrink settings, of the form
     `(Q + c)·2^-128` in the block order of the out-of-domain samples (14.19), are
     probabilities in ArkLib's cached random-oracle experiment for ArkLib's verifier, under the
     sponge premise `SpongeAsOracle` (16.3). `PcsSound` is a count of uniform WHIR challenges
     for Ziren's equations. No theorem relates the two (14.19, items 1 to 6).
  The wrap settings and the zero-knowledge variant have no WHIR bound at all.
* **`summand`** (constraint extraction, not PCS). `Φ` of the true column evaluations at the
  final point is the zerocheck summand there. This is the step from the chips' `eval` under
  the folder to the summand of `shard_sound`, and is not proved.
* **`claims`, `idx`** (layout of the openings). The column claims of the jagged reduction are the
  prover's openings in a fixed layout. `InputsMatch` (`Spec/Opening.lean`) states this for the
  recursive verifier; the link for the host verifier is not proved.
* **`geo`** (layout of the prefix sums). As in `jagged_verifier_sound`. On main,
  `jagged_layout` derives it from the layout checks of the recursive verifier.
* **`layout`** (the dense table holds the committed columns, `Stacks`). The committed stripes
  `U` are the columns of the trace at their prefix sums. This is how the prover builds its
  commitment; a prover that commits other stripes proves statements about those, and `layout`
  says which tables the conclusion is about.
* **`tr`, `fair`, `shape`**: the interactive protocol with uniform challenges and the shape of
  the proof, as in `jagged_verifier_sound`.

## 5. Not covered

Fiat–Shamir for the whole shard: each bound counts uniform challenges. The zero-knowledge
variant (masks and the extra challenge of the jagged reduction). The Keccak layers. That the
host verifier checks the equations `Inner` and `Stacked` of the recursive verifier. The
numeric value of `Bp` for Ziren's equations.

## 6. Example

`Formal.shard_pcs_example` (`OpeningExample.lean`): all premises of `shard_pcs_sound` hold
together over KoalaBear, for every LogUp-GKR and zerocheck prover, for a shard with one chip of
one constraint and one column, no zerocheck rounds after the skip, one jagged column of height
one with prefix sums `0, 1`, one stripe of two entries holding the committed column `1`, no
stacked samples, and the WHIR predicate that accepts exactly the true stripe values, so that
`Bp = 0`. The claimed opening is `1`. An `example` in the same file passes these premises to
`shard_pcs_count`. The constraint and the summand are zero, so the example shows that the
premises are not contradictory and nothing about constraints. It does not exhibit a challenge
on which the verifier accepts.
