# From the WHIR opening to the shard verifier

Status: 2027-01-02. This page fixes what each layer of the opening speaks about (section 1) and
proves the algebra between the jagged, stacked and WHIR layers (section 2,
`Composition/Ziren/Soundness/OpeningLink.lean`, claims in `Claims/OpeningLink.lean`). The
statements count challenges in the interactive protocol with uniform challenges, like the other
bounds of `Composition/Ziren/Soundness/`.

`shard_sound` (`docs/shard-verifier.md`) takes the final zerocheck check in the form "the last
claim is the summand at the final point". The summand there is built from the true column
evaluations. The pinned verifier instead recomputes it from the column evaluations that the
prover sends, and checks those with the jagged reduction, the stacked layer and WHIR.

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
  identification, not a theorem.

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

The WHIR bad set `badPcs` is bounded by one premise, `PcsSound ob roots N U Bp`: for every
context of earlier challenges, every stripe point and all stripe values that are not the
evaluations of the committed stripes `U`, the batch opening accepts for at most `Bp` WHIR
challenge vectors. It stands for the binding of the Merkle roots to `U`, the `λ` combination of
the stripes of all roots, the WHIR rounds with their decoding regimes, and the passage from
ArkLib's random-oracle experiment to uniform challenges; none of these is closed in a form that
composes here (`docs/pcs-soundness.md`, 14.11 to 14.19).
