# From the WHIR opening to the shard verifier

Status: 2027-01-02. This page fixes what each layer of the opening speaks about. The proofs that
connect the layers follow in later sections.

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

