# The shard verifier above the PCS

This page lists the steps of the pinned shard verifier between the trace commitments and the opening
of the committed columns. It then states what is proved about them: LogUp-GKR, the zerocheck and
their composition. It also states what is still assumed.

All source references are to Ziren
[bf38a7e3](https://github.com/ProjectZKM/Ziren/tree/bf38a7e3c4427674ecac294372bd715228900a91), file
[`crates/pcs/src/shard_level/verifier.rs`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/pcs/src/shard_level/verifier.rs)
unless another file is named. `n` is `max_log_row_count`, 22 in
[production](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/pcs/src/shard_level/verifier.rs#L147-L164).

## The steps

`verify_shard` ([L200-L599](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/pcs/src/shard_level/verifier.rs#L200-L599))
runs the following steps on one challenger.

1. **Prologue** ([L295-L339](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/pcs/src/shard_level/verifier.rs#L295-L339)).
   Observe the global digest `h_star` if there is one, the public values, the commitments of the
   preceding rounds and the main commitment. Then observe the number of chips and, for every chip,
   its height and name. Shape checks follow: the degree bits of each chip are the bits of its
   observed height.
2. **LogUp-GKR** (`verify_logup_gkr_host`,
   [L2349-L2569](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/pcs/src/shard_level/verifier.rs#L2349-L2569)).
   1. Check the grinding witness. Sample `α` and the `⌈log₂(widest lookup + 1)⌉` coordinates of the
      seed of `β`. `β` is the equality table of the seed.
   2. The output has `2^k` numerators and denominators, two for each lookup column. Reject a zero
      denominator. Require the local-scope fractions to sum to minus the public-values digest and
      return the sum of the global-scope fractions. Observe the output.
   3. Sample a point of `k` coordinates. The claims are the multilinear extensions of the output
      numerators and denominators at that point.
   4. For each of the `n - 1` rounds `i`: sample `λ`. Require the sum-check claim to be
      `λ·N + D`. Run the sum-check
      (`verify_sumcheck_host`, [L2227-L2345](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/pcs/src/shard_level/verifier.rs#L2227-L2345))
      over `k + i` variables with messages of four coefficients. Each message must sum to the claim
      over `{0, 1}`. A challenge is sampled after each message. Then receive `n₀, n₁, d₀, d₁` and require
      the final value to be `eq(point, z)·(λ·(n₀d₁ + n₁d₀) + d₀d₁)`. Observe them, sample a line
      challenge `t`, insert it into the sum-check point and continue with `n₀ + (n₁ - n₀)t` and
      `d₀ + (d₁ - d₀)t`.
   5. The last point has `k - 1 + n` coordinates: the interaction coordinates and the `n` row
      coordinates. `reconstruct_logup_leaves`
      ([L2572-L2725](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/pcs/src/shard_level/verifier.rs#L2572-L2725))
      evaluates every lookup of every chip on the claimed column evaluations at the row coordinates.
      It masks the rows past the chip's height, pads the interaction axis with `0/1` and evaluates at
      the interaction coordinates. The two results must equal the last claims. The column evaluations
      are observed.
3. **Keccak layers** (`verify_keccak_layers`). Modelled in
   [`Composition/Ziren/KeccakLayers`](../Composition/Ziren/KeccakLayers/Verifier.lean), with the
   slot that the zerocheck adds for them. See the
   [Keccak rounds](../Projects/Ziren/ZkmCoreMachine/Hash/README.md#keccak-rounds).
4. **Zerocheck** (`verify_zerocheck_host`,
   [L1654-L1839](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/pcs/src/shard_level/verifier.rs#L1654-L1839)).
   1. Sample `α` (the constraint folding challenge), `β` (the batching challenge of the openings)
      and `λ` (the chip challenge). On a zk shard, sample a mask challenge. Only plain shards are modelled.
   2. The claimed sum must be the `λ`-combination over the chips of
      `Σ_k β^(k+1)·o_k`, where `o` are the column evaluations at the GKR row point that step 2.5
      used ([L1764-L1808](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/pcs/src/shard_level/verifier.rs#L1764-L1808)).
   3. The sum-check (`verify_zerocheck_skip_sumcheck_host`,
      [L2090-L2167](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/pcs/src/shard_level/verifier.rs#L2090-L2167))
      starts with the univariate skip. This message has 61 coefficients, and its sum over the
      subgroup of sixteen elements must be the claim. Then `r₀` is sampled and `n - 4` rounds with
      five coefficients follow. The reduced point is the reversed round challenges followed by
      `r₀` four times.
   4. The final value must equal `rlc_eval`
      ([L1925-L2050](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/pcs/src/shard_level/verifier.rs#L1925-L2050)).
      For each chip this is `eq#(z_gkr, (r₀, z_hi))·(C + Σ_k β^(k+1)·v_k)`. Here `C` is the chip's
      constraints evaluated on the openings `v` at the reduced point and folded with `α` by the
      [folder](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/pcs/src/shard_level/constraint_folder.rs#L85)
      (`acc·α + constraint`), minus the padded-row adjustment times the padded-row indicator.
      The chips are combined with `λ` in the same order.
5. **Openings** (`verify_jagged_pcs_host`,
   [L577-L594](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/pcs/src/shard_level/verifier.rs#L577-L594)).
   The jagged reduction and WHIR check the column evaluations at the zerocheck point. The call also
   receives the GKR evaluations.

With `n = 22` LogUp-GKR has `R = 21` layers below the output and reads
`K = k + Σ_{i<21} (k + i + 2) = 22k + 252` challenges after the seed. The zerocheck reads three
challenges, `r₀` and 18 round challenges.

## The models

The models are written by hand from the steps above. They are not extracted.

- [`Rounds.lean`](../Composition/Ziren/Soundness/Rounds.lean): a verifier that reads one challenge per
  step is a partial state machine. The prover's message at step `s` is any function of the first `s`
  challenges. `rounds_count` is round-by-round soundness. If every step leaves a wrong state wrong
  except for `e s` challenges, a run from a wrong state accepts on at most
  `(Σ e s)·|F|^(K-1)` of the `|F|^K` vectors.
- [`Mle.lean`](../Composition/Ziren/Soundness/Mle.lean): multilinear extensions and the partial sums
  of a sum-check. The honest round message of a summand of degree `d` in each coordinate is a
  polynomial of degree `d` (`psum_poly`). A wrong claim survives one round for at most `d`
  challenges (`round_card`).
- [`Gkr.lean`](../Composition/Ziren/Soundness/Gkr.lean): the fraction tree and steps 2.3 and 2.4.
  The tree pairs entries along the first coordinate, and the sum-check binds coordinates in
  increasing order. The pinned verifier inserts the line challenge at coordinate `k - 1` and binds
  from the last coordinate. Both are fixed relabellings of the coordinates of each layer. The final
  check of step 2.5 is modelled as "the claims are the extensions of the leaf tables at the point".
- [`Zerocheck.lean`](../Composition/Ziren/Soundness/Zerocheck.lean): steps 4.1 to 4.4 for a plain
  shard. Constraint `c` of chip `i` carries `α^c` and chip `i` carries `λ^i`. This relabels the
  folder's order `α^(q-1-c)` and `λ^(n-1-i)`. The subgroup sum is `Σ_{b<16} g(ω^b)`, as in
  `Spec.Ziren.SkipSumcheck`. The host computes `16·Σ_j c_{16j}`, which is the same value for a
  primitive sixteenth root `ω`. That equality is not proved here.
- [`ShardLevel.lean`](../Composition/Ziren/Soundness/ShardLevel.lean): LogUp-GKR followed by the
  zerocheck at the final GKR point.

## What is proved

[Claims](../Claims/ShardLevel.lean), all for every adaptive prover and uniform challenges:

- `gkr_sound`: a root layer that is not the root of the fraction tree over the leaves ends in true
  claims about the leaves on at most `3·K·|F|^(K-1)` of the `|F|^K` challenge vectors. Each step loses
  at most 3 challenges: 1 for a point coordinate, for `λ` and for the line, and 3 for a sum-check
  round of degree three.
- `gkr_fractions_sound`: with nonzero root denominators, which step 2.2 checks, the verifier accepts
  on at most that many vectors unless `RootFractions` holds. Every root fraction is then the sum of
  the leaf fractions below it, the total of the root fractions is the sum of all leaf fractions, and
  no leaf denominator vanishes. This is the conclusion that the
  [lookup balance](lookup-balance.md) results take about the sum of the row fractions.
- `zerocheck_sound`: suppose the extension of some constraint table at the GKR point is nonzero, or
  some claimed opening there is wrong. Then the zerocheck accepts on at most
  `(q + w + 1 + n_c + 60 + 4M)·|F|^(M+3)` of the `|F|^(M+4)` vectors, for `n_c` chips, `q`
  constraints and `w` columns per chip and `M = n - 4`. The steps lose `q` for `α`, `w + 1` for `β`,
  `n_c` for `λ`, 60 for the skip and 4 per round.
- `constraint_point`: a table with a nonzero entry has a zero extension at most at
  `m·|F|^(m-1)` of the points.
- `gkr_point_sound`: the final GKR point consists of the last `k + R` challenges of the run. A
  nonzero table of the leaf cube therefore vanishes there for at most `(k + R)·|F|^(K-1)` vectors.
- `shard_sound`: for fixed lookup challenges, the shard verifier accepts while `RootFractions`
  fails or some constraint fails on some row for at most
  `(3K + k + R + q + w + 1 + n_c + 60 + 4M)·|F|^(K+M+3)` of the `|F|^(K+M+4)` vectors. The
  probability is at most

  ```text
  (3K + k + R + q + w + 1 + n_c + 60 + 4M) / |F|.
  ```

  The proof separates three cases. If the root layer is wrong, either LogUp-GKR fails
  (`gkr_sound`) or its last claims are false. The reconstructed leaf values then differ from those of
  the true openings, so some opening is wrong and the zerocheck rejects. If a constraint fails on a
  row, either its extension vanishes at the final GKR point (`gkr_point_sound`) or the zerocheck
  rejects.
- `shard_quintic_sound`: over the KoalaBear quintic extension, if
  `3K + k + R + q + w + 1 + n_c + 60 + 4M ≤ 2^20` the bound is less than `2^-134`. With `n = 22`,
  `k ≤ 16`, `q, w ≤ 2^16` and `n_c ≤ 2^10` the sum is below `2^18`.

## What remains assumed

- **The leaves.** The leaf tables are the row fractions of step 2.5, masked and padded. The premise
  `recon` of `shard_sound` says that the verifier's reconstruction from the true column evaluations
  gives the extensions of the leaf tables at the point. This holds because the lookup expressions
  are affine in the columns, but that is not proved here. The leaf layout and the mask of the
  padded rows are not modelled.
- **The zerocheck summand.** The function that the zerocheck sums over is a premise: degree 60 in
  the skip variable, degree 4 in each other coordinate, and sum equal to the true value
  `Σ_i λ^i·(Σ_c α^c·Cz i c + Σ_k β^(k+1)·Vz i k)` (`honest`). The constraint extensions `Cz` are
  the multilinear extensions of the constraint tables. The summand, the univariate skip
  interpolation (`eq#` and the Lagrange weights) and the padded-row adjustment are not derived
  from the chips.
- **The openings and the constraint extraction.** The final zerocheck check is modelled as "the last
  claim is the summand at the final point". In the pinned verifier the last claim is compared with
  `rlc_eval` computed from the openings at that point. The step from that check to this form needs
  the soundness of the jagged reduction and WHIR for these openings, and the fact that the chips'
  `eval` under the folder computes the constraint polynomials. The jagged reduction is treated
  separately. WHIR soundness is not proved (`docs/pcs-soundness.md`).
- **The challenges.** The bounds count challenge vectors in the interactive protocol. Fiat–Shamir,
  the grinding witness and the transcript order of the prologue are not modelled. The lookup
  challenges `α`, `β` are fixed in these theorems. [`balance_sound`](../Claims/Balance.lean) counts over
  them separately.
- **Not covered.** The zk masks, the public-values digest, the global sum across
  shards and the recursive verifier's form of these steps. The Keccak layers and their slot are in
  [`Composition/Ziren/KeccakLayers`](../Composition/Ziren/KeccakLayers/Binding.lean); their
  composition with LogUp-GKR and the zerocheck of this page is not done.
