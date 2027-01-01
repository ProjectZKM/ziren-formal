module

public import Composition.Ziren.Soundness.ShardLevel

/-! Claims about the shard verifier above the PCS: LogUp-GKR, the zerocheck and their
composition. The verifier models are written by hand from the pinned sources
(`docs/shard-verifier.md`). -/
open Composition.Ziren.Soundness Finset

namespace Formal
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

open scoped Classical in
/-- A verifier that reads one challenge per step and turns a wrong state into a right one for at
most `e s` challenges at step `s` accepts from a wrong state on at most
`(Σ e s) · |F| ^ (K - 1)` challenge vectors, for every adaptive prover. -/
public theorem rounds_sound {σ M : Type} (P : Protocol F σ M) (prover : List F → M) (σ₀ : σ)
    (K : ℕ) (e : ℕ → ℕ) (accept : σ → Prop) (start : P.wrong σ₀) (inv0 : P.inv 0 σ₀)
    (invStep : ∀ s st m x st', P.inv s st → P.step s st m x = some st' → P.inv (s + 1) st')
    (round : ∀ s < K, ∀ st m, P.inv s st → P.wrong st →
      #{x | ∃ st', P.step s st m x = some st' ∧ ¬ P.wrong st'} ≤ e s)
    (final : ∀ st, P.inv K st → accept st → ¬ P.wrong st) :
    #{r : Fin K → F | ∃ st, P.run prover σ₀ (seq r) K = some st ∧ accept st} ≤
      (∑ s ∈ range K, e s) * Fintype.card F ^ (K - 1) :=
  rounds_count P prover σ₀ K e accept start inv0 invStep round final

open scoped Classical in
/-- If the root layer sent by the prover is not the root of the fraction tree over the leaves,
LogUp-GKR ends with true claims about the leaves on at most `3·K·|F|^(K-1)` of the `|F|^K`
challenge vectors. -/
public theorem gkr_sound (k R : ℕ) (hk : 0 < k) (T L : Table F) (prover : List F → Msg F) (K : ℕ)
    (out : ∃ y : Fin k → Bool, T (ext y) ≠ layer L R 0 (ext y)) :
    #{r : Fin K → F | ∃ st,
      (gkr k R T L).run prover (.init 0 fun _ => 0) (seq r) K = some st ∧ gkrAccept k R L st} ≤
      3 * K * Fintype.card F ^ (K - 1) :=
  gkr_count k R hk T L prover K out

open scoped Classical in
/-- With nonzero root denominators, LogUp-GKR accepts while the root fractions are not the sums of
the leaf fractions, or a leaf denominator vanishes, on at most `3·K·|F|^(K-1)` vectors. -/
public theorem gkr_fractions_sound (k R : ℕ) (hk : 0 < k) (T L : Table F)
    (prover : List F → Msg F) (K : ℕ) (nz : ∀ y : Fin k → Bool, (T (ext y)).2 ≠ 0) :
    #{r : Fin K → F | (∃ st, (gkr k R T L).run prover (.init 0 fun _ => 0) (seq r) K = some st ∧
      gkrAccept k R L st) ∧ ¬ RootFractions k R T L} ≤ 3 * K * Fintype.card F ^ (K - 1) :=
  gkr_fractions k R hk T L prover K nz

open scoped Classical in
/-- If a constraint extension at the GKR point is nonzero or a claimed opening there is wrong, the
zerocheck with its univariate skip accepts on at most `(q + w + 1 + n + 60 + 4·M)·|F|^(M+3)` of the
`|F|^(M+4)` challenge vectors, given a summand of the stated degrees with the true sum. -/
public theorem zerocheck_sound (Z : Zc F)
    (deg60 : ∀ a b l (y : Fin Z.M → Bool), ∃ p : Polynomial F, p.natDegree ≤ 60 ∧
      ∀ X, Z.Ψ a b l X (emb y) = p.eval X)
    (deg4 : ∀ a b l r0 j, j < Z.M → ∀ w, ∃ p : Polynomial F, p.natDegree ≤ 4 ∧
      ∀ t, Z.Ψ a b l r0 (Function.update w j t) = p.eval t)
    (honest : ∀ a b l (p : Polynomial F),
      (∀ X, p.eval X = ∑ y : Fin Z.M → Bool, Z.Ψ a b l X (emb y)) →
      Z.skipSum p = Z.truth a b l)
    (prover : List F → List F)
    (bad : ∃ i, (∃ c, Z.Cz i c ≠ 0) ∨ ∃ k, Z.Vz i k ≠ Z.o i k) :
    #{r : Fin (Z.M + 4) → F | ∃ st, (zerocheck Z).run prover .alpha (seq r) (Z.M + 4) = some st ∧
      zcAccept Z st} ≤
      (Z.q + (Z.w + 1) + Z.n + 60 + 4 * Z.M) * Fintype.card F ^ (Z.M + 3) :=
  zerocheck_count Z deg60 deg4 honest prover bad

open scoped Classical in
/-- A table of `m` variables with a nonzero entry has a zero multilinear extension at most at
`m·|F|^(m-1)` points. -/
public theorem constraint_point (m : ℕ) (f : (ℕ → Bool) → F) (y₀ : Fin m → Bool)
    (ne : f (ext y₀) ≠ 0) : #{ζ : Fin m → F | cubeExt m f (seq ζ) = 0} ≤ m * Fintype.card F ^ (m - 1) :=
  constraint_point_count m f y₀ ne

open scoped Classical in
/-- The final GKR point is made of fixed challenge coordinates: a nonzero leaf-cube table has a zero
extension there for at most `(k + R)·|F|^(K-1)` of the GKR challenge vectors. -/
public theorem gkr_point_sound (k R : ℕ) (hk : 0 < k) (hR : 0 < R) (T L : Table F)
    (prover : List F → Msg F) (K : ℕ) (f : (ℕ → Bool) → F) (x₀ : Fin (k + R) → Bool)
    (ne : f (ext x₀) ≠ 0) :
    #{r : Fin K → F | ∃ a b z, (gkr k R T L).run prover (.init 0 fun _ => 0) (seq r) K =
      some (.done a b z) ∧ cubeExt (k + R) f z = 0} ≤ (k + R) * Fintype.card F ^ (K - 1) :=
  point_count k R hk hR T L prover K f x₀ ne

open scoped Classical in
/-- **Shard soundness above the PCS.** For fixed lookup challenges and all provers, the shard
verifier accepts while the root layer does not give the sums of the leaf fractions or some
constraint fails on some row for at most
`(3·K + k + R)·|F|^(K-1)·|F|^(M+4) + |F|^K·bound·|F|^(M+3)` of the `|F|^(K+M+4)` challenge
vectors. The premises are the reconstruction of the leaves from true openings and the degrees and
true sum of the zerocheck summand. -/
public theorem shard_sound (S : Shard F) (k R K : ℕ) (hk : 0 < k) (hR : 0 < R) (T L : Table F)
    (proverG : List F → Msg F) (opening : (Fin K → F) → Fin S.n → Fin S.w → F)
    (proverZ : (Fin K → F) → List F → List F)
    (recon : ∀ z, S.recon z (S.Vz z) = (cubeExt (k + R) (fun y => (L y).1) z,
      cubeExt (k + R) (fun y => (L y).2) z))
    (deg60 : ∀ z a b l (y : Fin S.M → Bool), ∃ p : Polynomial F, p.natDegree ≤ 60 ∧
      ∀ X, S.Ψ z a b l X (emb y) = p.eval X)
    (deg4 : ∀ z a b l r0 j, j < S.M → ∀ w, ∃ p : Polynomial F, p.natDegree ≤ 4 ∧
      ∀ t, S.Ψ z a b l r0 (Function.update w j t) = p.eval t)
    (honest : ∀ z o a b l (p : Polynomial F),
      (∀ X, p.eval X = ∑ y : Fin S.M → Bool, S.Ψ z a b l X (emb y)) →
      (S.zc k R z o).skipSum p = (S.zc k R z o).truth a b l) :
    #{p : (Fin K → F) × (Fin (S.M + 4) → F) |
      ShardAccept S k R K T L proverG opening proverZ p.1 p.2 ∧
      ¬ (RootFractions k R T L ∧ ∀ i c (x : Fin (k + R) → Bool), S.Ctab i c (ext x) = 0)} ≤
      (3 * K + (k + R)) * Fintype.card F ^ (K - 1) * Fintype.card F ^ (S.M + 4) +
        Fintype.card F ^ K * (S.bound * Fintype.card F ^ (S.M + 3)) :=
  shard_count S k R K hk hR T L proverG opening proverZ recon deg60 deg4 honest

omit [Field F] [DecidableEq F] in
/-- Over a field of KoalaBear^5 elements, if `3·K + k + R` plus the zerocheck bound is at most
`2^20`, the shard bound is less than a `2^-134` fraction of the challenge vectors. -/
public theorem shard_quintic_sound (card : Fintype.card F = 2130706433 ^ 5) (K k R B : ℕ)
    (hK : 0 < K) (M : ℕ) (small : 3 * K + (k + R) + B ≤ 2 ^ 20) :
    ((3 * K + (k + R)) * Fintype.card F ^ (K - 1) * Fintype.card F ^ (M + 4) +
      Fintype.card F ^ K * (B * Fintype.card F ^ (M + 3))) * 2 ^ 134 <
      Fintype.card F ^ (K + (M + 4)) :=
  shard_quintic card K k R B hK M small

end Formal
