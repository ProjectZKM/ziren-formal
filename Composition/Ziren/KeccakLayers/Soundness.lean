import Composition.Ziren.KeccakLayers.Verifier
import Composition.Ziren.KeccakLayers.BadSet

/-! # Soundness of the layered Keccak verifier

For every committed table `C` of state bits and flags, every LogUp point `ζ`, all output
limbs `out` at `ζ` and every adaptive prover, the verifier of `Verifier.lean` reaches an
accepting state from a false first claim on at most `20114 · |F| ^ 228` of the `|F| ^ 229`
challenge vectors (`layers_count`). The steps lose 99 for the first `γ`, `deg + 1` for each
sum-check round of a layer of degree `deg` (5, 4 and 6 for chi, theta and parity, 1080 in
all), and `n - 1` for the `γ` after a layer with `n` values, except after the last one
(18935 in all).

`layers_bad` names the bad set: the challenge vectors on which some step turns a false claim
into a true one. It has at most that many elements, and off it an accepting run starts from
a true claim (`layers_sound`). -/
namespace Composition.Ziren.KeccakLayers
open Composition.Ziren.Soundness Ziren.Hash.Layers Finset Polynomial

variable {F : Type} [Field F]

/-! ## Degrees -/

/-- `f` is a polynomial of degree at most `d`. -/
def PolyIn (d : ℕ) (f : F → F) : Prop := ∃ p : F[X], p.natDegree ≤ d ∧ ∀ t, f t = p.eval t

theorem PolyIn.mono {d e : ℕ} {f : F → F} (h : PolyIn d f) (le : d ≤ e) : PolyIn e f := by
  obtain ⟨p, hp, hf⟩ := h; exact ⟨p, hp.trans le, hf⟩

theorem polyIn_const (c : F) : PolyIn 0 fun _ => c := ⟨C c, by simp, fun _ => by simp⟩

theorem PolyIn.add {d : ℕ} {f g : F → F} (hf : PolyIn d f) (hg : PolyIn d g) :
    PolyIn d fun t => f t + g t := by
  obtain ⟨p, hp, ep⟩ := hf; obtain ⟨q, hq, eq⟩ := hg
  exact ⟨p + q, (natDegree_add_le _ _).trans (max_le hp hq), fun t => by simp [ep, eq]⟩

theorem PolyIn.sub {d : ℕ} {f g : F → F} (hf : PolyIn d f) (hg : PolyIn d g) :
    PolyIn d fun t => f t - g t := by
  obtain ⟨p, hp, ep⟩ := hf; obtain ⟨q, hq, eq⟩ := hg
  exact ⟨p - q, (natDegree_sub_le _ _).trans (max_le hp hq), fun t => by simp [ep, eq]⟩

theorem PolyIn.mul {d e : ℕ} {f g : F → F} (hf : PolyIn d f) (hg : PolyIn e g) :
    PolyIn (d + e) fun t => f t * g t := by
  obtain ⟨p, hp, ep⟩ := hf; obtain ⟨q, hq, eq⟩ := hg
  exact ⟨p * q, natDegree_mul_le.trans (by omega), fun t => by simp [ep, eq]⟩

theorem PolyIn.xor {d e : ℕ} {f g : F → F} (hf : PolyIn d f) (hg : PolyIn e g) :
    PolyIn (d + e) fun t => xor (f t) (g t) := by
  unfold Ziren.Hash.Layers.xor
  exact ((hf.mono (by omega)).add (hg.mono (by omega))).sub
    (((polyIn_const 2).mul (hf.mul hg)).mono (by omega))

theorem polyIn_sum {d : ℕ} (s : Finset ℕ) (f : ℕ → F → F) (h : ∀ o ∈ s, PolyIn d (f o)) :
    PolyIn d fun t => ∑ o ∈ s, f o t := by
  induction s using Finset.induction_on with
  | empty => exact (polyIn_const 0).mono (by omega) |>.imp fun p hp => ⟨hp.1, by simpa using hp.2⟩
  | insert a s ha ih =>
    have := (h a (mem_insert_self a s)).add (ih fun o ho => h o (mem_insert_of_mem ho))
    simpa [sum_insert ha] using this

theorem polyIn_foldl (u : F → ℕ → F) (hu : ∀ i, PolyIn 1 fun t => u t i) (l : List ℕ) :
    ∀ a : F → F, PolyIn 1 a → PolyIn 1 fun t => l.foldl (fun acc i => acc + u t (1600 + i)) (a t) := by
  induction l with
  | nil => intro a ha; simpa using ha
  | cons i l ih =>
    intro a ha
    simpa using ih (fun t => a t + u t (1600 + i)) (ha.add (hu _))

/-- Each output of a layer has the layer's degree in its inputs. -/
theorem layer_deg (L : Layer) (u : F → ℕ → F) (hu : ∀ i, PolyIn 1 fun t => u t i) (o : ℕ) :
    PolyIn L.degree fun t => layerOut L (u t) o := by
  cases L with
  | chi t =>
    simp only [Layer.degree]
    by_cases h1 : o < 1600
    · have b : ∀ x, PolyIn 1 fun t' => u t' (piRhoSource (bit (x % 5) (o / 320) (o % 64))) :=
        fun x => hu _
      have v := (b (o / 64 % 5)).xor ((((polyIn_const 1).mono (Nat.zero_le 1)).sub (b (o / 64 % 5 + 1))).mul
        (b (o / 64 % 5 + 2)))
      by_cases h2 : o / 64 % 5 = 0 ∧ o / 320 = 0
      · have io : PolyIn 1 fun t' => iotaSum t (o % 64) (u t') :=
          polyIn_foldl u hu _ _ ((polyIn_const 0).mono (e := 1) (by norm_num))
        simp only [layerOut, h1, ite_true, if_pos h2]
        exact (v.xor io).mono (e := 4) (by norm_num)
      · simp only [layerOut, h1, ite_true, if_neg h2]
        exact v.mono (e := 4) (by norm_num)
    · simpa [layerOut, h1] using (hu o).mono (by omega)
  | theta t =>
    simp only [Layer.degree]
    by_cases h1 : o < 1600
    · simpa [layerOut, h1] using (hu _).xor ((hu _).xor (hu _))
    · simpa [layerOut, h1] using (hu _).mono (by omega)
  | parity t =>
    simp only [Layer.degree]
    by_cases h1 : o < 1600
    · simpa [layerOut, h1] using (hu o).mono (by omega)
    · by_cases h2 : o < 1920
      · simpa [layerOut, h1, h2, List.range', List.foldl] using
          ((((hu _).xor (hu _)).xor (hu _)).xor (hu _)).xor (hu _)
      · simpa [layerOut, h1, h2] using (hu _).mono (by omega)

/-- The summand of layer `k` has degree `deg + 1` in each sum-check coordinate. -/
theorem G_deg (C : (ℕ → Bool) → ℕ → F) (k : ℕ) (s : F) (p w : ℕ → F) {j : ℕ} (hj : j < 18)
    (z : ℕ → F) : PolyIn ((layers k).degree + 1) fun t => G C k s p w (Function.update z j t) := by
  have e : PolyIn 1 fun t => eqF 18 p (Function.update z j t) :=
    affine_poly _ fun t => by rw [eqF_update hj]
  have inp : ∀ i, PolyIn 1 fun t => hat C (k + 1) i (Function.update z j t) := fun i =>
    affine_poly _ fun t => by simp only [hat]; rw [cubeExt_update hj]
  have out := polyIn_sum (d := (layers k).degree) (range (layers k).numOutputs)
    (fun o t => w o * layerOut (layers k) (fun i => hat C (k + 1) i (Function.update z j t)) o)
    fun o _ => ((polyIn_const (w o)).mul (layer_deg (layers k) _ inp o)).mono (by omega)
  have := ((polyIn_const s).mul e).mul out
  simp only [G, wsum]
  exact this.mono (by omega)

/-! ## Honest sums -/

theorem tab_succ (C : (ℕ → Bool) → ℕ → F) {k : ℕ} (hk : k < 12) (y : ℕ → Bool) :
    tab C k y = layerOut (layers k) (tab C (k + 1) y) := by
  simp only [tab]
  rw [show 12 - k = (11 - k) + 1 by omega, above, show 11 - (11 - k) = k by omega,
    show 12 - (k + 1) = 11 - k by omega]

/-- The summand of layer `k` sums to the claim about the outputs of layer `k`. -/
theorem G_sum (C : (ℕ → Bool) → ℕ → F) {k : ℕ} (hk : k < 12) (s : F) (p w a : ℕ → F) :
    psum 18 (G C k s p w) 0 a = s * wsum (layers k).numOutputs w fun o => hat C k o p := by
  rw [psum_zero]
  have e : ∀ y : Fin 18 → Bool, G C k s p w (emb y) =
      s * (eqF 18 (emb y) p * wsum (layers k).numOutputs w (tab C k (ext y))) := by
    intro y
    simp only [G, hat, cubeExt_emb, ← tab_succ C hk, eqF_comm 18 p]
    ring
  rw [Finset.sum_congr rfl fun y _ => e y, ← mul_sum]
  congr 1
  simp only [wsum, hat, cubeExt, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun o _ => sum_congr rfl fun y _ => by ring

theorem G_trunc (C : (ℕ → Bool) → ℕ → F) (k : ℕ) (s : F) (p w a : ℕ → F) :
    G C k s p w (trunc 18 a) = G C k s p w a := by
  have h : ∀ i < 18, trunc 18 a i = a i := fun i hi => by simp [trunc, hi]
  simp only [G, hat, eqF_congr h, cubeExt_congr _ h]

/-! ## Counting lemmas -/

section Count
variable [Fintype F] [DecidableEq F]

open scoped Classical in
/-- A polynomial with a nonzero coefficient among its first `q` vanishes at most `q - 1`
times. -/
theorem coeff_card' {q : ℕ} (f : ℕ → F) {c : ℕ} (hc : c < q) (ne : f c ≠ 0) :
    #{x | ∑ i ∈ range q, f i * x ^ i = 0} ≤ q - 1 := by
  let p : F[X] := ∑ i ∈ range q, C (f i) * X ^ i
  have ev : ∀ x, p.eval x = ∑ i ∈ range q, f i * x ^ i := fun x => by simp [p, eval_finset_sum]
  have hp : p ≠ 0 := by
    intro e
    have := congrArg (fun p : F[X] => p.coeff c) e
    simp only [p, finset_sum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [sum_eq_single c (fun b _ hb => if_neg (fun h => hb h.symm)) (by simp [hc])] at this
    exact ne (by simpa using this)
  calc _ = #{x | p.eval x = 0} := by simp only [ev]
    _ ≤ p.natDegree := card_roots_le hp
    _ ≤ q - 1 := natDegree_sum_le_of_forall_le _ _ fun i hi =>
        (natDegree_C_mul_X_pow_le _ _).trans (by simp at hi; omega)

end Count

/-! ## The steps -/

/-- The bound of step `s`. -/
def kBound (s : ℕ) : ℕ :=
  if s = 0 then 99
  else if (s - 1) % 19 < 18 then (layers ((s - 1) / 19)).degree + 1
  else if (s - 1) / 19 + 1 < 12 then (layers ((s - 1) / 19)).numInputs - 1
  else 0

set_option maxRecDepth 100000 in
theorem kBound_sum : ∑ s ∈ range 229, kBound s = 20114 := by rfl

theorem wsum_first (x : F) (f : ℕ → F) :
    wsum 1606 (firstWeight x) f = ∑ j ∈ range 100, x ^ j * limb f j := by
  have blocks : ∀ m, ∑ i ∈ range (16 * m), firstWeight x i * f i =
      ∑ j ∈ range m, ∑ b ∈ range 16, firstWeight x (16 * j + b) * f (16 * j + b) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 16 * (m + 1) = 16 * m + 16 by ring, sum_range_add, ih,
        sum_range_succ (fun j => ∑ b ∈ range 16, firstWeight x (16 * j + b) * f (16 * j + b)) m]
  rw [wsum, show 1606 = 16 * 100 + 6 by rfl, sum_range_add, blocks]
  have tail : ∑ i ∈ range 6, firstWeight x (16 * 100 + i) * f (16 * 100 + i) = 0 :=
    sum_eq_zero fun i hi => by simp [firstWeight]
  rw [tail, add_zero]
  refine sum_congr rfl fun j hj => ?_
  simp only [mem_range] at hj
  rw [limb, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  simp only [mem_range] at hb
  simp only [firstWeight, show 16 * j + b < 1600 by omega, if_true,
    show (16 * j + b) / 16 = j by omega, show (16 * j + b) % 16 = b by omega]
  ring

theorem cubeExt_limb (f : (ℕ → Bool) → ℕ → F) (j : ℕ) (z : ℕ → F) :
    cubeExt 18 (fun y => limb (f y) j) z =
      ∑ b ∈ range 16, 2 ^ b * cubeExt 18 (fun y => f y (16 * j + b)) z := by
  simp only [cubeExt, limb, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun y _ => by ring

theorem k_inv (N : ℕ) (ζ out : ℕ → F) (s : ℕ) (st : KSt F) (m : KMsg F) (x : F) (st' : KSt F)
    (h : kInv s st) (e : kStep N ζ out s st m x = some st') : kInv (s + 1) st' := by
  cases st with
  | start =>
    simp only [kStep] at e
    split at e
    · simp at e
    · simp only [Option.some.injEq] at e; subst e; simp only [kInv] at h ⊢; omega
  | sc k sc p w c j a =>
    simp only [kInv] at h
    simp only [kStep] at e
    split at e
    · split at e
      · simp only [Option.some.injEq] at e; subst e; simp only [kInv]; omega
      · simp at e
    · split at e
      · split at e
        · simp only [Option.some.injEq] at e; subst e; simp only [kInv]; omega
        · simp only [Option.some.injEq] at e; subst e; simp only [kInv]; omega
      · simp at e
  | done p v => simp [kStep] at e

section Rounds
variable [Fintype F] [DecidableEq F]

open scoped Classical in
theorem start_round (C : (ℕ → Bool) → ℕ → F) (N : ℕ) (ζ out : ℕ → F) (m : KMsg F) (s : ℕ)
    (wrong : kWrong C N ζ out .start) :
    #{x | ∃ st', kStep N ζ out s .start m x = some st' ∧ ¬ kWrong C N ζ out st'} ≤ 99 := by
  obtain ⟨j, hj, ne⟩ := wrong
  set S := highScale N ζ
  have hl : ∀ j, cubeExt 18 (fun y => limb (tab C 0 y) j) ζ = limb (fun o => hat C 0 o ζ) j :=
    fun j => by rw [cubeExt_limb]; rfl
  let d : ℕ → F := fun j => out j - S * cubeExt 18 (fun y => limb (tab C 0 y) j) ζ
  refine (card_le_card fun x hx => ?_).trans (coeff_card' (q := 100) d hj (sub_ne_zero.mpr ne))
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  obtain ⟨st', e, nw⟩ := hx
  simp only [kStep] at e
  split at e
  · simp at e
  · simp only [Option.some.injEq] at e; subst e
    simp only [kWrong, not_not, G_sum C (show 0 < 12 by norm_num), Layer.numOutputs, layers] at nw
    rw [wsum_first, mul_sum] at nw
    have : ∑ i ∈ range 100, d i * x ^ i =
        ∑ j ∈ range 100, x ^ j * out j - ∑ j ∈ range 100, S * (x ^ j * limb (fun o => hat C 0 o ζ) j) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [d, hl]
      ring
    rw [this, nw, sub_self]

open scoped Classical in
theorem sc_round (C : (ℕ → Bool) → ℕ → F) (N : ℕ) (ζ out : ℕ → F) {k : ℕ} {s c : F}
    {p w a : ℕ → F} {j : ℕ} (hj : j < 18) (m : KMsg F) (step : ℕ)
    (wrong : kWrong C N ζ out (.sc k s p w c j a)) :
    #{x | ∃ st', kStep N ζ out step (.sc k s p w c j a) m x = some st' ∧
      ¬ kWrong C N ζ out st'} ≤ (layers k).degree + 1 := by
  by_cases len : m.coeffs.length = (layers k).messageLen
  · refine (card_le_card fun x hx => ?_).trans (round_card hj (G C k s p w)
      (fun z => G_deg C k s p w hj z) c a m.coeffs
      (by rw [len, Layer.messageLen]) wrong)
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    obtain ⟨st', e, nw⟩ := hx
    simp only [kStep, hj, if_true] at e
    split at e
    · rename_i hc
      simp only [Option.some.injEq] at e; subst e
      simp only [kWrong, not_not] at nw
      rw [headD_eq, horner_eq] at hc
      rw [horner_eq] at nw
      exact ⟨hc.2, nw⟩
    · simp at e
  · have : ∀ x, ¬ ∃ st', kStep N ζ out step (.sc k s p w c j a) m x = some st' ∧
        ¬ kWrong C N ζ out st' := by
      rintro x ⟨st', e, -⟩
      simp only [kStep, hj, if_true] at e
      split at e
      · rename_i hc; exact len hc.1
      · simp at e
    simp [this]

/-- The last bound of a layer. -/
def lastBound (k : ℕ) : ℕ := if k + 1 < 12 then (layers k).numInputs - 1 else 0

open scoped Classical in
theorem final_round (C : (ℕ → Bool) → ℕ → F) (N : ℕ) (ζ out : ℕ → F) {k : ℕ} (hk : k < 12)
    {s c : F} {p w a : ℕ → F} (m : KMsg F) (step : ℕ)
    (wrong : kWrong C N ζ out (.sc k s p w c 18 a)) :
    #{x | ∃ st', kStep N ζ out step (.sc k s p w c 18 a) m x = some st' ∧
      ¬ kWrong C N ζ out st'} ≤ lastBound k := by
  by_cases hc : s * eqF 18 p a * wsum (layers k).numOutputs w (layerOut (layers k) m.values) = c
  · have ne : ∃ i < (layers k).numInputs, m.values i ≠ hat C (k + 1) i a := by
      by_contra h
      push Not at h
      apply wrong
      rw [psum_full, G_trunc, ← hc, G]
      congr 1
      exact sum_congr rfl fun o ho => by
        rw [layerOut_congr (layers k) h o (mem_range.mp ho)]
    obtain ⟨i0, hi0, hne⟩ := ne
    by_cases hk1 : k + 1 < 12
    · simp only [lastBound, hk1, if_true]
      refine (card_le_card fun x hx => ?_).trans
        (coeff_card' (q := (layers k).numInputs) (fun i => m.values i - hat C (k + 1) i a) hi0
          (sub_ne_zero.mpr hne))
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      obtain ⟨st', e, nw⟩ := hx
      simp only [kStep, show ¬ 18 < 18 by omega, if_false, hc, if_true, hk1,
        Option.some.injEq] at e
      subst e
      simp only [kWrong, not_not, G_sum C hk1, one_mul, ← chain k hk1] at nw
      have : ∑ i ∈ range (layers k).numInputs, (m.values i - hat C (k + 1) i a) * x ^ i =
          wsum (layers k).numInputs (powWeight x) m.values -
            wsum (layers k).numInputs (powWeight x) fun o => hat C (k + 1) o a := by
        rw [wsum, wsum, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by simp only [powWeight]; ring
      rw [this, nw, sub_self]
    · have : ∀ x, ¬ ∃ st', kStep N ζ out step (.sc k s p w c 18 a) m x = some st' ∧
          ¬ kWrong C N ζ out st' := by
        rintro x ⟨st', e, nw⟩
        simp only [kStep, show ¬ 18 < 18 by omega, if_false, hc, if_true, hk1,
          Option.some.injEq] at e
        subst e
        apply nw
        obtain rfl : k = 11 := by omega
        exact ⟨i0, hi0, hne⟩
      simp [this]
  · have : ∀ x, ¬ ∃ st', kStep N ζ out step (.sc k s p w c 18 a) m x = some st' ∧
        ¬ kWrong C N ζ out st' := by
      rintro x ⟨st', e, -⟩
      simp [kStep, hc] at e
    simp [this]

open scoped Classical in
/-- Every step leaves a false claim false except for `kBound s` challenges. -/
theorem k_round (C : (ℕ → Bool) → ℕ → F) (N : ℕ) (ζ out : ℕ → F) (s : ℕ) (st : KSt F)
    (m : KMsg F) (inv : kInv s st) (wrong : kWrong C N ζ out st) :
    #{x | ∃ st', kStep N ζ out s st m x = some st' ∧ ¬ kWrong C N ζ out st'} ≤ kBound s := by
  cases st with
  | start =>
    simp only [kInv] at inv; subst inv
    exact start_round C N ζ out m 0 wrong
  | sc k sc p w c j a =>
    simp only [kInv] at inv
    obtain ⟨rfl, hk, hj⟩ := inv
    have e1 : (1 + 19 * k + j - 1) % 19 = j := by omega
    have e2 : (1 + 19 * k + j - 1) / 19 = k := by omega
    simp only [kBound, show 1 + 19 * k + j ≠ 0 by omega, if_false, e1, e2]
    by_cases h : j < 18
    · simp only [h, if_true]; exact sc_round C N ζ out h m _ wrong
    · obtain rfl : j = 18 := by omega
      simpa [lastBound] using final_round C N ζ out hk m _ wrong
  | done p v => simp [kStep]

open scoped Classical in
/-- **Soundness of the layered Keccak verifier.** If some output limb at `ζ` is not the limb
of the true outputs of the first layer, then for every prover the verifier ends done with
values that are the true extensions of the committed columns on at most
`20114 · |F| ^ 228` of the `|F| ^ 229` challenge vectors. -/
theorem layers_count (C : (ℕ → Bool) → ℕ → F) (N : ℕ) (ζ out : ℕ → F)
    (prover : List F → KMsg F) (start : kWrong C N ζ out .start) :
    #{r : Fin 229 → F | ∃ st, (kProto C N ζ out).run prover .start (seq r) 229 = some st ∧
      kAccept C st} ≤ 20114 * Fintype.card F ^ 228 := by
  have h := rounds_count (kProto C N ζ out) prover .start 229 kBound (kAccept C) start rfl
    (fun s st m x st' h e => k_inv N ζ out s st m x st' h e)
    (fun s _ st m h w => k_round C N ζ out s st m h w)
    (by
      intro st _ acc
      cases st <;> simp only [kAccept] at acc
      simp only [kProto, kWrong, not_exists, not_and, not_not]
      exact acc)
  rwa [kBound_sum] at h

end Rounds

/-! ## The bad set -/

section Bad
variable [Fintype F] [DecidableEq F]

/-- The challenge vectors on which some step of the verifier turns a false claim into a true
one: at step `0` a root of `Σ_j γ^j (out_j - T_j)`, in a round of a sum-check a point where
the message agrees with the true partial sum, after a layer a root of
`Σ_i γ^i (v_i - true_i)`. -/
def LayersBad (C : (ℕ → Bool) → ℕ → F) (N : ℕ) (ζ out : ℕ → F) (prover : List F → KMsg F)
    (r : Fin 229 → F) : Prop :=
  (kProto C N ζ out).Bad prover .start 229 r

open scoped Classical in
/-- The bad set has at most `20114 · |F| ^ 228` of the `|F| ^ 229` challenge vectors. -/
theorem layers_bad_count (C : (ℕ → Bool) → ℕ → F) (N : ℕ) (ζ out : ℕ → F)
    (prover : List F → KMsg F) :
    #{r : Fin 229 → F | LayersBad C N ζ out prover r} ≤ 20114 * Fintype.card F ^ 228 := by
  have h := bad_count (kProto C N ζ out) prover .start 229 kBound rfl
    (fun s st m x st' h e => k_inv N ζ out s st m x st' h e)
    (fun s _ st m h w => k_round C N ζ out s st m h w)
  rwa [kBound_sum] at h

/-- **Off the bad set an accepting run starts from true output limbs.** If the verifier
ends done with values that are the extensions of the committed columns at its point, and
the challenges are outside `LayersBad`, then every output limb at `ζ` is the limb of the
true outputs of the first layer at `ζ`. -/
theorem layers_sound (C : (ℕ → Bool) → ℕ → F) (N : ℕ) (ζ out : ℕ → F)
    (prover : List F → KMsg F) (r : Fin 229 → F)
    (acc : ∃ st, (kProto C N ζ out).run prover .start (seq r) 229 = some st ∧ kAccept C st)
    (good : ¬ LayersBad C N ζ out prover r) :
    ∀ j < 100, out j = highScale N ζ * cubeExt 18 (fun y => limb (tab C 0 y) j) ζ := by
  have := true_of_good (kProto C N ζ out) prover .start 229 (kAccept C) rfl
    (fun s st m x st' h e => k_inv N ζ out s st m x st' h e)
    (by
      intro st _ acc
      cases st <;> simp only [kAccept] at acc
      simp only [kProto, kWrong, not_exists, not_and, not_not]
      exact acc) r acc good
  simpa [kProto, kWrong] using this

/-- An accepting run has a nonzero scale. -/
theorem scale_ne (C : (ℕ → Bool) → ℕ → F) (N : ℕ) (ζ out : ℕ → F)
    (prover : List F → KMsg F) (r : Fin 229 → F)
    (acc : ∃ st, (kProto C N ζ out).run prover .start (seq r) 229 = some st ∧ kAccept C st) :
    highScale N ζ ≠ 0 := by
  intro h0
  obtain ⟨st, hst, -⟩ := acc
  have none1 : (kProto C N ζ out).run prover .start (seq r) 1 = none := by
    simp [Protocol.run, kProto, kStep, h0]
  have : ∀ n, (kProto C N ζ out).run prover .start (seq r) (1 + n) = none := by
    intro n
    induction n with
    | zero => exact none1
    | succ n ih => rw [show 1 + (n + 1) = (1 + n) + 1 by omega, Protocol.run, ih]; rfl
  have := this 228
  rw [show 1 + 228 = 229 by rfl, hst] at this
  exact absurd this (by simp)

omit [DecidableEq F] in
/-- Over the KoalaBear quintic extension the bad set is less than a `2 ^ -140` fraction. -/
theorem layers_quintic (card : Fintype.card F = 2130706433 ^ 5) (n : ℕ)
    (h : n ≤ 20114 * Fintype.card F ^ 228) : n * 2 ^ 140 < Fintype.card F ^ 229 := by
  have big : 20114 * 2 ^ 140 < Fintype.card F := by rw [card]; norm_num
  have pos : 0 < Fintype.card F ^ 228 := pow_pos Fintype.card_pos 228
  calc n * 2 ^ 140 ≤ 20114 * Fintype.card F ^ 228 * 2 ^ 140 := Nat.mul_le_mul_right _ h
    _ = Fintype.card F ^ 228 * (20114 * 2 ^ 140) := by ring
    _ < Fintype.card F ^ 228 * Fintype.card F := Nat.mul_lt_mul_of_pos_left big pos
    _ = Fintype.card F ^ 229 := by ring

end Bad

end Composition.Ziren.KeccakLayers
