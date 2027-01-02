module

public import Composition.Ziren.ACFY24
public import ArkLib.ProofSystem.Whir.Instances.ACFY24
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.IntegralDomain
public import CompPoly.Fields.KoalaBear.Ext5

/-!
# Ziren's WHIR schedule as ArkLib `ACFY24Params`

`Composition.Ziren.ACFY24.Shape` is the field-free mirror of `Whir.ACFY24.ACFY24Params`. This
file builds the real parameters from a shape and a family of smooth domains. It builds a
certificate from one threshold and one list bound per word. It proves that the certificate is
`Secure` exactly when the shape is chained, fits, samples out of domain at every level, and
every word has a `ListBoundCert`. The two regimes of Ziren's paper are the two constructors of
`ListBoundCert`: `unique` for the first oracle and `johnson` for the rest.

The field is `KoalaBear.Ext5`, the quintic extension `KoalaBear[X] / (X^5 + X^2 - 1)` of
CompPoly. It has smooth domains of every size up to `2 ^ 24` (`ext5_smooth_domain`).
-/

@[expose] public section
open Whir Whir.ACFY24 Domain FiberChart Interactive Interactive.Choreo Interaction OracleComp PFunctor CompPoly

namespace Composition.Ziren.Ark
open Composition.Ziren.ACFY24

/-! ## Domains in the quintic extension

`Lib.Pcs.KoalaBearDomain` proves the base-field case, but it imports Plonky3-lean's KoalaBear
extension, which clashes with CompPoly's `KoalaBear.Ext5`. The two general lemmas are restated
here for that reason. -/

/-- A finite field whose unit group has order `2 ^ n * m` has a unit of order `2 ^ n`. -/
theorem exists_unit_order {F : Type} [Field F] [Finite F] {n m : ℕ} (hm : m ≠ 0)
    (h : Nat.card F - 1 = 2 ^ n * m) : ∃ u : Fˣ, orderOf u = 2 ^ n := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  rw [Nat.card_units, h] at hg
  refine ⟨g ^ m, ?_⟩
  rw [orderOf_pow_of_dvd hm (hg ▸ Nat.dvd_mul_left _ _), hg,
    Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm)]

/-- The powers of a unit of order `2 ^ n`, as an ArkLib domain with trivial coset shift. -/
noncomputable def powerDomain {F : Type} [Field F] (u : Fˣ) (n : ℕ)
    (h : orderOf u = 2 ^ n) : SmoothCosetFftDomain n F where
  subgroupDomain :=
    { toFun := fun i => u ^ (Multiplicative.toAdd i).val
      map_one' := by simp
      map_mul' := fun i j => by
        rw [← pow_add, ← pow_mod_orderOf (n := _ + _), h]
        simp [Fin.val_add] }
  subgroupDomain_inj := fun i j hij => by
    have hi : (Multiplicative.toAdd i).val < orderOf u := by
      rw [h]; exact (Multiplicative.toAdd i).isLt
    have hj : (Multiplicative.toAdd j).val < orderOf u := by
      rw [h]; exact (Multiplicative.toAdd j).isLt
    exact Multiplicative.toAdd.injective (Fin.ext (pow_injOn_Iio_orderOf hi hj hij))
  cosetGenerator := 1

theorem ext5_card_sub_one :
    Nat.card KoalaBear.Ext5 - 1 = 2 ^ 24 * ((KoalaBear.fieldSize ^ 5 - 1) / 2 ^ 24) := by
  rw [Nat.card_eq_fintype_card, KoalaBear.card_ext5]
  simp only [KoalaBear.fieldSize]; decide

theorem ext5_unit_order {n : ℕ} (hn : n ≤ 24) : ∃ u : KoalaBear.Ext5ˣ, orderOf u = 2 ^ n := by
  obtain ⟨u, hu⟩ := exists_unit_order (F := KoalaBear.Ext5)
    (m := (KoalaBear.fieldSize ^ 5 - 1) / 2 ^ 24) (by simp only [KoalaBear.fieldSize]; decide)
    ext5_card_sub_one
  refine ⟨u ^ 2 ^ (24 - n), ?_⟩
  have hd : 2 ^ (24 - n) ∣ orderOf u := by rw [hu]; exact pow_dvd_pow 2 (Nat.sub_le 24 n)
  rw [orderOf_pow_of_dvd (by positivity) hd, hu, Nat.pow_div (Nat.sub_le 24 n) (by norm_num),
    Nat.sub_sub_self hn]

/-- **ArkLib's domain requirement in the quintic extension.** -/
theorem ext5_smooth_domain {n : ℕ} (hn : n ≤ 24) :
    Nonempty (SmoothCosetFftDomain n KoalaBear.Ext5) := by
  obtain ⟨u, hu⟩ := ext5_unit_order hn
  exact ⟨powerDomain u n hu⟩

/-- A smooth domain for every size up to `2 ^ 24`. -/
noncomputable def ext5Domain (m : ℕ) (h : m ≤ 24) : SmoothCosetFftDomain m KoalaBear.Ext5 :=
  Classical.choice (ext5_smooth_domain h)

/-! ## Parameters from a shape -/

variable {F : Type} [Field F]

theorem Shape.smooth_level {m : ℕ} {w : Word} {s t : ℕ} {rest : Shape}
    (h : (Shape.level w s t rest).Smooth m) : w.rows + w.folded ≤ m ∧ rest.Smooth m :=
  ⟨h w (by simp [Shape.words]), fun v hv => h v (by simp [Shape.words, hv])⟩

/-- `ACFY24Params` for a shape whose domains have at most `2 ^ m` points, together with its
    indices `k c n`. -/
noncomputable def toParams {m : ℕ} (D : ∀ j, j ≤ m → SmoothCosetFftDomain j F) :
    (s : Shape) → s.Smooth m → Σ k c n, ACFY24Params F k c n
  | .close w t, h => ⟨w.rows, w.code, w.folded,
      .close (D (w.rows + w.folded) (h w (by simp [Shape.words]))) t⟩
  | .level w s t rest, h =>
    let r := toParams D rest (Shape.smooth_level h).2
    ⟨w.rows, r.1 + r.2.1, w.folded,
      .level (k' := r.1) (c' := r.2.1) (n' := r.2.2.1)
        (D (w.rows + w.folded) (Shape.smooth_level h).1) ⟨s, t⟩ r.2.2.2⟩

theorem toParams_fst {m : ℕ} (D : ∀ j, j ≤ m → SmoothCosetFftDomain j F) :
    ∀ (s : Shape) (h : s.Smooth m), (toParams D s h).1 = s.word.rows ∧
      (toParams D s h).2.2.1 = s.word.folded ∧
      (s.Chained → (toParams D s h).2.1 = s.word.code)
  | .close w t, h => ⟨rfl, rfl, fun _ => rfl⟩
  | .level w s t rest, h => by
    obtain ⟨h1, -, h3⟩ := toParams_fst D rest (Shape.smooth_level h).2
    refine ⟨rfl, rfl, fun hc => ?_⟩
    show _ + _ = w.code
    have := h3 hc.2; have := hc.1; omega

/-- A certificate from one threshold and one list bound per word, in protocol order. -/
noncomputable def toCert {m : ℕ} (D : ∀ j, j ≤ m → SmoothCosetFftDomain j F)
    (cert : Word → ℕ × ℕ) : (s : Shape) → (h : s.Smooth m) → ACFY24Cert (toParams D s h).2.2.2
  | .close w _, _ => .close (cert w).1 (cert w).2
  | .level w s t rest, h =>
    ACFY24Cert.level (D := D (w.rows + w.folded) (Shape.smooth_level h).1) (p := ⟨s, t⟩)
      (rest := (toParams D rest (Shape.smooth_level h).2).2.2.2)
      (cert w).1 (cert w).2 (toCert D cert rest (Shape.smooth_level h).2)

/-- Every word has a list-size certificate at its threshold. -/
def Certified (cert : Word → ℕ × ℕ) (s : Shape) : Prop :=
  ∀ w ∈ s.words, ListBoundCert (2 ^ w.folded) (2 ^ w.code - 1) (cert w).1 (cert w).2

theorem toCert_list {m : ℕ} (D : ∀ j, j ≤ m → SmoothCosetFftDomain j F) (cert : Word → ℕ × ℕ)
    (s : Shape) (h : s.Smooth m) : (toCert D cert s h).list = (cert s.word).2 := by
  cases s <;> rfl

/-- **The certificate is secure** when the shape is chained, fits, samples out of domain at
    every level, and every word is certified. -/
theorem toCert_secure {m : ℕ} (D : ∀ j, j ≤ m → SmoothCosetFftDomain j F)
    (cert : Word → ℕ × ℕ) :
    ∀ (s : Shape) (h : s.Smooth m), s.Chained → s.Fits → s.Sampled → Certified cert s →
      (toCert D cert s h).Secure
  | .close w t, h, _, fits, _, ok => by
    show _ ∧ _
    exact ⟨fits, ok w (by simp [Shape.words])⟩
  | .level w s t rest, h, chain, fits, samp, ok => by
    have okr : Certified cert rest := fun v hv => ok v (by simp [Shape.words, hv])
    obtain ⟨h1, -, h3⟩ := toParams_fst D rest (Shape.smooth_level h).2
    have e : (toParams D rest (Shape.smooth_level h).2).1 +
        (toParams D rest (Shape.smooth_level h).2).2.1 = w.code := by
      have := h3 chain.2; have := chain.1; omega
    show _ ∧ _ ∧ _ ∧ _
    refine ⟨?_, ?_, fun h0 => absurd h0 (Nat.pos_iff_ne_zero.mp samp.1),
      toCert_secure D cert rest _ chain.2 fits.2 samp.2 okr⟩
    · rw [e]; exact fits.1
    · rw [e]; exact ok w (by simp [Shape.words])

/-! ## The two regimes -/

/-- **Unique decoding**: a threshold `A ≤ 2 ^ n` with `2 ^ n + 2 ^ c - 1 < 2 A` and list bound 1. -/
theorem unique_cert {n c A : ℕ} (hAn : A ≤ 2 ^ n) (hA : 2 ^ n + (2 ^ c - 1) < 2 * A) :
    ListBoundCert (2 ^ n) (2 ^ c - 1) A 1 :=
  .unique hAn hA le_rfl

/-- **Johnson**: a slack `η > 0` with the threshold above `(√ρ₋ + η) 2 ^ n` and the list bound
    above `1 / (2 η √ρ₋)`. -/
theorem johnson_cert {n c A L : ℕ} (hAn : A ≤ 2 ^ n) (hc : 0 < c) (η : ℝ) (hη : 0 < η)
    (hA : ReedSolomon.HiddenDerivative.johnsonAgreement (2 ^ n) (2 ^ c - 1) η * 2 ^ n ≤ A)
    (hL : 1 / (2 * η * √(ReedSolomon.HiddenDerivative.johnsonRhoMinus (2 ^ n) (2 ^ c - 1))) ≤ L) :
    ListBoundCert (2 ^ n) (2 ^ c - 1) A L :=
  .johnson hAn (by have := Nat.one_lt_two_pow hc.ne'; omega) η hη (by exact_mod_cast hA) hL

/-! ## Cases -/

/-- A unique-decoding certificate at rate `1/2`: `n = 3`, `c = 2`, threshold 6. -/
example : ListBoundCert (2 ^ 3) (2 ^ 2 - 1) 6 1 := unique_cert (by norm_num) (by norm_num)

/-- A threshold at or below half the domain plus the degree is not in the unique regime. -/
example : ¬ (2 ^ 3 + (2 ^ 2 - 1) < 2 * 5) := by norm_num

/-! ## Soundness of the Ziren-shaped protocol -/

/-- Uniform sampling of the quintic extension, by its `Fintype` enumeration. ArkLib's security
    statements need it. Which enumeration is used does not matter: the sampler is uniform. -/
noncomputable instance : SampleableType KoalaBear.Ext5 := SampleableType.ofFintype _

/-- The ACFY24 protocol over `KoalaBear.Ext5` for a shape whose domains have at most `2 ^ 24`
    points. -/
noncomputable def ziren (s : Shape) (h : s.Smooth 24) :=
  (toParams (fun j hj => ext5Domain j hj) s h).2.2.2

/-- **Round-by-round knowledge soundness of the Ziren-shaped protocol.** For any shape that is
    chained, fits, samples out of domain and is certified, ArkLib's ACFY24 oracle verifier with
    these parameters is round-by-round knowledge sound with ArkLib's error. -/
theorem ziren_rbr (cert : Word → ℕ × ℕ) (s : Shape) (h : s.Smooth 24) (hc : s.Chained)
    (hf : s.Fits) (hs : s.Sampled) (ok : Certified cert s) :
    (oracleVerifier (acfy24Whir (ziren s h))).rbrKnowledgeSoundness
      (whirInRel (foldedCode (ziren s h).domain _) _
        (toCert (fun j hj => ext5Domain j hj) cert s h).thr)
      (whirOutRel (acfy24WhirSpec (ziren s h)).close.terminalMode)
      (whirRbrError (acfy24WhirSpec (ziren s h))
        (acfy24WhirBounds (ziren s h) (toCert (fun j hj => ext5Domain j hj) cert s h))
        (acfy24WhirErrors (ziren s h) (toCert (fun j hj => ext5Domain j hj) cert s h))) :=
  acfy24_rbrKnowledgeSoundness _ _ (toCert_secure _ cert s h hc hf hs ok)

end Composition.Ziren.Ark
