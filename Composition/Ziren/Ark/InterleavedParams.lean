module

public import Composition.Ziren.Ark.Interleaved
public import Composition.Ziren.Ark.Params
public import Composition.Ziren.Ark.Schedules

/-!
# Ziren shapes as interleaved ACFY24 parameters

`toIParams` builds `Interleaved.IParams` over `KoalaBear.Ext5` from a shape. It needs only that
each folded domain has at most `2 ^ 24` points (`Folded 24`), not the `rows + folded` of
`Shape.Smooth`. The compress schedule meets this condition and `Smooth 24` does not hold for it
(`compress_admissible`, `compress_not_smooth`).
-/

open Whir Whir.ACFY24 Domain FiberChart Interactive Interactive.Choreo Interaction OracleComp PFunctor CompPoly Composition.Ziren.ACFY24 Composition.Ziren.Ark.Interleaved

@[expose] public section

namespace Composition.Ziren.ACFY24

/-- Every folded domain has at most `2 ^ m` points. -/
def Shape.Folded (m : Nat) (s : Shape) : Prop := ∀ w ∈ s.words, w.folded ≤ m

instance (m : Nat) (s : Shape) : Decidable (s.Folded m) :=
  inferInstanceAs (Decidable (∀ w ∈ s.words, w.folded ≤ m))

theorem Shape.folded_level {m : ℕ} {w : Word} {s t : ℕ} {rest : Shape}
    (h : (Shape.level w s t rest).Folded m) : w.folded ≤ m ∧ rest.Folded m :=
  ⟨h w (by simp [Shape.words]), fun v hv => h v (by simp [Shape.words, hv])⟩

end Composition.Ziren.ACFY24

namespace Composition.Ziren.Ark

variable {F : Type} [Field F]

noncomputable def toIParams {m : ℕ} (D : ∀ j, j ≤ m → (Fin (2 ^ j) ↪ F)) :
    (s : Shape) → s.Folded m → Σ k c n, IParams F k c n
  | .close w t, h => ⟨w.rows, w.code, w.folded, .close (D w.folded (h w (by simp [Shape.words]))) t⟩
  | .level w s t rest, h =>
    let r := toIParams D rest (Shape.folded_level h).2
    ⟨w.rows, r.1 + r.2.1, w.folded,
      .level (k' := r.1) (c' := r.2.1) (n' := r.2.2.1)
        (D w.folded (Shape.folded_level h).1) ⟨s, t⟩ r.2.2.2⟩

theorem toIParams_fst {m : ℕ} (D : ∀ j, j ≤ m → (Fin (2 ^ j) ↪ F)) :
    ∀ (s : Shape) (h : s.Folded m), (toIParams D s h).1 = s.word.rows ∧
      (toIParams D s h).2.2.1 = s.word.folded ∧
      (s.Chained → (toIParams D s h).2.1 = s.word.code)
  | .close w t, h => ⟨rfl, rfl, fun _ => rfl⟩
  | .level w s t rest, h => by
    obtain ⟨h1, -, h3⟩ := toIParams_fst D rest (Shape.folded_level h).2
    refine ⟨rfl, rfl, fun hc => ?_⟩
    show _ + _ = w.code
    have := h3 hc.2; have := hc.1; omega

noncomputable def toICert {m : ℕ} (D : ∀ j, j ≤ m → (Fin (2 ^ j) ↪ F))
    (cert : Word → ℕ × ℕ) : (s : Shape) → (h : s.Folded m) → ICert (toIParams D s h).2.2.2
  | .close w _, _ => .close (cert w).1 (cert w).2
  | .level w s t rest, h =>
    ICert.level (D := D w.folded (Shape.folded_level h).1) (p := ⟨s, t⟩)
      (rest := (toIParams D rest (Shape.folded_level h).2).2.2.2)
      (cert w).1 (cert w).2 (toICert D cert rest (Shape.folded_level h).2)

theorem toICert_list {m : ℕ} (D : ∀ j, j ≤ m → (Fin (2 ^ j) ↪ F)) (cert : Word → ℕ × ℕ)
    (s : Shape) (h : s.Folded m) : (toICert D cert s h).list = (cert s.word).2 := by
  cases s <;> rfl

theorem toICert_secure {m : ℕ} (D : ∀ j, j ≤ m → (Fin (2 ^ j) ↪ F)) (cert : Word → ℕ × ℕ) :
    ∀ (s : Shape) (h : s.Folded m), s.Chained → s.Fits → s.Sampled → Certified cert s →
      (toICert D cert s h).Secure
  | .close w t, h, _, fits, _, ok => by
    show _ ∧ _
    exact ⟨fits, ok w (by simp [Shape.words])⟩
  | .level w s t rest, h, chain, fits, samp, ok => by
    have okr : Certified cert rest := fun v hv => ok v (by simp [Shape.words, hv])
    obtain ⟨h1, -, h3⟩ := toIParams_fst D rest (Shape.folded_level h).2
    have e : (toIParams D rest (Shape.folded_level h).2).1 +
        (toIParams D rest (Shape.folded_level h).2).2.1 = w.code := by
      have := h3 chain.2; have := chain.1; omega
    show _ ∧ _ ∧ _ ∧ _
    refine ⟨?_, ?_, fun h0 => absurd h0 (Nat.pos_iff_ne_zero.mp samp.1),
      toICert_secure D cert rest _ chain.2 fits.2 samp.2 okr⟩
    · rw [e]; exact fits.1
    · rw [e]; exact ok w (by simp [Shape.words])

/-- The interleaved domains of `KoalaBear.Ext5`: the two-adic subgroups of `2 ^ j` points. -/
noncomputable def ext5Embedding (j : ℕ) (h : j ≤ 24) : Fin (2 ^ j) ↪ KoalaBear.Ext5 :=
  (ext5Domain j h : Fin (2 ^ j) ↪ KoalaBear.Ext5)

noncomputable def zirenI (s : Shape) (h : s.Folded 24) :=
  (toIParams (fun j hj => ext5Embedding j hj) s h).2.2.2

/-- **Round-by-round knowledge soundness on interleaved domains** for a Ziren shape. -/
theorem zirenI_rbr (En : Encoder KoalaBear.Ext5) (cert : Word → ℕ × ℕ) (s : Shape) (h : s.Folded 24) (hc : s.Chained)
    (hf : s.Fits) (hs : s.Sampled) (ok : Certified cert s) :
    (oracleVerifier (whir (whirSpec' En (zirenI s h)))).rbrKnowledgeSoundness
      (whirInRel (icode En (zirenI s h).domain _) _
        (toICert (fun j hj => ext5Embedding j hj) cert s h).thr)
      (whirOutRel (whirSpec' En (zirenI s h)).close.terminalMode)
      (whirRbrError (whirSpec' En (zirenI s h))
        (whirBounds En (zirenI s h) (toICert (fun j hj => ext5Embedding j hj) cert s h))
        (whirErrors (zirenI s h) (toICert (fun j hj => ext5Embedding j hj) cert s h))) :=
  interleaved_rbrKnowledgeSoundness En _ _ (toICert_secure _ cert s h hc hf hs ok)

open Schedules Generated

/-- The compress shape: words `(2, 19, 24)`, `(4, 15, 23)`, `(4, 11, 22)` and `(4, 7, 21)`. -/
theorem compress_shape : shapeOf compress compressHeight =
    .level ⟨2, 19, 24⟩ 2 45 (.level ⟨4, 15, 23⟩ 2 28 (.level ⟨4, 11, 22⟩ 2 20
      (.close ⟨4, 7, 21⟩ 16))) := by decide

/-- The compress shape is chained, fits, samples and has folded domains of at most `2 ^ 24`
    points. -/
theorem compress_admissible :
    (shapeOf compress compressHeight).Chained ∧ (shapeOf compress compressHeight).Fits ∧
      (shapeOf compress compressHeight).Sampled ∧ (shapeOf compress compressHeight).Folded 24 := by
  decide

/-- Its words need smooth domains of `2 ^ 26`, `2 ^ 27`, `2 ^ 26` and `2 ^ 25` points, which a field with
    unit group of 2-adic valuation 24 does not have. -/
theorem compress_not_smooth : ¬ (shapeOf compress compressHeight).Smooth 24 := by decide

end Composition.Ziren.Ark
