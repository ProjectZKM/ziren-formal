module

public import Composition.Ziren.Ark.Single
public import Composition.Ziren.Ark.GenOrder

/-!
# The refinement for a loaded schedule

`Single.Shaped` is derived from what a loaded schedule satisfies. The parameters are those of the
schedule's `shape` on Ziren's domains (`GenOrder.zirenP`), and the generators are
`GenOrder.gen`.

* `shaped_of_sized`: if every sampled index has as many bits as its domain and every
  out-of-domain point has the remaining dimension (`Sized`), and the final polynomial has
  `2 ^ finalLog` coefficients, then the schedule has the shape of its own parameters.
* `batch_iff_loaded`: the refinement `Single.batch_iff` with `Loaded` in place of `Shaped`.
-/

@[expose] public section

open Spec.Ziren Spec.Ziren.Logup Spec.Ziren.Whir Whir Whir.ACFY24 Interactive Interactive.Choreo
open Proofs.Ziren.ZkmRecursionCircuit.Whir
open Composition.Ziren.ACFY24 Composition.Ziren.Ark.Interleaved Composition.Ziren.Ark.Eval
open Composition.Ziren.Ark.Single

namespace Composition.Ziren.Ark.SingleLoaded

variable {F : Type} [Field F]

/-- The parameters of the tail of a schedule on Ziren's domains. -/
noncomputable abbrev paramsOf (h : Hashing F) (tr : Schedule F) (ls : List (Whir.Layer F))
    (rate : ℕ) (hf : (shape tr ls rate).Folded 24) :=
  toIParams (GenOrder.zirenDomain h.cast) (shape tr ls rate) hf

/-- The variables of the parameters are those of the schedule. -/
theorem paramsOf_vars (h : Hashing F) (tr : Schedule F) (ls : List (Whir.Layer F)) (rate : ℕ)
    (hf : (shape tr ls rate).Folded 24) :
    (paramsOf h tr ls rate hf).1 + (paramsOf h tr ls rate hf).2.1 =
      (folds ls tr.messages).length + tr.finalLog := by
  obtain ⟨h1, -, h3⟩ := toIParams_fst (GenOrder.zirenDomain h.cast) (shape tr ls rate) hf
  have h3' := h3 (shape_chained tr ls rate)
  refine (congrArg₂ (· + ·) h1 h3').trans ?_
  cases ls with
  | nil => simp [shape, Shape.word, folds]
  | cons l ls => simp only [shape, Shape.word, ACFY24.folds_cons]; omega

/-- **A sized schedule has the shape of its own parameters.** -/
theorem shaped_of_sized (h : Hashing F) (tr : Schedule F)
    (hpoly : tr.poly.length = 2 ^ tr.finalLog) :
    ∀ (ls : List (Whir.Layer F)) (rate : ℕ) (hf : (shape tr ls rate).Folded 24),
      Sized tr ls rate → Shaped h GenOrder.gen tr (paramsOf h tr ls rate hf).2.2.2 ls rate
  | [], rate, hf, hs =>
    ⟨rfl, rfl, rfl, hpoly, rfl, fun b hb => (hs b hb).le, fun _ => rfl⟩
  | l :: ls, rate, hf, hs => by
    obtain ⟨s1, s2, s3⟩ := hs
    have hv := paramsOf_vars h tr ls l.nextRate (Shape.folded_level hf).2
    refine ⟨l, ls, rfl, rfl, rfl, fun z hz => ?_, rfl, fun b hb => (s1 b hb).le, fun i => ?_,
      shaped_of_sized h tr hpoly ls l.nextRate _ s3⟩
    · exact (s2 z hz).trans hv.symm
    · show h.cast (GenOrder.gen _) ^ (i : ℕ) = _
      rw [hv]

/-- **The refinement for a loaded schedule.** For a schedule loaded from a configuration and a
    proof, whose folded domains have at most `2 ^ 24` points, and under Merkle binding, Ziren's
    opening equations hold exactly when its extra checks hold and ArkLib's oracle verifier, with
    the parameters of the schedule's shape on Ziren's domains, accepts the encoded transcript. -/
theorem batch_iff_loaded [Fintype F] [DecidableEq F] (h : Hashing F) {cfg : Config} {n : ℕ}
    {p : ProofData F} {tr : Schedule F} {w : Parameters} (hl : Loaded cfg n p tr w)
    (hf : (shape tr tr.layers tr.firstRate).Folded 24)
    (ws : Words (paramsOf h tr tr.layers tr.firstRate hf).2.2.2)
    (o : Fin (2 ^ (paramsOf h tr tr.layers tr.firstRate hf).2.2.1) →
      Fin (2 ^ (paramsOf h tr tr.layers tr.firstRate hf).1) → F)
    (root : Digest Jagged.Base) (point b : List F) (hp : point.length = n)
    (hb : Binding h tr (paramsOf h tr tr.layers tr.firstRate hf).2.2.2 tr.layers ws
      (.initial [root] [b.length]) o) :
    Batch h GenOrder.gen tr [root] point [b] ↔
      Side h tr (paramsOf h tr tr.layers tr.firstRate hf).2.2.2 tr.layers ws
        (.initial [root] [b.length]) o (powers tr.lambda 0 b) ∧
      ((oracleVerifier (whir (whirSpec' monomialEncoder
          (paramsOf h tr tr.layers tr.firstRate hf).2.2.2))).verifyWith
        (inputClaim _ tr.lambda point b)
        (toView _ (toTr monomialEncoder _ (enc tr _ tr.layers ws)))
        (o, viewMessages _ (toTr monomialEncoder _ (enc tr _ tr.layers ws)))).isSome := by
  obtain ⟨lay, sized⟩ := loaded_shape hl
  exact batch_iff h GenOrder.gen tr _ ws o root point b
    (shaped_of_sized h tr lay.2 tr.layers tr.firstRate hf sized)
    (hp.trans (lay.1.trans (paramsOf_vars h tr tr.layers tr.firstRate hf).symm)) hb

end Composition.Ziren.Ark.SingleLoaded
