module

public import Composition.Ziren.Ark.DomainId
public import Composition.Ziren.Ark.InterleavedParams

/-!
# Ziren's domains: powers of the KoalaBear two-adic generators

Ziren's verifier takes its query domains from `two_adic_generator(j)`. That value is entry `j` of
Plonky3's `TWO_ADIC_GENERATORS`, which Plonky3Lean proves equal to CompPoly's
`KoalaBear.twoAdicGenerators` (`Formal.koalabear_two_adic_table`, audited in the other
environment because of the quintic-polynomial clash). Both environments name the same CompPoly
constant.

`gen j` below is that constant. Its image under any ring hom into `KoalaBear.Ext5` has order
`2 ^ j` for `j ≤ 24` (`gen_order`). Every ring hom from `ZMod p` is the same, so this covers
Ziren's `h.cast` (`cast_eq`). `zirenDomain` is the embedding `i ↦ gen j ^ i`, and
`zirenP_rbr` instantiates the interleaved soundness theorem on these domains.
-/

@[expose] public section

open Whir Whir.ACFY24 Domain FiberChart Interactive Interactive.Choreo Interaction OracleComp
  PFunctor CompPoly Composition.Ziren.ACFY24 Composition.Ziren.Ark.Interleaved

namespace Composition.Ziren.Ark.GenOrder

/-- Ziren's two-adic generator of order `2 ^ j`. -/
def gen (j : ℕ) : KoalaBear.Field := KoalaBear.twoAdicGenerators[j]!

/-- Any two ring homs from the base field agree. -/
theorem cast_eq {R : Type} [Semiring R] (φ ψ : KoalaBear.Field →+* R) : φ = ψ :=
  Subsingleton.elim _ _

theorem gen_order_base (j : ℕ) (hj : j ≤ 24) : orderOf (gen j) = 2 ^ j := by
  have hl : j < KoalaBear.twoAdicGenerators.length := by
    rw [KoalaBear.twoAdicGenerators_length]; unfold KoalaBear.twoAdicity; omega
  have := KoalaBear.twoAdicGenerators_order ⟨j, by unfold KoalaBear.twoAdicity; omega⟩
  simpa [gen, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl] using this

/-- **Generator order.** `gen j` keeps order `2 ^ j` in any field it maps into. -/
theorem gen_order {F : Type} [Field F] (φ : KoalaBear.Field →+* F) (j : ℕ) (hj : j ≤ 24) :
    orderOf (φ (gen j)) = 2 ^ j := by
  rw [DomainId.orderOf_map, gen_order_base j hj]

/-- Ziren's domain of `2 ^ j` points: `i ↦ φ (gen j) ^ i`. -/
noncomputable def zirenDomain {F : Type} [Field F] (φ : KoalaBear.Field →+* F) (j : ℕ)
    (hj : j ≤ 24) : Fin (2 ^ j) ↪ F :=
  DomainId.powEmbedding (φ (gen j)) (gen_order φ j hj)

/-- The interleaved parameters of a shape on Ziren's domains. -/
noncomputable abbrev zirenP (φ : KoalaBear.Field →+* KoalaBear.Ext5) (s : Shape) (h : s.Folded 24) :=
  (toIParams (zirenDomain φ) s h).2.2.2

/-- **Round-by-round knowledge soundness on Ziren's domains**, for any encoder. -/
theorem zirenP_rbr (En : Encoder KoalaBear.Ext5) (φ : KoalaBear.Field →+* KoalaBear.Ext5)
    (cert : Word → ℕ × ℕ) (s : Shape) (h : s.Folded 24) (hc : s.Chained)
    (hf : s.Fits) (hs : s.Sampled) (ok : Certified cert s) :
    (oracleVerifier (whir (whirSpec' En (zirenP φ s h)))).rbrKnowledgeSoundness
      (whirInRel (icode En (zirenP φ s h).domain _) _ (toICert (zirenDomain φ) cert s h).thr)
      (whirOutRel (whirSpec' En (zirenP φ s h)).close.terminalMode)
      (whirRbrError (whirSpec' En (zirenP φ s h))
        (whirBounds En (zirenP φ s h) (toICert (zirenDomain φ) cert s h))
        (whirErrors (zirenP φ s h) (toICert (zirenDomain φ) cert s h))) :=
  interleaved_rbrKnowledgeSoundness En _ _ (toICert_secure _ cert s h hc hf hs ok)

end Composition.Ziren.Ark.GenOrder
