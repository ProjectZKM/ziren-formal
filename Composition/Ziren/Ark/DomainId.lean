module

public import Composition.Ziren.Ark.FinalCheck
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Domain identification: Ziren's query points as an ArkLib domain

Ziren evaluates a query with sampled bits `bits` at `point g bits n = (y, y², …)`, where
`y = g ^ Spec.Ziren.Whir.index bits` and `index` reads the bits least significant first. If `g` has
multiplicative order `2 ^ m`, the map `i ↦ g ^ i` is an embedding `Fin (2 ^ m) ↪ F`
(`powEmbedding`). The query point is the power point of the position `Spec.Ziren.Whir.index bits`
(`point_eq_pows_embedding`), and that position is in range when `bits` has at most `m` entries
(`index_lt`). So the domain of the ArkLib model is `powEmbedding (h.cast (gen m))`. That `gen m`
has order `2 ^ m` is the one remaining premise. It concerns Ziren's table of two-adic generators.
-/

@[expose] public section

open Spec.Ziren.Whir

namespace Composition.Ziren.Ark.DomainId

variable {F : Type} [Field F]

/-- The powers of an element of order `2 ^ m`. -/
def powEmbedding {m : ℕ} (g : F) (hg : orderOf g = 2 ^ m) : Fin (2 ^ m) ↪ F :=
  ⟨fun i => g ^ (i : ℕ), fun i j h => by
    have := pow_injOn_Iio_orderOf (x := g) (by simp [hg]) (by simp [hg]) h
    exact Fin.ext this⟩

theorem index_lt : ∀ bits : List Bool, Spec.Ziren.Whir.index bits < 2 ^ bits.length
  | [] => by simp [Spec.Ziren.Whir.index]
  | b :: bs => by
    have := index_lt bs
    cases b <;> simp [Spec.Ziren.Whir.index, pow_succ] <;> omega

/-- **Domain identification.** A Ziren query point is the power point of the domain point at
    position `Spec.Ziren.Whir.index bits`. -/
theorem point_eq_pows_embedding {m : ℕ} (g : F) (hg : orderOf g = 2 ^ m) (bits : List Bool)
    (hb : bits.length ≤ m) (n : ℕ) :
    point g bits n = FinalCheck.pows
      (powEmbedding g hg ⟨Spec.Ziren.Whir.index bits, lt_of_lt_of_le (index_lt bits)
        (Nat.pow_le_pow_right (by norm_num) hb)⟩) n := rfl

/-- A ring hom from a field preserves the order of an element. -/
theorem orderOf_map {K : Type} [Field K] (φ : K →+* F) (g : K) : orderOf (φ g) = orderOf g :=
  orderOf_injective φ.toMonoidHom φ.injective g

end Composition.Ziren.Ark.DomainId
