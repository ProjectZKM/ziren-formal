module

public import Lib.LogUp

/-! Claims about the lookup argument that enforces the balance of a bus. -/
open Lib.LogUp Finset

namespace Formal
variable {F : Type} [Field F]

/-- The doubling loop of the equality table lists the fingerprint weights in index order. -/
public theorem balance_table (seed : List F) :
    eqTable seed = (List.range (2 ^ seed.length)).map (eqWeight seed) :=
  eqTable_eq seed

variable {M : Type} [DecidableEq M]

/-- Entries whose total multiplicities all vanish pass wherever the denominators are nonzero. -/
public theorem balance_complete (xs : List (F × M)) (den : M → F) (nz : ∀ x ∈ xs, den x.2 ≠ 0)
    (balanced : ∀ μ, weight xs μ = 0) : Passes xs den :=
  passes_of_balanced xs den nz balanced

/-- For entries of multiplicity one, a total vanishes exactly when the message is sent
and received equally often modulo the characteristic. -/
public theorem balance_counts (p : ℕ) [CharP F p] (sent received : List M) (μ : M) :
    weight (signed (F := F) sent received) μ = 0 ↔ sent.count μ ≡ received.count μ [MOD p] :=
  weight_counts p sent received μ

/-- With every count below the characteristic, vanishing totals make the sent and
received lists permutations of each other. -/
public theorem balance_exact (p : ℕ) [CharP F p] (sent received : List M)
    (small : ∀ μ, sent.count μ < p ∧ received.count μ < p)
    (balanced : ∀ μ, weight (signed (F := F) sent received) μ = 0) : sent.Perm received :=
  perm_of_counts p sent received small balanced

variable [Fintype F] [DecidableEq F]

/-- With fixed keys, an unbalanced sum of fractions vanishes with nonzero denominators
on fewer challenges than there are distinct keys. -/
public theorem balance_fractions {ι : Type} (s : Finset ι) (m f : ι → F)
    (unbalanced : ∃ k, net s m f k ≠ 0) :
    #{α : F | (∀ i ∈ s, α + f i ≠ 0) ∧ ∑ i ∈ s, m i / (α + f i) = 0} ≤ #(s.image f) - 1 :=
  card_zero_sum_le s m f unbalanced

/-- A message with a nonzero slot below `2 ^ d` has a zero fingerprint on at most
`d * |F| ^ (d - 1)` seeds. -/
public theorem balance_fingerprint (d : ℕ) (v : ℕ → F) (nonzero : ∃ i < 2 ^ d, v i ≠ 0) :
    #{s : Fin d → F | fingerprint (List.ofFn s) v = 0} ≤ d * Fintype.card F ^ (d - 1) :=
  card_fingerprint_zero_le d v nonzero

/-- Soundness of the check. If some message has a nonzero total multiplicity, at most
`(n - 1) * (d + 1) * |F| ^ d` of the `|F| ^ (d + 1)` pairs of a challenge and a seed
pass, where `n` is the number of entries. -/
public theorem balance_sound (d : ℕ) (xs : List (F × M)) (slots : M → ℕ → F)
    (distinct : ∀ μ μ', μ ≠ μ' → ∃ i < 2 ^ d, slots μ i ≠ slots μ' i)
    (unbalanced : ∃ μ, weight xs μ ≠ 0) :
    #{x : F × (Fin d → F) | Passes xs fun μ => x.1 + fingerprint (List.ofFn x.2) (slots μ)} ≤
      (xs.length - 1) * ((d + 1) * Fintype.card F ^ d) :=
  card_passes_le d xs slots distinct unbalanced

end Formal
