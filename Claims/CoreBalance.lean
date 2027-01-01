module

public import Projects.Ziren.ZkmCoreMachine.Balance.Proofs

/-! Claims about the lookup checks of the core machine. -/
open Lib.LogUp Ziren.Balance Finset

namespace Formal
variable {B E : Type} [Field B] [Field E] (cast : B →+* E)

/-- The sums that the global proofs expose add up to the sum over the global lookups
of all of them, so the zero total is one check on the union. -/
public theorem core_union (proofs : List (List (Lookup B))) (α : E)
    (seed : Fin globalSeedDim → E) :
    GlobalAccepts cast proofs α seed ↔
      Passes (entries cast proofs.flatten) (denominator α seed) :=
  global_union cast proofs α seed

/-- The cross-shard table holds the widest global lookup, and every global kind has
one number of values, which fits it. -/
public theorem core_global_shape : globalSeedDim = seedDim globalWidest ∧
    ∀ t ∈ uniform, t.1 = true → t.2.2 + 1 ≤ 2 ^ globalSeedDim ∧
      ∀ u ∈ uniform, u.1 = true → u.2.1 = t.2.1 → u.2.2 = t.2.2 :=
  ⟨global_seed, global_uniform⟩

variable [Fintype E] [DecidableEq E]

/-- The local check of a shard enforces the balance of its padded messages, with no
premise on the lookups: unbalanced ones pass on at most `(n - 1) * (d + 1) * |E| ^ d`
pairs of a challenge and a seed. -/
public theorem core_local_padded (s : Shard B)
    (unbalanced : ∃ v, weight ((entries cast s.lookups).map fun x =>
      (x.1, x.2.pad (seedDim s.widest))) v ≠ 0) :
    #{x : E × (Fin (seedDim s.widest) → E) | LocalAccepts cast s x.1 x.2} ≤
      (s.lookups.length - 1) * ((seedDim s.widest + 1) * Fintype.card E ^ seedDim s.widest) :=
  local_count cast s unbalanced

/-- A valid shard that passes the local check on more pairs than the bound is balanced
on every message whose kind has one number of values. -/
public theorem core_local (p : Nat) [CharP E p] (big : maxKind < p) (s : Shard B)
    (valid : s.Valid p) (μ : Message E) (one : ∃ n, (false, μ.kind, n) ∈ uniform)
    (many : (s.lookups.length - 1) *
        ((seedDim s.widest + 1) * Fintype.card E ^ seedDim s.widest) <
      #{x : E × (Fin (seedDim s.widest) → E) | LocalAccepts cast s x.1 x.2}) :
    weight (entries cast s.lookups) μ = 0 :=
  local_balance cast p big s valid μ one many

/-- The cross-shard check enforces the balance of the padded global messages of all
proofs together. -/
public theorem core_global_padded (proofs : List (List (Lookup B)))
    (unbalanced : ∃ v, weight ((entries cast proofs.flatten).map fun x =>
      (x.1, x.2.pad globalSeedDim)) v ≠ 0) :
    #{x : E × (Fin globalSeedDim → E) | GlobalAccepts cast proofs x.1 x.2} ≤
      (proofs.flatten.length - 1) * ((globalSeedDim + 1) * Fintype.card E ^ globalSeedDim) :=
  global_count cast proofs unbalanced

/-- Global proofs of formed lookups whose sums add up to zero on more pairs than the
bound are balanced on every message over all proofs together. -/
public theorem core_global (p : Nat) [CharP E p] (proofs : List (List (Lookup B)))
    (formed : ∀ xs ∈ proofs, ∀ x ∈ xs, GlobalFormed p x) (μ : Message E)
    (many : (proofs.flatten.length - 1) *
        ((globalSeedDim + 1) * Fintype.card E ^ globalSeedDim) <
      #{x : E × (Fin globalSeedDim → E) | GlobalAccepts cast proofs x.1 x.2}) :
    weight (entries cast proofs.flatten) μ = 0 :=
  global_balance cast p proofs formed μ many

omit [DecidableEq E] in
/-- Over the quintic extension of KoalaBear, for at most `2 ^ 40` lookups and at most
seven seed coordinates, the bound is less than a `2 ^ -110` fraction of the pairs. -/
public theorem core_bound (card : Fintype.card E = 2130706433 ^ 5) (n d : Nat)
    (size : n ≤ 2 ^ 40) (dim : d ≤ 7) :
    (n - 1) * ((d + 1) * Fintype.card E ^ d) * 2 ^ 110 < Fintype.card E ^ (d + 1) :=
  bound_quintic card n d size dim

end Formal
