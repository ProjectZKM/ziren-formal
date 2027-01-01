module

public import Projects.Ziren.ZkmCoreMachine.Balance.Model
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section

/-! Lookups of the core machine that do not balance pass the lookup checks on few challenges. -/
namespace Ziren.Balance
open Lib.LogUp Finset

variable {B E : Type} [Field B] [Field E] (cast : B →+* E)

/-- A lookup of at most `widest` values fits the table of the shard. -/
theorem seed_fits (widest n : Nat) (h : n ≤ widest) : n + 1 ≤ 2 ^ seedDim widest :=
  le_trans (by omega) (Nat.le_pow_clog (by norm_num) _)

/-- The cross-shard table holds the widest global lookup, as `global_beta_seed_dim` computes. -/
theorem global_seed : globalSeedDim = seedDim globalWidest := by decide

/-- Every global kind has one number of values, which fits the cross-shard table. -/
theorem global_uniform : ∀ t ∈ uniform, t.1 = true →
    t.2.2 + 1 ≤ 2 ^ globalSeedDim ∧ ∀ u ∈ uniform, u.1 = true → u.2.1 = t.2.1 → u.2.2 = t.2.2 := by
  decide

/-- The kinds of the public lookups have one number of values, which these have. -/
theorem public_uniform : ∀ q ∈ publicLookups, q.2.1 ≤ maxKind ∧
    ∀ t ∈ uniform, t.1 = false → t.2.1 = q.2.1 → q.2.2 = t.2.2 := by
  decide

theorem entry_kind (x : Lookup B) : (x.entry cast).2.kind = x.msg.kind := rfl

theorem entry_length (x : Lookup B) : (x.entry cast).2.values.length = x.msg.values.length := by
  simp [Lookup.entry]

theorem entries_length (xs : List (Lookup B)) : (entries cast xs).length = xs.length := by
  simp [entries]

/-- The sums of the global proofs add up to the sum over the lookups of all of them. -/
theorem global_union (proofs : List (List (Lookup B))) (α : E) (seed : Fin globalSeedDim → E) :
    GlobalAccepts cast proofs α seed ↔
      Passes (entries cast proofs.flatten) (denominator α seed) := by
  have sums : (proofs.map fun xs =>
      ((entries cast xs).map fun x => x.1 / denominator α seed x.2).sum).sum =
      ((entries cast proofs.flatten).map fun x => x.1 / denominator α seed x.2).sum := by
    induction proofs with
    | nil => simp [entries]
    | cons xs proofs ih =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, ih]
      simp [entries]
  unfold GlobalAccepts Passes
  rw [sums]
  refine and_congr_left fun _ => ⟨fun h x hx => ?_, fun h xs hxs x hx => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨xs, hxs, hy⟩ := List.mem_flatten.mp hy
    exact h xs hxs _ (List.mem_map_of_mem hy)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact h _ (List.mem_map_of_mem (List.mem_flatten.mpr ⟨xs, hxs, hy⟩))

variable [Fintype E] [DecidableEq E]

/-- The local check enforces the balance of the padded messages of a shard, with no
premise on the lookups. If the lookups whose kind and values fill the table as `v`
have a nonzero total multiplicity for some `v`, the check accepts at most
`(n - 1) * (d + 1) * |E| ^ d` of the `|E| ^ (d + 1)` pairs of a challenge and a seed,
for `n` lookups and `d` seed coordinates. -/
theorem local_count (s : Shard B)
    (unbalanced : ∃ v, weight ((entries cast s.lookups).map fun x =>
      (x.1, x.2.pad (seedDim s.widest))) v ≠ 0) :
    #{x : E × (Fin (seedDim s.widest) → E) | LocalAccepts cast s x.1 x.2} ≤
      (s.lookups.length - 1) * ((seedDim s.widest + 1) * Fintype.card E ^ seedDim s.widest) := by
  have bound := card_passes_padded_le (seedDim s.widest) (entries cast s.lookups) unbalanced
  rw [entries_length] at bound
  refine le_trans (card_le_card ?_) bound
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  exact hx.2

/-- A valid shard that passes the local check on more challenges than unbalanced
lookups can is balanced on every message whose kind has one number of values: the
multiplicities of the lookups that carry the message sum to zero. -/
theorem local_balance (p : Nat) [CharP E p] (big : maxKind < p) (s : Shard B)
    (valid : s.Valid p) (μ : Message E) (one : ∃ n, (false, μ.kind, n) ∈ uniform)
    (many : (s.lookups.length - 1) *
        ((seedDim s.widest + 1) * Fintype.card E ^ seedDim s.widest) <
      #{x : E × (Fin (seedDim s.widest) → E) | LocalAccepts cast s x.1 x.2}) :
    weight (entries cast s.lookups) μ = 0 := by
  by_contra nonzero
  obtain ⟨n, hn⟩ := one
  obtain ⟨x, hx⟩ := card_pos.mp (Nat.zero_lt_of_lt many)
  have tables := (mem_filter.mp hx).2.1
  rw [List.all_eq_true] at tables
  -- Kind, length by kind and fit of every lookup of the shard.
  have facts : ∀ y ∈ s.lookups, y.msg.kind < p ∧
      y.msg.values.length + 1 ≤ 2 ^ seedDim s.widest ∧
      (y.msg.kind = μ.kind → y.msg.values.length = n) := by
    intro y hy
    rcases List.mem_append.mp hy with row | pub
    · obtain ⟨fit, kind, len⟩ := valid.rows y row
      exact ⟨kind, seed_fits _ _ fit, fun e => len _ hn rfl e.symm⟩
    · have mem : (y.send, y.msg.kind, y.msg.values.length) ∈ publicLookups := by
        rw [← valid.publics]
        exact List.mem_map_of_mem (f := fun x : Lookup B =>
          (x.send, x.msg.kind, x.msg.values.length)) pub
      obtain ⟨kind, len⟩ := public_uniform _ mem
      exact ⟨lt_of_le_of_lt kind big, by simpa using tables _ mem,
        fun e => len _ hn rfl e.symm⟩
  have occurs : ∃ y ∈ s.lookups, (y.entry cast).2 = μ := by
    by_contra none
    refine nonzero (weight_absent _ _ fun z hz e => none ?_)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    exact ⟨y, hy, e⟩
  obtain ⟨y, hy, e⟩ := occurs
  obtain ⟨ky, fy, ly⟩ := facts y hy
  have kind : μ.kind = y.msg.kind := by rw [← e]; rfl
  have len : μ.values.length = y.msg.values.length := by rw [← e, entry_length]
  refine nonzero (weight_of_many p _ (entries cast s.lookups) (fun z hz => ?_) μ
    (by rw [kind]; exact ky) (by rw [len]; exact fy) (fun z hz same => ?_)
    (by rw [entries_length]; refine lt_of_lt_of_le many (card_le_card ?_)
        intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        exact hx.2))
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    exact (facts w hw).1
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    rw [entry_length, len, (facts w hw).2.2 same, ly kind.symm]

/-- The cross-shard check enforces the balance of the padded global messages of all
proofs together. -/
theorem global_count (proofs : List (List (Lookup B)))
    (unbalanced : ∃ v, weight ((entries cast proofs.flatten).map fun x =>
      (x.1, x.2.pad globalSeedDim)) v ≠ 0) :
    #{x : E × (Fin globalSeedDim → E) | GlobalAccepts cast proofs x.1 x.2} ≤
      (proofs.flatten.length - 1) * ((globalSeedDim + 1) * Fintype.card E ^ globalSeedDim) := by
  have bound := card_passes_padded_le globalSeedDim (entries cast proofs.flatten) unbalanced
  rw [entries_length] at bound
  refine le_trans (card_le_card ?_) bound
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  exact (global_union cast proofs x.1 x.2).mp hx

/-- Global proofs of formed lookups whose sums add up to zero on more challenges than
unbalanced lookups can are balanced over all proofs together: for every message, the
multiplicities of the global lookups of all shards that carry it sum to zero. -/
theorem global_balance (p : Nat) [CharP E p] (proofs : List (List (Lookup B)))
    (formed : ∀ xs ∈ proofs, ∀ x ∈ xs, GlobalFormed p x) (μ : Message E)
    (many : (proofs.flatten.length - 1) *
        ((globalSeedDim + 1) * Fintype.card E ^ globalSeedDim) <
      #{x : E × (Fin globalSeedDim → E) | GlobalAccepts cast proofs x.1 x.2}) :
    weight (entries cast proofs.flatten) μ = 0 := by
  by_contra nonzero
  have facts : ∀ y ∈ proofs.flatten, y.msg.kind < p ∧
      (true, y.msg.kind, y.msg.values.length) ∈ uniform := by
    intro y hy
    obtain ⟨xs, hxs, hy⟩ := List.mem_flatten.mp hy
    exact formed xs hxs y hy
  have occurs : ∃ y ∈ proofs.flatten, (y.entry cast).2 = μ := by
    by_contra none
    refine nonzero (weight_absent _ _ fun z hz e => none ?_)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    exact ⟨y, hy, e⟩
  obtain ⟨y, hy, e⟩ := occurs
  obtain ⟨ky, uy⟩ := facts y hy
  obtain ⟨fit, unique⟩ := global_uniform _ uy rfl
  have kind : μ.kind = y.msg.kind := by rw [← e]; rfl
  have len : μ.values.length = y.msg.values.length := by rw [← e, entry_length]
  refine nonzero (weight_of_many p _ (entries cast proofs.flatten) (fun z hz => ?_) μ
    (by rw [kind]; exact ky) (by rw [len]; exact fit) (fun z hz same => ?_)
    (by rw [entries_length]; refine lt_of_lt_of_le many (card_le_card ?_)
        intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        exact (global_union cast proofs x.1 x.2).mp hx))
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    exact (facts w hw).1
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    rw [entry_length, len]
    exact unique _ (facts w hw).2 rfl (by rw [← kind]; exact same)

omit [DecidableEq E] in
/-- Over the quintic extension of KoalaBear, for at most `2 ^ 40` lookups and a seed of
at most seven coordinates, the bound is less than a `2 ^ -110` fraction of the pairs. A
shard whose widest lookup has at most 127 values has at most seven coordinates. -/
theorem bound_quintic (card : Fintype.card E = 2130706433 ^ 5) (n d : Nat) (size : n ≤ 2 ^ 40)
    (dim : d ≤ 7) :
    (n - 1) * ((d + 1) * Fintype.card E ^ d) * 2 ^ 110 < Fintype.card E ^ (d + 1) := by
  have big : 2 ^ 40 * 8 * 2 ^ 110 < Fintype.card E := by rw [card]; decide
  have pos : 0 < Fintype.card E ^ d := pow_pos Fintype.card_pos d
  calc _ ≤ 2 ^ 40 * (8 * Fintype.card E ^ d) * 2 ^ 110 := by gcongr <;> omega
    _ = Fintype.card E ^ d * (2 ^ 40 * 8 * 2 ^ 110) := by ring
    _ < Fintype.card E ^ d * Fintype.card E := Nat.mul_lt_mul_of_pos_left big pos
    _ = Fintype.card E ^ (d + 1) := by ring

end Ziren.Balance
