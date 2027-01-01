module

public import Projects.Ziren.ZkmRecursionCore.Proofs.Linked
public import Projects.Ziren.ZkmRecursionCore.Model.LogUp

@[expose] public section

/-! Rows whose memory argument does not balance pass the lookup check on few challenges. -/
namespace Proofs.Ziren.ZkmRecursionCore
open Spec.Ziren Spec.Ziren.Machine zkm_recursion_core zkm_recursion_core.compiler Lib.LogUp Finset

variable {E : Type} [Field E] (cast : Base →+* E)

/-- Two messages differ in one of the eight slots. -/
theorem slots_distinct (k k' : Base × Block Base) (ne : k ≠ k') :
    ∃ i < 2 ^ seedDim, slots cast k i ≠ slots cast k' i := by
  by_cases h : k.1 = k'.1
  · have diff : k.2 ≠ k'.2 := fun e => ne (Prod.ext h e)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp diff
    have e : ∀ c : Base × Block Base, slots cast c (j.val + 2) = cast (c.2 j) := by
      intro c; simp [slots]
    refine ⟨j.val + 2, by have := j.isLt; unfold seedDim; omega, ?_⟩
    rw [e, e]
    exact fun eq => hj (cast.injective eq)
  · exact ⟨1, by unfold seedDim; omega, fun eq => h (cast.injective eq)⟩

theorem entries_weight (r : Row) (k : Base × Block Base) :
    Lib.LogUp.weight (r.entries cast) k = cast (r.net k) := by
  have pos : ∀ xs : List (Access Base),
      ((xs.map fun x => (cast x.mult, (x.addr, x.val))).map
        fun x : E × (Base × Block Base) => if x.2 = k then x.1 else 0).sum =
        cast (Machine.weight xs k) := by
    intro xs
    induction xs with
    | nil => simp [Machine.weight]
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Machine.weight, map_add] at ih ⊢
      rw [ih]
      by_cases h : (x.addr, x.val) = k <;> simp [h]
  have neg : ∀ xs : List (Access Base),
      ((xs.map fun x => (-cast x.mult, (x.addr, x.val))).map
        fun x : E × (Base × Block Base) => if x.2 = k then x.1 else 0).sum =
        -cast (Machine.weight xs k) := by
    intro xs
    induction xs with
    | nil => simp [Machine.weight]
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Machine.weight, map_add, neg_add] at ih ⊢
      rw [ih]
      by_cases h : (x.addr, x.val) = k <;> simp [h]
  rw [Lib.LogUp.weight, Row.entries, List.map_append, List.sum_append, pos, neg, Row.net, map_sub,
    sub_eq_add_neg]

theorem rows_weight (rows : List Row) (k : Base × Block Base) :
    Lib.LogUp.weight (rows.flatMap (Row.entries cast)) k = cast (rows.map fun r => r.net k).sum := by
  induction rows with
  | nil => simp [Lib.LogUp.weight]
  | cons r rows ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, map_add]
    rw [← ih, ← entries_weight]
    simp [Lib.LogUp.weight]

theorem entries_length (rows : List Row) :
    (rows.flatMap (Row.entries cast)).length = lookups rows := by
  induction rows with
  | nil => simp [lookups]
  | cons r rows ih =>
    simp only [lookups, List.map_cons, List.sum_cons] at ih ⊢
    simp [Row.entries, ih]
    omega

/-- Balanced rows pass the lookup check wherever the denominators are nonzero. -/
theorem accepts_balanced (rows : List Row) (balanced : Balanced rows) (α : E)
    (seed : Fin seedDim → E)
    (nz : ∀ x ∈ rows.flatMap (Row.entries cast), denominator cast α seed x.2 ≠ 0) :
    Accepts cast rows α seed :=
  passes_of_balanced _ _ nz fun k => by rw [rows_weight, balanced k, map_zero]

variable [Fintype E] [DecidableEq E]

/-- If the memory argument of the rows does not balance, the lookup check accepts at most
`(n - 1) * 4 * |E| ^ 3` of the `|E| ^ 4` pairs of a challenge and a seed, where `n` is the
number of lookups. -/
theorem accepts_count (rows : List Row) (unbalanced : ¬ Balanced rows) :
    #{x : E × (Fin seedDim → E) | Accepts cast rows x.1 x.2} ≤
      (lookups rows - 1) * (4 * Fintype.card E ^ 3) := by
  have some : ∃ k, Lib.LogUp.weight (rows.flatMap (Row.entries cast)) k ≠ 0 := by
    by_contra none
    refine unbalanced fun k => cast.injective ?_
    rw [← rows_weight, map_zero]
    by_contra nz
    exact none ⟨k, nz⟩
  have bound := card_passes_le seedDim _ (slots cast) (slots_distinct cast) some
  rw [entries_length] at bound
  refine le_trans (card_le_card ?_) bound
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  exact hx

/-- Over the quintic extension of KoalaBear and for at most `2 ^ 32` lookups, unbalanced
rows pass on less than a `2 ^ -120` fraction of the challenges. -/
theorem accepts_quintic (card : Fintype.card E = 2130706433 ^ 5) (rows : List Row)
    (size : lookups rows ≤ 2 ^ 32) (unbalanced : ¬ Balanced rows) :
    #{x : E × (Fin seedDim → E) | Accepts cast rows x.1 x.2} * 2 ^ 120 <
      Fintype.card E ^ 4 := by
  have h := accepts_count cast rows unbalanced
  have big : 2 ^ 32 * 4 * 2 ^ 120 < Fintype.card E := by rw [card]; decide
  have pos : 0 < Fintype.card E ^ 3 := pow_pos Fintype.card_pos 3
  calc _ ≤ (lookups rows - 1) * (4 * Fintype.card E ^ 3) * 2 ^ 120 := Nat.mul_le_mul_right _ h
    _ ≤ 2 ^ 32 * (4 * Fintype.card E ^ 3) * 2 ^ 120 := by gcongr; omega
    _ = Fintype.card E ^ 3 * (2 ^ 32 * 4 * 2 ^ 120) := by ring
    _ < Fintype.card E ^ 3 * Fintype.card E := Nat.mul_lt_mul_of_pos_left big pos
    _ = Fintype.card E ^ 4 := by ring

/-- Satisfying rows that pass the lookup check on more challenges than unbalanced rows
can execute the program on one memory. -/
theorem machine_checked (v : Nat → Base) (rows : List Row) (valid : ∀ r ∈ rows, r.Valid v)
    (once : ((program rows).flatMap Op.outputs).Nodup)
    (few : ((program rows).map Op.demand).sum < KoalaBear.fieldSize)
    (many : (lookups rows - 1) * (4 * Fintype.card E ^ 3) <
      #{x : E × (Fin seedDim → E) | Accepts cast rows x.1 x.2}) :
    ∃ mem : Base → Block Base, ∀ op ∈ program rows, op.holds hash (digest v) mem := by
  by_cases balanced : Balanced rows
  · exact machine_sound v rows valid balanced once few
  · exact absurd (accepts_count cast rows balanced) (Nat.not_le.mpr many)

variable {prog : List Ir} {out : Output}

/-- Satisfying rows that carry a compiled program and pass the lookup check on more
challenges than unbalanced rows can execute every operation on the register values. -/
theorem lowering_checked (h : compile prog = some out)
    (few : out.state.log.length < KoalaBear.fieldSize) (v : Nat → Base) (rows : List Row)
    (valid : ∀ r ∈ rows, r.Valid v) (same : (program rows).Perm out.program)
    (many : (lookups rows - 1) * (4 * Fintype.card E ^ 3) <
      #{x : E × (Fin seedDim → E) | Accepts cast rows x.1 x.2}) :
    ∃ mem : Base → Block Base, (∀ op ∈ out.program, op.holds hash (digest v) mem) ∧
      ∀ ir ∈ prog, ir.holds hash (digest v) (out.values mem) out.live := by
  by_cases balanced : Balanced rows
  · exact lowering_sound h few v rows valid balanced same
  · exact absurd (accepts_count cast rows balanced) (Nat.not_le.mpr many)

end Proofs.Ziren.ZkmRecursionCore
