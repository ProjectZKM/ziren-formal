/-! Exclusive access to a member of a resource pool. -/
namespace Lib.Resource

variable {Row Key UnitId : Type} {rows : List Row}

/-- Lift pairwise ledger separation to arbitrary lookups, in either order. -/
theorem unique_owner (owner : Row → Key) (units : Row → List UnitId)
    {R : Row → Row → Prop} (pairs : rows.Pairwise R)
    (disjoint : ∀ a b, R a b → ∀ g ∈ units a, g ∉ units b)
    {a b : Row} (ha : a ∈ rows) (hb : b ∈ rows)
    {g : UnitId} (ga : g ∈ units a) (gb : g ∈ units b) : owner a = owner b := by
  induction rows with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp pairs
    rcases List.mem_cons.mp ha with rfl | ta <;> rcases List.mem_cons.mp hb with rfl | tb
    · rfl
    · exact (disjoint _ _ (first _ tb) g ga gb).elim
    · exact (disjoint _ _ (first _ ta) g gb ga).elim
    · exact ih rest ta tb

/-- Account for a replacement only once. -/
theorem replace_within {used old fresh cap : Nat} (oldHeld : old ≤ used)
    (budget : used + fresh ≤ cap + old) :
    used - old + fresh ≤ cap := by omega

end Lib.Resource
