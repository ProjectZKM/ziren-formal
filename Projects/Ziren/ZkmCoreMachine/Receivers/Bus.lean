import Projects.Ziren.ZkmCoreMachine.Receivers.Model

/-! Lists of bus tuples. -/

namespace ZirenDet.Receivers
open ZirenDet

theorem bus_ones {ρ : Type} {f : ρ → F × List F} {l : List ρ} (h : ∀ x ∈ l, (f x).1 = 1) :
    bus (l.map f) = l.map fun x => (f x).2 := by
  have one : (1 : F).val = 1 := by decide
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx := h x List.mem_cons_self
    have rest := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    unfold bus at rest ⊢
    rw [List.map_cons, List.flatMap_cons, hx, one, rest]
    rfl

theorem bus_flags {ρ : Type} {f : ρ → F × List F} (p : ρ → Bool) {l : List ρ}
    (h : ∀ x ∈ l, (f x).1 = if p x then 1 else 0) :
    bus (l.map f) = (l.filter p).map fun x => (f x).2 := by
  have one : (1 : F).val = 1 := by decide
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx := h x List.mem_cons_self
    have rest := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    unfold bus at rest ⊢
    rw [List.map_cons, List.flatMap_cons, hx, rest, List.filter_cons]
    cases p x
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ZMod.val_zero]
      rfl
    · rw [ite_eq_left rfl, ite_eq_left rfl, one]
      rfl

/-- The tuples of the rows of several shards are the tuples of each shard, one after the other. -/
theorem bus_shards {ι ρ : Type} (shards : List ι) (rows : ι → List ρ) (f : ρ → F × List F) :
    bus ((shards.flatMap rows).map f) = shards.flatMap fun s => bus ((rows s).map f) := by
  unfold bus
  rw [List.map_flatMap, List.flatMap_assoc]

end ZirenDet.Receivers
