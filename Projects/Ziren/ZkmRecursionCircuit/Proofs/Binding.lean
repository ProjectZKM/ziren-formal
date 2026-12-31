module

public import Projects.Ziren.ZkmRecursionCircuit.Model.Binding
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Area

open Spec.Ziren Spec.Ziren.Jagged zkm_recursion_circuit.jagged
namespace Proofs.Ziren.ZkmRecursionCircuit

variable {F : Type} [Field F] (H : HashWords F) (C : CompressPair F)

public theorem round_iff (g : Geometry F) (i : Nat) (x y : Digest F) :
    checkRound H C g i x y ↔ g.widths[i]?.getD [] ≠ [] →
      y = C x (H (encoded (g.rows[i]?.getD []) (g.widths[i]?.getD []))) := by
  unfold checkRound encoded
  dsimp only
  cases g.widths[i]?.getD [] with
  | nil => simp
  | cons a xs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.cons_ne_nil, ne_eq,
      not_false_eq_true, true_implies, List.cons_append]
    exact ⟨fun h => (funext h).symm, fun h j => congrFun h.symm j⟩

private theorem entries_iff (g : Geometry F) (i : Nat) (raw modified : List (Digest F)) :
    bindFrom H C g i (raw.zip modified) ↔
    ∀ (j : Nat) (x y : Digest F), raw[j]? = some x → modified[j]? = some y →
      checkRound H C g (i+j) x y := by
  induction raw generalizing i modified with
  | nil => simp [bindFrom]
  | cons a raw ih =>
    cases modified with
    | nil => simp [bindFrom]
    | cons b modified =>
      rw [List.zip_cons_cons, bindFrom, ih]
      constructor
      · rintro ⟨first, rest⟩ j x y hx hy
        cases j with
        | zero => simp at hx hy; subst x y; exact first
        | succ j =>
          rw [show i + (j + 1) = i + 1 + j by omega]
          exact rest j x y hx hy
      · intro h
        refine ⟨h 0 a b rfl rfl, ?_⟩
        intro j x y hx hy
        rw [show i + 1 + j = i + (j + 1) by omega]
        exact h (j+1) x y hx hy

public theorem binding_iff (g : Geometry F) (raw modified : List (Digest F)) :
    bindRounds H C g raw modified ↔ Bound H C g raw modified := by
  rw [bindRounds, entries_iff, Bound, eq_comm (a := modified.length)]
  simp only [zero_add, round_iff]

end Proofs.Ziren.ZkmRecursionCircuit
