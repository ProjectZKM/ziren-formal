module

public import Projects.Ziren.ZkmRecursionCircuit.Model.Logup
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Sumcheck
import Mathlib.Tactic.Ring

open Spec.Ziren.Logup zkm_recursion_circuit.logup
namespace Proofs.Ziren.ZkmRecursionCircuit

variable {E : Type} [Field E]

private theorem product_eq (xs : List (E × E)) (a : E) :
    xs.foldl (fun z (x, y) => z * ((1 - x) * (1 - y) + x * y)) a =
    a * (xs.map fun (x, y) => 1 - x - y + 2 * x * y).prod := by
  induction xs generalizing a with
  | nil => simp
  | cons p xs ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.prod_cons]
    ring

public theorem eq_eval (p q : List E) : eqEval p q = equality p q := by
  rw [eqEval, product_eq, one_mul, equality]

public theorem advance_eq (k : Nat) (r : Layer E) : advance k r = reduced k r := by
  simp only [advance, reduced, interpolate, List.append_assoc, List.singleton_append, State.mk.injEq]
  exact ⟨by ring, by ring, trivial⟩

public theorem layer_iff (k : Nat) (s : State E) (r : Layer E) :
    checkLayer k s r ↔ Equations k s r := by
  rw [checkLayer, Equations, sumcheck_iff, eq_eval,
      show s.num * r.mix + s.den = s.den + r.mix * s.num by ring,
      show equality r.point s.point * ((r.n₀ * r.d₁ + r.n₁ * r.d₀) * r.mix + r.d₀ * r.d₁) =
        (r.d₁ * r.d₀ + r.mix * (r.d₀ * r.n₁ + r.d₁ * r.n₀)) * equality r.point s.point by ring]
  exact ⟨fun ⟨c, p, l, v, h⟩ => ⟨h, l, c, p, v⟩, fun ⟨h, l, c, p, v⟩ => ⟨c, p, l, v, h⟩⟩

public theorem layers_iff (k : Nat) (s : State E) (rs : List (Layer E)) (out : State E) :
    verifyLayers k s rs out ↔ Reduction k s rs out := by
  induction rs generalizing s with
  | nil =>
    rw [verifyLayers]
    constructor
    · rintro rfl
      exact .done _
    · intro h
      cases h
      rfl
  | cons r rs ih =>
    rw [verifyLayers, layer_iff, advance_eq, ih]
    constructor
    · exact fun ⟨h, hs⟩ => .next h hs
    · intro h
      cases h with
      | next h hs => exact ⟨h, hs⟩

public theorem reduction_length {k : Nat} {s out : State E} {rs : List (Layer E)}
    (h : Reduction k s rs out) : out.point.length = s.point.length + rs.length := by
  induction h with
  | done => simp
  | @next s r rs out step _ ih =>
    have len := step.2.1
    simp only [reduced, List.length_append, List.length_singleton, List.length_take,
      List.length_drop] at ih
    rw [List.length_cons]
    omega

end Proofs.Ziren.ZkmRecursionCircuit
