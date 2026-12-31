module

public import Projects.Ziren.ZkmRecursionCircuit.Generated.Mixing
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Query

open Spec.Ziren Spec.Ziren.Whir zkm_recursion_circuit.whir
namespace Proofs.Ziren.ZkmRecursionCircuit.Whir

variable {E : Type} [Field E]

private theorem fold_terms (n : Nat) (rho : E) (kind : Basis)
    (step : MixState E → E × List E → MixState E)
    (step_eq : ∀ s z, step s z =
      ⟨s.claim + s.coeff * z.1, s.coeff * rho, s.terms ++ [⟨kind, z.2, s.coeff, n⟩]⟩)
    (d : Nat) (a : E) (ts : List (Term E)) (zs : List (E × List E)) :
    zs.foldl step ⟨a, rho^d, ts⟩ =
      ⟨a + powers rho d (zs.map Prod.fst), rho^(d + zs.length),
       ts ++ termsAt kind n rho d zs⟩ := by
  induction zs generalizing d a ts with
  | nil => simp [powers, termsAt]
  | cons z zs ih =>
    rw [List.foldl_cons, step_eq, ← pow_succ, ih]
    simp only [List.map_cons, powers, termsAt, List.length_cons, List.append_assoc,
      List.singleton_append, add_assoc, mul_comm z.1]
    rw [Nat.add_comm 1 zs.length]

private theorem split_powers (rho : E) (d : Nat) (xs ys : List E) :
    powers rho d (xs ++ ys) =
      powers rho d xs + powers rho (d + xs.length) ys := by
  induction xs generalizing d with
  | nil => simp [powers]
  | cons x xs ih =>
    rw [List.cons_append, powers, ih, powers, List.length_cons, add_assoc]
    rw [Nat.add_comm 1 xs.length, add_assoc]

/-- Both loops advance the same coefficient and append to the same list. -/
public theorem mix_eq (n : Nat) (rho a : E) (ts : List (Term E))
    (ood stir : List (E × List E)) :
    mix n rho a ts ood stir = mixed n rho a ts ood stir := by
  have left := fold_terms n rho .lagrange (oodStep n rho) (fun _ _ => rfl) 1 a ts ood
  rw [pow_one] at left
  rw [mix, left, fold_terms n rho .monomial (stirStep n rho) (fun _ _ => rfl)]
  simp only [mixed, List.map_append, split_powers, List.length_map, List.length_append, add_assoc]

end Proofs.Ziren.ZkmRecursionCircuit.Whir
