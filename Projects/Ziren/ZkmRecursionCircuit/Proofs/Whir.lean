module

public import Projects.Ziren.ZkmRecursionCircuit.Model.Whir
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Table
import Mathlib.Tactic.Ring

open Spec.Ziren Spec.Ziren.Whir Spec.Ziren.Logup zkm_recursion_circuit.whir
namespace Proofs.Ziren.ZkmRecursionCircuit.Whir
variable {E : Type} [Field E]

public theorem batch_eq (x : E) (d : Nat) (a : E) (xs : List E) :
    batch x (x^d) a xs = a + powers x d xs := by
  induction xs generalizing a d with
  | nil => simp [batch, powers]
  | cons v vs ih =>
    rw [batch, ← pow_succ, ih, powers, add_assoc, mul_comm v]

public theorem messages_iff (y claim : E) (ms : List (Message E)) :
    foldMessages y claim ms ↔ RoundEquations y claim (ms.map asRound) := by
  induction ms generalizing claim with
  | nil => simp [foldMessages, RoundEquations]
  | cons m ms ih =>
    rw [foldMessages, ih, List.map_cons, RoundEquations]
    have e : powers m.challenge 0 [m.a, m.b, m.c] =
        m.a + m.b*m.challenge + m.c*m.challenge*m.challenge := by simp [powers]; ring
    have s : powers 0 0 [m.a, m.b, m.c] + powers 1 0 [m.a, m.b, m.c] =
        m.a + m.a + m.b + m.c := by simp [powers]; ring
    simp only [asRound, e, s]

private theorem mono_weights (p : List E) :
    p.foldl monoExpand [1] = (vertices p.length).map (monomial p) := by
  induction p using List.reverseRecOn with
  | nil => simp [vertices, monomial]
  | append_singleton p x ih =>
    rw [List.foldl_append, ih, List.length_append, List.length_singleton, vertices,
        List.foldl_cons, List.foldl_nil, monoExpand, List.map_append]
    simp only [List.map_map, Function.comp_def]
    congr 1 <;> apply List.map_congr_left <;> intro bs _ <;> simp [monomial, mul_comm]

private theorem mono_dot (p vs : List E) (bs : List (List Bool)) (a : E) :
    (vs.zip (bs.map (monomial p))).foldl (fun z (v,w) => z + v*w) a =
      a + ((vs.zip bs).map fun (v,b) => v * monomial p b).sum := by
  induction vs generalizing bs a with
  | nil => simp
  | cons v vs ih =>
    cases bs with
    | nil => simp
    | cons b bs => simp [ih, add_assoc]

public theorem mono_eq (vs p : List E) : monoEval vs p = expansion vs p := by
  rw [monoEval, mono_weights, mono_dot, zero_add, expansion]

private theorem lagrange_fold (ps : List (E × E)) (a : E) :
    ps.foldl (fun z (x,y) => z * (x*y + (1-x)*(1-y))) a =
      a * (ps.map fun (x,y) => 1 - x - y + 2*x*y).prod := by
  induction ps generalizing a with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.prod_cons]
    ring

private theorem monomial_fold (ps : List (E × E)) (a : E) :
    ps.foldl (fun z (x,y) => z * (1-y+y*x)) a =
      a * (ps.map fun (x,y) => 1 + y * (x - 1)).prod := by
  induction ps generalizing a with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.prod_cons]
    ring

public theorem term_eq (n f : Nat) (fr poly : List E) (t : Term E) :
    termValue n f fr poly t = contribution n f fr poly t := by
  cases kind : t.kind <;>
    simp only [termValue, contribution, kind, lagrange_fold, monomial_fold, one_mul,
      equality, evaluate_eq, mono_eq]

private theorem terminal_sum (n f : Nat) (fr poly : List E) (ts : List (Term E)) (a : E) :
    ts.foldl (fun z t => z + termValue n f fr poly t) a =
      a + (ts.map (contribution n f fr poly)).sum := by
  induction ts generalizing a with
  | nil => simp
  | cons t ts ih => rw [List.foldl_cons, ih, term_eq, List.map_cons, List.sum_cons, add_assoc]

public theorem terminal_iff (n f : Nat) (fr poly : List E) (ts : List (Term E)) (claim : E) :
    terminalCheck n f fr poly ts claim ↔ Closing n f fr poly ts claim := by
  rw [terminalCheck, terminal_sum, zero_add, Closing]

end Proofs.Ziren.ZkmRecursionCircuit.Whir
