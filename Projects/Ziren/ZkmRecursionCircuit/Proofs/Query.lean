module

public import Projects.Ziren.ZkmRecursionCircuit.Model.Query
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Whir

open Spec.Ziren Spec.Ziren.Whir Spec.Ziren.Jagged zkm_recursion_circuit.whir
open zkm_recursion_circuit.machine
namespace Proofs.Ziren.ZkmRecursionCircuit.Whir

private theorem select_parent (C : CompressPair Base) (node : Digest Base)
    (s : Bool × Digest Base) : selectChain C node s = parent C s node := by
  rcases s with ⟨b,d⟩
  cases b <;> simp [selectChain, parent]

public theorem leaf_iff (H : HashWords Base) (C : CompressPair Base) (bits : List Bool)
    (path : List (Digest Base)) (words : List Base) (root : Digest Base) :
    bindLeaf H C bits path words root ↔ Authenticated H C bits path words root := by
  rw [bindLeaf, Authenticated, pathRoot, List.foldr_reverse]
  have same : selectChain C = fun node step => parent C step node := by
    funext node step
    exact select_parent C node step
  rw [same]
  exact and_congr_right fun _ => funext_iff.symm

variable {E : Type} [Field E]

private theorem exponent (z g : E) (bs : List Bool) :
    expLoop z g bs = z * g ^ index bs := by
  induction bs generalizing z g with
  | nil => simp [expLoop, index]
  | cons b bs ih =>
    rw [expLoop, ih, index, pow_add, pow_mul, pow_two, mul_assoc]
    cases b <;> simp

public theorem repeated_eq (x : E) (n : Nat) :
    repeated x n = (List.range n).map fun i => x^(2^i) := by
  induction n generalizing x with
  | zero => simp [repeated]
  | succ n ih =>
    rw [repeated, ih, List.range_succ_eq_map]
    simp only [List.map_cons, pow_zero, pow_one, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro i _
    rw [pow_succ', pow_mul, pow_two]

public theorem point_eq (g : E) (bs : List Bool) (n : Nat) :
    repeated (expLoop 1 g bs) n = point g bs n := by
  rw [exponent, one_mul, repeated_eq, point]

public theorem virtual_eq (x : E) (width : Nat) (rows : List (List E)) :
    virtualLeaf x width rows = virtual x width rows := by
  unfold virtualLeaf virtual
  apply List.map_congr_left
  intro i _
  simpa only [pow_zero, zero_add] using batch_eq x 0 0 (rows.map fun r => r[i]?.getD 0)

public theorem final_query (g : E) (bs : List Bool) (n : Nat) (leaf challenges poly : List E) :
    checkFinal g bs n leaf challenges poly ↔ FinalQuery g bs n leaf challenges poly := by
  rw [checkFinal, FinalQuery, evaluate_eq, mono_eq, point_eq]

public theorem verify_leaf_iff (h : Hashing E) (src : Source) (last : Bool)
    (width : Nat) (q : Query E) :
    verifyLeaf h src last width q ↔ Valid h src last width q := by
  cases src with
  | initial roots counts =>
    simp only [verifyLeaf, Valid, leaf_iff, eq_comm (a := counts.length)]
  | folded root =>
    unfold verifyLeaf Valid
    cases q.leaves with
    | nil => simp
    | cons l ls => cases ls <;> simp [leaf_iff]

public theorem fold_query (h : Hashing E) (src : Source) (x : E) (challenges : List E)
    (q : Query E) : foldQuery h src x challenges q = answer h src x challenges q := by
  cases src <;> simp only [foldQuery, answer, values, virtual_eq, evaluate_eq]

section Layout
omit [Field E]

private theorem grouped (k : Nat) (bs : List (List Bool)) (ls : List (Leaf E))
    (size : ls.length = bs.length * k) :
    (groupLeaves k bs ls).map Query.bits = bs ∧
    (groupLeaves k bs ls).flatMap Query.leaves = ls ∧
    ∀ q ∈ groupLeaves k bs ls, q.leaves.length = k := by
  induction bs generalizing ls with
  | nil =>
    have : ls = [] := by simpa using size
    simp [groupLeaves, this]
  | cons b bs ih =>
    rw [List.length_cons, Nat.succ_mul] at size
    have tail := ih (ls.drop k) (by rw [List.length_drop, size, Nat.add_sub_cancel])
    simp only [groupLeaves, List.map_cons, List.flatMap_cons, tail.1, tail.2.1,
      List.take_append_drop, List.forall_mem_cons, List.length_take]
    exact ⟨trivial, trivial, min_eq_left (by omega), tail.2.2⟩

private theorem unpack (k : Nat) (qs : List (Query E))
    (size : ∀ q ∈ qs, q.leaves.length = k) :
    (qs.flatMap Query.leaves).length = (qs.map Query.bits).length * k ∧
    groupLeaves k (qs.map Query.bits) (qs.flatMap Query.leaves) = qs := by
  induction qs with
  | nil => simp [groupLeaves]
  | cons q qs ih =>
    obtain ⟨head, rest⟩ := List.forall_mem_cons.mp size
    obtain ⟨len, eq⟩ := ih rest
    have t : (q.leaves ++ qs.flatMap Query.leaves).take k = q.leaves := by
      rw [← head, List.take_left]
    have d : (q.leaves ++ qs.flatMap Query.leaves).drop k = qs.flatMap Query.leaves := by
      rw [← head, List.drop_left]
    simp only [List.flatMap_cons, List.map_cons, List.length_append, len, head,
      List.length_cons, Nat.succ_mul, groupLeaves, t, d, eq]
    exact ⟨Nat.add_comm .., trivial⟩

/-- Each position in a group is the same position as in Rust's flat query-major array. -/
public theorem leaf_position (k : Nat) (bs : List (List Bool)) (ls : List (Leaf E))
    (i j : Nat) (q : Query E) (hi : (groupLeaves k bs ls)[i]? = some q) (hj : j < k) :
    q.leaves[j]? = ls[i * k + j]? := by
  induction bs generalizing ls i with
  | nil => simp [groupLeaves] at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      simp [groupLeaves] at hi
      subst q
      simp [hj]
    | succ i =>
      simp only [groupLeaves, List.getElem?_cons_succ] at hi
      rw [ih (ls.drop k) i hi, List.getElem?_drop, Nat.succ_mul]
      congr 1
      omega

end Layout

public theorem queries_iff (h : Hashing E) (src : Source) (x : E) (g : Base) (n : Nat)
    (rs : List E) (poly : Option (List E)) (raw : Openings E) (out : List (E × List E)) :
    verifyQueries h src x g n rs poly raw out ↔ Queries h src x g n rs poly raw out := by
  have points (bs : List Bool) :
      repeated (h.cast (expLoop 1 g bs)) n = point (h.cast g) bs n := by
    rw [exponent, one_mul, map_pow, repeated_eq, point]
  have last : (match poly with
      | none => True
      | some p => ∀ z ∈ out, z.1 = monoEval p z.2) ↔
      ∀ p, poly = some p → ∀ z ∈ out, z.1 = expansion p z.2 := by
    cases poly <;> simp [mono_eq]
  simp only [verifyQueries, Queries, verify_leaf_iff, fold_query, points]
  constructor
  · rintro ⟨size, ok⟩
    exact ⟨_, grouped _ _ _ size, ok.1, ok.2.1, last.mp ok.2.2⟩
  · rintro ⟨qs, ⟨bits, leaves, size⟩, ok⟩
    obtain ⟨len, eq⟩ := unpack src.stride qs size
    rw [← bits, ← leaves, eq]
    exact ⟨len, ok.1, ok.2.1, last.mpr ok.2.2⟩

end Proofs.Ziren.ZkmRecursionCircuit.Whir
