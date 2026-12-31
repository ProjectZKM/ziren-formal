module

public import Projects.Ziren.ZkmRecursionCircuit.Generated.Inner
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Branch
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Prefix
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Reduction

open Spec.Ziren.Jagged Spec.Ziren.Logup zkm_recursion_circuit.jagged
open zkm_recursion_circuit.logup

namespace Proofs.Ziren.ZkmRecursionCircuit
variable {E : Type} [Field E] (cast : Base →+* E)

private theorem chip_value (xs p : List E) : chipValue xs p = equality xs p := by
  rw [chipValue, chip_eq, one_mul, equality]

private theorem window_len {bs : List (List Base)} {n : Nat} (h : Dimensions n bs)
    (w : Window) (hw : w ∈ windows bs) : w.1.length = n ∧ w.2.length = n := by
  obtain ⟨a,b⟩ := w
  obtain ⟨ha,hb⟩ := List.of_mem_zip hw
  exact ⟨h.2 a ha, h.2 b (List.mem_of_mem_tail hb)⟩

public theorem digits_iff {bs : List (List Base)} {n : Nat} (h : Dimensions n bs)
    (point : List E) (hp : point.length = 2*n) :
    chipColumns cast bs point ↔ Digits bs := by
  unfold chipColumns Digits windows
  refine forall_congr' fun w => forall_congr' fun hw => ?_
  obtain ⟨l,r⟩ := window_len h w hw
  have pos := h.1
  have len : (w.1 ++ w.2).length = 2*n := by rw [List.length_append, l, r]; omega
  have mid : (w.1 ++ w.2).length / 2 = w.1.length := by omega
  rw [prefix_chip, mid, List.take_left, end_eq, chip_value, hp, len]
  simp [show 2 ≤ 2*n by omega]

private theorem combine (xs : List (List E)) (cols p : List E) :
    (((zkm_recursion_circuit.logup.weights cols).zip xs).map (fun (w, v) => w * equality v p)).sum =
      multilinear (xs.map (fun v => equality v p)) cols := by
  rw [weights_eq, multilinear]
  generalize vertices cols.length = vs
  induction xs generalizing vs with
  | nil => simp
  | cons x xs ih =>
    cases vs with
    | nil => simp
    | cons v vs => simp [ih, mul_comm (basis cols v)]

private theorem chunks_eq (groups : List E → List (List E)) (ordered : ∀ xs, (groups xs).flatten = xs)
    (xs : List E) : sumChunks groups xs = xs.sum := by
  rw [sumChunks, ← List.sum_flatten, ordered]

public theorem weighted_eq (groups : List E → List (List E)) (ordered : ∀ xs, (groups xs).flatten = xs)
    (chip : Bool) {bs : List (List Base)} {n : Nat} (h : Dimensions n bs)
    (cols point : List E) (hp : point.length = 2*n)
    (reg : chip = false → ∀ y ∈ point, y + y - 1 ≠ 0) :
    weightedPrefixes cast groups chip bs cols point = prefixPolynomial cast bs cols point := by
  have size : ∀ c ∈ (zkm_recursion_circuit.logup.weights cols).zip (vectors cast bs), c.2.length = point.length := by
    rintro ⟨w,xs⟩ hc
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.of_mem_zip hc).2
    obtain ⟨l,r⟩ := window_len h v hv
    simp only [List.length_map, List.length_append, hp, l, r]
    omega
  rw [prefixPolynomial, ← combine]
  simp only [weightedPrefixes, chunks_eq groups ordered]
  cases chip with
  | true => simp only [ite_true, chip_value, vectors, windows]
  | false => exact prefix_shrink point _ size (reg rfl)

public theorem inner_iff (groups : List E → List (List E)) (ordered : ∀ xs, (groups xs).flatten = xs)
    (chip : Bool) (ω : E) (root : IsPrimitiveRoot ω 16)
    {bs : List (List Base)} {n : Nat} (h : Dimensions n bs) (stacked : List E → E → Prop)
    (row : List E) (rs : List (Columns E)) (p : Reduction E) (hp : p.inner.point.length = 2*n)
    (reg : chip = false → ∀ y ∈ p.inner.point, y + y - 1 ≠ 0) :
    verifyInner cast groups chip ω bs stacked row rs p ↔ Inner cast chip ω bs stacked row rs p := by
  rw [verifyInner, Inner, square_eq, digits_iff cast h _ hp, reduction_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun off => ?_
  have b := branch_eq ω root (inputPoint row p.outer.point p.inner.point) off
  simp only [Spec.Ziren.Jagged.Equations, innerEval, innerValue, weighted_eq cast groups ordered chip h _ _ hp reg, inputPoint] at b ⊢
  rw [b]

end Proofs.Ziren.ZkmRecursionCircuit
