module

public import Composition.Ziren.Ark.Weights
public import Composition.Ziren.Ark.Refinement

/-!
# Weight tables indexed by natural numbers

ArkLib's claim on `m` bits has a weight table on `Fin (2 ^ m)`, and a fold moves it to
`Fin (2 ^ (m - 1))` through casts between equal bit counts. Ziren keeps a list of terms and
evaluates them once, at the end. To compare the two without casts, a table is read here as a
function on `ℕ`:

* `foldN r T` fixes the lowest variable to `r`, as ArkLib's `partialEvalLow` does;
* `gN f p` is the product table of a point `p`: entry `w` is the product over `l` of the factor of
  `p_l` chosen by bit `l` of `w`. With `fK .lagrange` it is the equality table of `p`, and with
  `fK .monomial` the monomial table;
* `contribution_eq`: Ziren's `contribution` of a term is its coefficient times the inner product
  of `poly` with the term's table folded by the challenges drawn since the term was created.
-/

@[expose] public section

open Spec.Ziren Spec.Ziren.Logup Spec.Ziren.Whir Whir Finset

namespace Composition.Ziren.Ark.NatTable

variable {E : Type} [Field E]

/-- Fix the lowest variable of a table to `r`. -/
def foldN (r : E) (T : ℕ → E) : ℕ → E := fun j => (1 - r) * T (2 * j) + r * T (2 * j + 1)

/-- Fold by a list of challenges, oldest first. -/
def foldsN (rs : List E) (T : ℕ → E) : ℕ → E := rs.foldl (fun T r => foldN r T) T

@[simp] theorem foldsN_nil (T : ℕ → E) : foldsN [] T = T := rfl

theorem foldsN_cons (r : E) (rs : List E) (T : ℕ → E) :
    foldsN (r :: rs) T = foldsN rs (foldN r T) := rfl

theorem foldsN_append (a b : List E) (T : ℕ → E) : foldsN (a ++ b) T = foldsN b (foldsN a T) :=
  List.foldl_append ..

theorem foldsN_smul (a : E) : ∀ (rs : List E) (T : ℕ → E),
    foldsN rs (fun j => a * T j) = fun j => a * foldsN rs T j
  | [], _ => rfl
  | r :: rs, T => by
    rw [foldsN_cons, foldsN_cons, ← foldsN_smul a rs]
    congr 1; funext j; simp only [foldN]; ring

theorem foldsN_add : ∀ (rs : List E) (T T' : ℕ → E),
    foldsN rs (fun j => T j + T' j) = fun j => foldsN rs T j + foldsN rs T' j
  | [], _, _ => rfl
  | r :: rs, T, T' => by
    rw [foldsN_cons, foldsN_cons, foldsN_cons, ← foldsN_add rs]
    congr 1; funext j; simp only [foldN]; ring

theorem foldsN_zero : ∀ rs : List E, foldsN rs (fun _ => (0 : E)) = fun _ => 0
  | [] => rfl
  | r :: rs => by
    have h : foldN r (fun _ => (0 : E)) = fun _ => 0 := by funext j; simp [foldN]
    rw [foldsN_cons, h, foldsN_zero rs]

/-- Folding commutes with a weighted sum of tables. -/
theorem foldsN_sum {α : Type} (rs : List E) (c : α → E) (T : α → ℕ → E) : ∀ l : List α,
    foldsN rs (fun j => (l.map fun t => c t * T t j).sum) =
      fun j => (l.map fun t => c t * foldsN rs (T t) j).sum
  | [] => by simpa using foldsN_zero rs
  | t :: l => by
    simp only [List.map_cons, List.sum_cons]
    rw [foldsN_add, foldsN_sum rs c T l, foldsN_smul]

/-- The product table of a point: entry `w` is the product of the factors of the coordinates
    chosen by the bits of `w`, lowest bit first. -/
def gN (f : E → Bool → E) : List E → ℕ → E
  | [], _ => 1
  | x :: p, w => f x (w.testBit 0) * gN f p (w / 2)

theorem gN_eq_prod (f : E → Bool → E) : ∀ (p : List E) (w : ℕ),
    gN f p w = ∏ l ∈ range p.length, f (p.getD l 0) (w.testBit l)
  | [], _ => by simp [gN]
  | x :: p, w => by
    rw [gN, gN_eq_prod f p, List.length_cons, prod_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.testBit_succ]
    ring

theorem foldN_gN (f : E → Bool → E) (r x : E) (p : List E) :
    foldN r (gN f (x :: p)) = fun j => ((1 - r) * f x false + r * f x true) * gN f p j := by
  funext j
  have h0 : (2 * j).testBit 0 = false := by simp [Nat.testBit_zero]
  have h1 : (2 * j + 1).testBit 0 = true := by simp [Nat.testBit_zero]
  have d0 : 2 * j / 2 = j := by omega
  have d1 : (2 * j + 1) / 2 = j := by omega
  simp only [foldN, gN, h0, h1, d0, d1]
  ring

/-- The factor of one fold: the factor of the bound coordinate at the challenge. -/
def step (f : E → Bool → E) (x r : E) : E := (1 - r) * f x false + r * f x true

theorem foldsN_gN (f : E → Bool → E) : ∀ (rs p : List E), rs.length ≤ p.length →
    foldsN rs (gN f p) =
      fun j => (((p.take rs.length).zip rs).map fun (x, r) => step f x r).prod *
        gN f (p.drop rs.length) j
  | [], p, _ => by funext j; simp
  | r :: rs, [], h => by simp at h
  | r :: rs, x :: p, h => by
    rw [foldsN_cons, foldN_gN, foldsN_smul, foldsN_gN f rs p (by simpa using h)]
    funext j
    simp only [List.length_cons, List.take_succ_cons, List.drop_succ_cons, List.zip_cons_cons,
      List.map_cons, List.prod_cons, step]
    ring

/-- The factor of a term's basis. -/
def fK : Basis → E → Bool → E
  | .lagrange => fun x b => if b then x else 1 - x
  | .monomial => fun x b => if b then x else 1

/-- Ziren's vertex sums are inner products with the product table. -/
theorem genSum_eq_gN (f : E → Bool → E) (vs p : List E) (h : vs.length = 2 ^ p.length) :
    Weights.genSum f vs p = ∑ i ∈ range (2 ^ p.length), gN f p i * vs.getD i 0 := by
  rw [Weights.genSum_eq_sum f p vs h]
  exact sum_congr rfl fun i _ => by rw [gN_eq_prod, mul_comm]

/-- **Ziren's `contribution` of a term.** It is the coefficient times the inner product of `poly`
    with the term's table, folded by the challenges after the term was created. -/
theorem contribution_eq (n final : ℕ) (fr poly : List E) (t : Term E)
    (hp : poly.length = 2 ^ final) (hpt : t.point.length = t.vars) (hf : final ≤ t.vars)
    (hl : (fr.drop (n - t.vars)).length = t.vars - final) :
    contribution n final fr poly t =
      t.coeff * ∑ j ∈ range (2 ^ final),
        foldsN (fr.drop (n - t.vars)) (gN (fK t.kind) t.point) j * poly.getD j 0 := by
  obtain ⟨kind, point, coeff, vars⟩ := t
  simp only at hpt hf hl ⊢
  have hk : (List.drop (n - vars) fr).length ≤ point.length := by omega
  have hd : (point.drop (vars - final)).length = final := by simp [hpt]; omega
  have ht : (List.drop (n - vars) fr).take (vars - final) = List.drop (n - vars) fr :=
    List.take_of_length_le (by omega)
  rw [foldsN_gN _ _ _ hk, hl]
  simp only [contribution, ht]
  cases kind
  · simp only [Weights.multilinear_eq, genSum_eq_gN _ _ _ (hp.trans (by rw [hd])), hd, fK,
      equality]
    rw [mul_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_assoc]
    congr 2
    refine congrArg List.prod (List.map_congr_left fun a _ => ?_)
    simp only [step, Bool.false_eq_true, ite_false, ite_true]; ring
  · simp only [Weights.expansion_eq, genSum_eq_gN _ _ _ (hp.trans (by rw [hd])), hd, fK]
    rw [mul_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_assoc]
    congr 2
    refine congrArg List.prod (List.map_congr_left fun a _ => ?_)
    simp only [step, Bool.false_eq_true, ite_false, ite_true]; ring

end Composition.Ziren.Ark.NatTable
