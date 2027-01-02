module

public import Composition.Ziren.Ark.FinalCheck
public import ArkLib.ProofSystem.Whir.Weight
public import ArkLib.ProofSystem.Whir.BatchSchedule
public import Projects.Ziren.ZkmRecursionCircuit.Spec.Mixing

/-!
# Bit order and weights: Ziren's `contribution` against ArkLib's folded weights

Ziren's lists of points and values are read as ArkLib tables in one way: list entry `i` is table
entry `i`, and point entry `l` is variable `l`.

* `genSum_eq_sum`: Ziren's `vertices` order puts the most significant bit at the head and pairs it
  with the last point coordinate. Hence `multilinear vs p` and `expansion vs p` give vertex `i`
  the product over `l` of a factor of `p_l` chosen by bit `l` of `i`.
* `multilinear_eq_tableEval`: `multilinear vs p` is ArkLib's `tableEval` of the table of `vs` at
  `p`. Ziren's leaf fold `answer` (`multilinear values challenges`) is therefore ArkLib's
  oldest-first column fold, which binds the lowest row bit first (`partialEvalLow`). Ziren puts
  the column index in the low `ff` variables (`crates/pcs/src/whir/interleaved.rs`), and ArkLib's
  rows are the lowest bits.
* `foldAll` folds a table by a list of challenges, oldest first, each on the lowest bit, as
  ArkLib's scalar round folds a claim weight.
* `contribution_monomial`: for a query term at the power point of `y`, Ziren's `contribution` is
  its coefficient times the inner product of the folded monomial weight of `y` with `poly`.
* `contribution_lagrange`: for an OOD term at `z`, it is the coefficient times the inner product of
  the folded equality weight of `z` with `poly`.
* `termsAt_coeff`: the term coefficients are `ρ^(d+i)`, the coefficients of ArkLib's power batching
  schedule, in the order folded claim, OOD answers, query answers.
-/

@[expose] public section

open Spec.Ziren Spec.Ziren.Logup Spec.Ziren.Whir Whir Finset

namespace Composition.Ziren.Ark.Weights

variable {E : Type} [Field E]

/-! ### Vertex sums -/

/-- The vertex product of Ziren's `basis` and `monomial`, for a factor `f`. -/
def gen (f : E → Bool → E) (p : List E) (bs : List Bool) : E :=
  ((p.reverse.zip bs).map fun (x, b) => f x b).prod

/-- The vertex sum of Ziren's `multilinear` and `expansion`. -/
def genSum (f : E → Bool → E) (vs p : List E) : E :=
  ((vs.zip (vertices p.length)).map fun (v, bs) => v * gen f p bs).sum

theorem multilinear_eq (vs p : List E) :
    multilinear vs p = genSum (fun x b => if b then x else 1 - x) vs p := rfl

theorem expansion_eq (vs p : List E) :
    expansion vs p = genSum (fun x b => if b then x else 1) vs p := rfl

theorem gen_snoc (f : E → Bool → E) (q : List E) (x : E) (b : Bool) (bs : List Bool) :
    gen f (q ++ [x]) (b :: bs) = f x b * gen f q bs := by
  simp [gen, List.reverse_append]

theorem genSum_snoc (f : E → Bool → E) (vs q : List E) (x : E) (hv : 2 ^ q.length ≤ vs.length) :
    genSum f vs (q ++ [x]) =
      f x false * genSum f (vs.take (2 ^ q.length)) q +
        f x true * genSum f (vs.drop (2 ^ q.length)) q := by
  unfold genSum
  rw [List.length_append, List.length_singleton]
  simp only [vertices]
  conv_lhs => rw [← List.take_append_drop (2 ^ q.length) vs]
  rw [List.zip_append (by simp [FinalCheck.vertices_length, hv])]
  rw [List.map_append, List.sum_append, List.zip_map_right, List.zip_map_right, List.map_map,
    List.map_map, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  congr 1
  · refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    simp [gen_snoc]; ring
  · refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    simp [gen_snoc]; ring

/-- **Vertex order.** Vertex `i` gets the factor of `p_l` chosen by bit `l` of `i`. -/
theorem genSum_eq_sum (f : E → Bool → E) (p : List E) : ∀ (vs : List E),
    vs.length = 2 ^ p.length →
    genSum f vs p = ∑ i ∈ range (2 ^ p.length),
      vs.getD i 0 * ∏ l ∈ range p.length, f (p.getD l 0) (i.testBit l) := by
  induction p using List.reverseRecOn with
  | nil =>
    intro vs h
    obtain ⟨v, rfl⟩ : ∃ v, vs = [v] := by
      match vs, h with | [v], _ => exact ⟨v, rfl⟩
    simp [genSum, gen, vertices]
  | append_singleton q x ih =>
    intro vs h
    rw [List.length_append, List.length_singleton] at h
    have h2 : 2 ^ q.length ≤ vs.length := by rw [h, pow_succ]; omega
    rw [genSum_snoc f vs q x h2, ih _ (by simp; omega), ih _ (by simp [h, pow_succ]; omega),
      List.length_append, List.length_singleton, pow_succ, mul_two, sum_range_add, mul_sum,
      mul_sum]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.mp hi
      rw [prod_range_succ]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ite_true,
        Nat.testBit_lt_two_pow hi, List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
      rw [show ∏ l ∈ range q.length, f ((q ++ [x])[l]?.getD 0) (i.testBit l) =
          ∏ l ∈ range q.length, f (q[l]?.getD 0) (i.testBit l) from
        prod_congr rfl fun l hl => by rw [List.getElem?_append_left (mem_range.mp hl)]]
      ring
    · refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.mp hi
      rw [prod_range_succ]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_append_right
        (le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
        Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hi, Bool.not_false]
      rw [show ∏ l ∈ range q.length, f ((q ++ [x])[l]?.getD 0) ((2 ^ q.length + i).testBit l) =
          ∏ l ∈ range q.length, f (q[l]?.getD 0) (i.testBit l) from
        prod_congr rfl fun l hl => by
          rw [List.getElem?_append_left (mem_range.mp hl),
            Nat.testBit_two_pow_add_gt (mem_range.mp hl) i]]
      ring

/-! ### ArkLib tables -/

/-- The table of a list of `2 ^ n` values. -/
def tab (n : ℕ) (vs : List E) : Fin (2 ^ n) → E := fun i => vs.getD i 0

/-- The point of a list. -/
def pt (n : ℕ) (p : List E) : Fin n → E := fun l => p.getD l 0

/-- The inner product of a weight table with a message. -/
def inner {n : ℕ} (T m : Fin (2 ^ n) → E) : E := ∑ j, T j * m j

theorem eqKernel_bitsOf {n : ℕ} (j : Fin (2 ^ n)) (r : Fin n → E) :
    eqKernel (bitsOf j) r = ∏ l : Fin n, if (j : ℕ).testBit l then r l else 1 - r l := by
  unfold eqKernel bitsOf
  refine prod_congr rfl fun l _ => ?_
  rw [finFunctionFinEquiv_symm_apply_val, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one ((j : ℕ) / 2 ^ (l : ℕ)) with h | h <;> simp [h]

/-- **Ziren's `multilinear` is ArkLib's `tableEval`.** -/
theorem multilinear_eq_tableEval (vs p : List E) (h : vs.length = 2 ^ p.length) :
    multilinear vs p = tableEval (tab p.length vs) (pt p.length p) := by
  rw [multilinear_eq, genSum_eq_sum _ p vs h, tableEval, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [eqKernel_bitsOf, mul_comm, ← Fin.prod_univ_eq_prod_range]
  rfl

/-! ### Folding by a list of challenges -/

/-- Fold a table by challenges, oldest first, each on the lowest bit. -/
def foldAll {c : ℕ} : (rs : List E) → (Fin (2 ^ (c + rs.length)) → E) → Fin (2 ^ c) → E
  | [], T => T
  | r :: rs, T => foldAll rs (Whir.partialEvalLow r T)

theorem foldAll_smul {c : ℕ} (a : E) : ∀ (rs : List E) (T : Fin (2 ^ (c + rs.length)) → E),
    foldAll rs (fun j => a * T j) = fun j => a * foldAll rs T j
  | [], T => rfl
  | r :: rs, T => by
    simp only [foldAll]
    rw [← foldAll_smul a rs]
    congr 1; funext j; simp only [Whir.partialEvalLow]; ring

/-- The monomial table of `y`. -/
def monoT (y : E) (n : ℕ) : Fin (2 ^ n) → E := fun w => y ^ (w : ℕ)

/-- ArkLib's monomial weight at `y` has the monomial table. -/
theorem monomial_table (y : E) (n : ℕ) :
    ((ProductEncoding.monomial (Function.Embedding.refl E) n).pointWeight y).table = monoT y n := by
  funext w
  have := ProductEncoding.monomial_enc_apply (Function.Embedding.refl E) (c := n)
    (Pi.single w 1) y
  rw [ProductEncoding.toEvaluableCode_enc_apply, ProductEncoding.evalAt,
    EvaluableWeight.inner] at this
  have hd : (ProductEncoding.monomial (Function.Embedding.refl E) n).dom y = y := rfl
  rw [hd] at this
  simpa [Pi.single_apply, monoT] using this

/-- **Bit order, monomial weight.** Folding the lowest bit by `r` turns the monomial table of `y`
    into `(1 + r (y - 1))` times the monomial table of `y²`. -/
theorem partialEvalLow_monoT (r y : E) (c : ℕ) :
    Whir.partialEvalLow r (monoT y (c + 1)) = fun j => (1 + r * (y - 1)) * monoT (y ^ 2) c j := by
  funext j
  simp only [Whir.partialEvalLow, monoT, pow_succ]
  ring

theorem pows_cons (y : E) (k : ℕ) : FinalCheck.pows y (k + 1) = y :: FinalCheck.pows (y ^ 2) k := by
  simp only [FinalCheck.pows, List.range_succ_eq_map, List.map_cons, List.map_map, pow_zero,
    pow_one, Function.comp_def, pow_succ, pow_mul]
  congr 1
  exact List.map_congr_left fun i _ => by ring

/-- Ziren's fold factor of a query term. -/
def monoFold (head rs : List E) : E := ((head.zip rs).map fun (x, y) => 1 + y * (x - 1)).prod

theorem foldAll_monoT {c : ℕ} : ∀ (rs : List E) (y : E),
    foldAll rs (monoT y (c + rs.length)) =
      fun j => monoFold (FinalCheck.pows y rs.length) rs * monoT (y ^ 2 ^ rs.length) c j
  | [], y => by funext j; simp [foldAll, monoFold, FinalCheck.pows]
  | r :: rs, y => by
    simp only [foldAll, List.length_cons]
    rw [show (monoT y (c + (rs.length + 1))) = monoT y (c + rs.length + 1) from rfl,
      partialEvalLow_monoT, foldAll_smul, foldAll_monoT rs (y ^ 2)]
    funext j
    rw [pows_cons]
    simp only [monoFold, List.zip_cons_cons, List.map_cons, List.prod_cons, ← pow_mul, ← pow_succ']
    ring

theorem pows_take_drop (y : E) (k f : ℕ) :
    (FinalCheck.pows y (k + f)).take k = FinalCheck.pows y k ∧
      (FinalCheck.pows y (k + f)).drop k = FinalCheck.pows (y ^ 2 ^ k) f := by
  constructor
  · simp [FinalCheck.pows, List.range_add]
  · simp only [FinalCheck.pows, List.range_add, List.map_append, List.map_map]
    rw [List.drop_left' (by simp)]
    congr 1; funext i; simp [← pow_mul, pow_add]

/-- **Weights, query terms.** A monomial term at the power point of `y` with `vars = final + k`
    and the `k` challenges `rs` of its folds contributes its coefficient times the inner product of
    the folded monomial weight of `y` with `poly`. -/
theorem contribution_monomial (n final : ℕ) (fr poly : List E) (y a : E) (rs : List E)
    (hp : poly.length = 2 ^ final)
    (hrs : (fr.drop (n - (final + rs.length))).take rs.length = rs) :
    contribution n final fr poly ⟨.monomial, FinalCheck.pows y (rs.length + final), a,
        final + rs.length⟩ =
      a * inner (foldAll (c := final) rs (monoT y (final + rs.length))) (tab final poly) := by
  obtain ⟨h1, h2⟩ := pows_take_drop y rs.length final
  simp only [contribution, Nat.add_sub_cancel_left, h1, h2, hrs,
    FinalCheck.expansion_pows _ final poly hp, foldAll_monoT, inner, tab, monoT]
  rw [mul_sum, mul_sum, Finset.sum_range]
  refine sum_congr rfl fun j _ => ?_
  simp only [monoFold]; ring

/-! ### Equality weights -/

/-- The equality table of a point list. -/
def eqT (n : ℕ) (z : List E) : Fin (2 ^ n) → E := fun w => eqKernel (bitsOf w) (pt n z)

theorem tableEval_eqT {n : ℕ} (z : List E) (r : Fin n → E) :
    tableEval (eqT n z) r = eqKernel (pt n z) r := by
  have := (EvaluableWeight.eq (pt n z)).eval_eq r
  exact this.symm

/-- Two tables with the same multilinear values are equal. -/
theorem table_ext {n : ℕ} {T T' : Fin (2 ^ n) → E} (h : ∀ r, tableEval T r = tableEval T' r) :
    T = T' := by
  funext j; rw [← tableEval_bitsOf T j, ← tableEval_bitsOf T' j, h]

/-- **Bit order, equality weight.** Folding the lowest bit by `a` turns the equality table of
    `z₀ :: z` into the Ziren factor `1 - z₀ - a + 2 z₀ a` times the equality table of `z`. -/
theorem partialEvalLow_eqT (a z0 : E) (z : List E) (c : ℕ) :
    Whir.partialEvalLow a (eqT (c + 1) (z0 :: z)) =
      fun j => (1 - z0 - a + 2 * z0 * a) * eqT c z j := by
  apply table_ext
  intro r
  rw [show (fun j => (1 - z0 - a + 2 * z0 * a) * eqT c z j) = (1 - z0 - a + 2 * z0 * a) • eqT c z
    from rfl, tableEval_partialEvalLow, tableEval_eqT, tableEval_smul, tableEval_eqT]
  simp only [eqKernel, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, pt]
  simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
  ring

theorem foldAll_eqT {c : ℕ} : ∀ (rs z : List E), rs.length ≤ z.length →
    foldAll rs (eqT (c + rs.length) z) =
      fun j => equality (z.take rs.length) rs * eqT c (z.drop rs.length) j
  | [], z, _ => by funext j; simp [foldAll, equality]
  | r :: rs, [], h => by simp at h
  | r :: rs, z0 :: z, h => by
    simp only [foldAll, List.length_cons]
    rw [show eqT (c + (rs.length + 1)) (z0 :: z) = eqT (c + rs.length + 1) (z0 :: z) from rfl,
      partialEvalLow_eqT, foldAll_smul, foldAll_eqT rs z (by simpa using h)]
    funext j
    simp only [List.take_succ_cons, List.drop_succ_cons, equality, List.zip_cons_cons,
      List.map_cons, List.prod_cons]
    ring

/-- **Weights, OOD terms.** A Lagrange term at `z` with `vars = final + k` and the `k` challenges
    `rs` contributes its coefficient times the inner product of the folded equality weight of `z`
    with `poly`. -/
theorem contribution_lagrange (n final : ℕ) (fr poly z : List E) (a : E) (rs : List E)
    (hp : poly.length = 2 ^ final) (hz : z.length = final + rs.length)
    (hrs : (fr.drop (n - (final + rs.length))).take rs.length = rs) :
    contribution n final fr poly ⟨.lagrange, z, a, final + rs.length⟩ =
      a * inner (foldAll (c := final) rs (eqT (final + rs.length) z)) (tab final poly) := by
  have hd : (z.drop rs.length).length = final := by simp [hz]
  simp only [contribution, Nat.add_sub_cancel_left, hrs]
  rw [foldAll_eqT rs z (by omega), multilinear_eq_tableEval poly _ (by rw [hd, hp]), hd]
  simp only [inner, tableEval, eqT, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

/-! ### Batching order -/

/-- The coefficients of `termsAt` are `ρ^d, ρ^(d+1), …`. -/
theorem termsAt_coeff (kind : Basis) (n : ℕ) (ρ : E) : ∀ (d : ℕ) (zs : List (E × List E)),
    (termsAt kind n ρ d zs).map Term.coeff = (List.range zs.length).map fun i => ρ ^ (d + i)
  | _, [] => rfl
  | d, z :: zs => by
    simp only [termsAt, List.map_cons, List.length_cons, List.range_succ_eq_map, add_zero]
    rw [termsAt_coeff kind n ρ (d + 1) zs, List.map_map]
    congr 1
    exact List.map_congr_left fun i _ => by simp [add_assoc, add_comm 1]

/-- **Claim order and exponents.** The new terms of a Ziren level have the coefficients
    `ρ^1, …, ρ^(s+t)`, OOD terms first and then query terms. ArkLib's power schedule gives claim
    `i` the coefficient `ρ^i` (`BatchSchedule.power`), over `[folded claim] ++ OOD claims ++ read
    claims`, so this is the same order with the same exponents. -/
theorem level_coeffs (n : ℕ) (ρ : E) (ood stir : List (E × List E)) :
    (termsAt .lagrange n ρ 1 ood ++ termsAt .monomial n ρ (1 + ood.length) stir).map Term.coeff =
      (List.range (ood ++ stir).length).map fun i => ρ ^ (i + 1) := by
  rw [List.map_append, termsAt_coeff, termsAt_coeff, List.length_append, List.range_add,
    List.map_append, List.map_map]
  congr 1
  · exact List.map_congr_left fun i _ => by rw [add_comm]
  · exact List.map_congr_left fun i _ => by simp only [Function.comp_apply]; ring_nf

/-- ArkLib's power schedule gives claim `i` the coefficient `ρ^i`. -/
theorem power_coeff (t : ℕ) (ρ : E) (i : Fin t) : (BatchSchedule.power E t).coeffs ρ i = ρ ^ (i : ℕ) :=
  rfl

end Composition.Ziren.Ark.Weights
