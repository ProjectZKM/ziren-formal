module

public import Composition.Ziren.Soundness.Jagged
public import Projects.Ziren.ZkmRecursionCircuit.Spec.Inner

/-!
# The bound for the equations the recursive verifier checks

`Inner` (`Spec/Inner.lean`) is the set of equations the recursive jagged verifier is proved to
check: the batched claim, the two partial sum-checks, the final value of the second sum-check
as the prefix polynomial times the branching-program evaluation, the closing identity
`outer.value = expected * inner.claim`, and the predicate `stacked outer.point expected` that
the stacked opening establishes. This file maps these equations to the checks counted in
`Jagged.lean` and transfers the bound (`inner_count`).

Premises that the theorem states and does not derive:

* `opened`: whenever `stacked point value` holds, `value` is the multilinear evaluation at
  `point` of one fixed table `Q`. This is the soundness of the stacked WHIR opening together
  with the binding of the commitment, idealised as a deterministic statement.
* `geo`: the column layout. The prefix sums are Boolean bit lists of one length, increasing,
  with column heights at most the row cube and the last prefix sum inside the stacked cube.
  The recursive verifier checks field-level versions of these facts (`ChecksOpening`);
  `Layout.lean` derives this premise from them for prefix sums of at most 30 bits.
* the challenges are uniform and independent of the prover's earlier messages (`Prover`,
  `Prover.Fair`, `Transcript`): the interactive protocol, not its Fiat–Shamir transform.
* round messages have at most three coefficients. The extracted equations do not constrain
  the number of coefficients; in the circuit it is fixed by the proof shape.
-/

@[expose] public section
open Finset

namespace Composition.Ziren.Soundness
open Spec.Ziren Spec.Ziren.Jagged Spec.Ziren.Logup

variable {F : Type} [Field F]

/-! ## The multilinear evaluation of the specification -/

theorem zip_map_mul {α : Type} (g : α → F) : ∀ (vs : List F) (V : List α),
    (vs.zip V).map (fun q => q.1 * g q.2) = (vs.zip (V.map g)).map (fun q => q.1 * q.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | v :: vs, a :: V => by
    rw [List.zip_cons_cons, List.map_cons, List.map_cons, List.zip_cons_cons, List.map_cons,
      zip_map_mul g vs V]

theorem zip_sum (f : ℕ → F) : ∀ (M s : ℕ) (vs : List F),
    ((vs.zip ((List.range' s M).map f)).map (fun q => q.1 * q.2)).sum =
      ∑ k ∈ range M, vs.getD k 0 * f (s + k)
  | 0, s, vs => by simp
  | M + 1, s, [] => by simp
  | M + 1, s, v :: vs => by
    have e : ∀ k, f (s + 1 + k) = f (s + (k + 1)) := fun k => by congr 1; omega
    rw [List.range'_succ, List.map_cons, List.zip_cons_cons, List.map_cons, List.sum_cons,
      zip_sum f M (s + 1) vs, sum_range_succ']
    simp only [e, List.getD_cons_succ, List.getD_cons_zero, add_zero]
    exact add_comm _ _

theorem basis_snoc (p : List F) (x : F) (b : Bool) (bits : List Bool) :
    basis (p ++ [x]) (b :: bits) = lit x b * basis p bits := by
  simp [basis, lit]

/-- The Lagrange weights of the specification are the equality weights by index. -/
theorem vertices_basis (p : List F) :
    (vertices p.length).map (basis p) = (List.range (2 ^ p.length)).map (eqNat p) := by
  induction p using List.reverseRecOn with
  | nil => simp [vertices, basis, eqNat]
  | append_singleton p x ih =>
    have l0 : (vertices p.length).map (fun bits => basis (p ++ [x]) (false :: bits)) =
        (List.range (2 ^ p.length)).map (fun B => lit x false * eqNat p B) := by
      simp only [basis_snoc]
      have h := congrArg (List.map fun v => lit x false * v) ih
      simpa only [List.map_map, Function.comp_def] using h
    have l1 : (vertices p.length).map (fun bits => basis (p ++ [x]) (true :: bits)) =
        (List.range (2 ^ p.length)).map (fun B => lit x true * eqNat p B) := by
      simp only [basis_snoc]
      have h := congrArg (List.map fun v => lit x true * v) ih
      simpa only [List.map_map, Function.comp_def] using h
    have pos : 0 < 2 ^ p.length := by positivity
    rw [List.length_append, List.length_singleton, vertices, List.map_append, List.map_map,
      List.map_map]
    simp only [Function.comp_def]
    rw [l0, l1, pow_succ, mul_two, List.range_add, List.map_append, List.map_map]
    congr 1
    · refine List.map_congr_left fun B hB => ?_
      have hB := List.mem_range.mp hB
      simp [eqNat_append, eqNat, Nat.div_eq_of_lt hB, lit, mul_comm]
    · refine List.map_congr_left fun B hB => ?_
      have hB := List.mem_range.mp hB
      have h1 : (2 ^ p.length + B) / 2 ^ p.length = 1 := by
        rw [Nat.add_div_left _ pos, Nat.div_eq_of_lt hB]
      have h2 : eqNat p (2 ^ p.length + B) = eqNat p B := by
        rw [← eqNat_mod, Nat.add_mod_left, eqNat_mod]
      simp [eqNat_append, eqNat, h1, h2, lit, mul_comm]

/-- **The multilinear evaluation of the specification** is the extension by index. -/
theorem multilinear_eq (vs p : List F) :
    multilinear vs p = ∑ k ∈ range (2 ^ p.length), vs.getD k 0 * eqNat p k := by
  unfold multilinear
  refine (congrArg List.sum (List.map_congr_left (g := fun q => q.1 * basis p q.2)
    fun ⟨v, bs⟩ _ => rfl)).trans ?_
  rw [zip_map_mul, vertices_basis, List.range_eq_range', zip_sum]
  simp

theorem sum_getD (xs : List F) (M : ℕ) (h : xs.length ≤ M) (g : ℕ → F) :
    ∑ k ∈ range M, xs.getD k 0 * g k = ∑ k ∈ range xs.length, xs.getD k 0 * g k :=
  (sum_subset (range_subset_range.mpr h) fun k _ hk => by
    have : xs.length ≤ k := by simpa using hk
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none this]).symm

theorem getD_append_zeros (xs : List F) (j k : ℕ) :
    (xs ++ List.replicate j 0).getD k 0 = xs.getD k 0 := by
  by_cases h : k < xs.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · have h' : xs.length ≤ k := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h',
      List.getElem?_eq_none h', List.getElem?_replicate]
    split <;> rfl

theorem equality_bits {N : ℕ} (u : Fin N → Bool) (ρ : Fin N → F) :
    equality (List.ofFn fun j => castB (u j)) (List.ofFn ρ) = ∏ j, lit (ρ j) (u j) := by
  induction N with
  | zero => simp [equality]
  | succ N ih =>
    have h := ih (fun j => u j.succ) (fun j => ρ j.succ)
    unfold equality at h ⊢
    rw [List.ofFn_succ, List.ofFn_succ, List.zip_cons_cons, List.map_cons, List.prod_cons, h,
      Fin.prod_univ_succ]
    congr 1
    cases u 0
    · simp [castB, lit]
    · simp only [castB, lit, ite_true]
      ring

theorem equality_reverse (xs ys : List F) (h : xs.length = ys.length) :
    equality xs.reverse ys.reverse = equality xs ys := by
  unfold equality
  rw [show xs.reverse.zip ys.reverse = (xs.zip ys).reverse from (List.reverse_zipWith h).symm,
    List.map_reverse, List.prod_reverse]

/-! ## The transcript of the recursive verifier -/

def baseBit (b : Bool) : Base := if b then 1 else 0

/-- The prefix-sum rows of the specification, highest bit first, from Boolean bit lists given
    lowest bit first. -/
def bitRows (bits : List (List Bool)) : List (List Base) :=
  bits.map fun l => (l.map baseBit).reverse

theorem cast_baseBit (cast : Base →+* F) (b : Bool) : cast (baseBit b) = castB b := by
  cases b <;> simp [baseBit, castB]

/-- The proof a prover sends on each challenge: the column point, the sum-check rounds with
    their challenges and the claimed indicator value are those of the interactive protocol.
    The remaining fields are unconstrained. -/
structure Transcript {κ m n : ℕ} (P : Prover κ m n F)
    (p : (Fin κ → F) × (Fin m → F) × (Fin (n + n) → F) → Reduction F) : Prop where
  cols : ∀ c, (p c).cols = List.ofFn c.1
  outer : ∀ c, (p c).outer.rounds =
    List.ofFn fun i => (⟨P.outer i c.1 c.2.1 c.2.2, c.2.1 i⟩ : Round F)
  inner : ∀ c, (p c).inner.rounds =
    List.ofFn fun i => (⟨P.inner i c.1 c.2.1 c.2.2, c.2.2 i⟩ : Round F)
  claim : ∀ c, (p c).inner.claim = P.claim c.1 c.2.1

omit [Field F] in
theorem inputPoint_eq {n : ℕ} (row zs : List F) (ρ : Fin (n + n) → F) :
    inputPoint row zs (List.ofFn ρ).reverse =
      ⟨row.reverse, zs, List.ofFn fun j : Fin n => ρ (Fin.natAdd n j),
        List.ofFn fun j : Fin n => ρ (Fin.castAdd n j)⟩ := by
  have len : (List.ofFn ρ).reverse.length / 2 = n := by
    rw [List.length_reverse, List.length_ofFn]; omega
  unfold inputPoint
  rw [len, List.ofFn_add (f := ρ), List.reverse_append, List.take_left' (by simp),
    List.drop_left' (by simp), List.reverse_reverse, List.reverse_reverse]
  rfl

theorem ofFn_ub {n : ℕ} (bd : ℕ → List Bool) (k : ℕ) (h0 : (bd k).length = n)
    (h1 : (bd (k + 1)).length = n) :
    List.ofFn (fun j : Fin (n + n) => castB (E := F) (ub bd n k j)) =
      (bd (k + 1)).map castB ++ (bd k).map castB := by
  have e : (fun j : Fin (n + n) => castB (E := F) (ub bd n k j)) =
      Fin.append (fun j : Fin n => castB ((bd (k + 1))[j.val]?.getD false))
        (fun j : Fin n => castB ((bd k)[j.val]?.getD false)) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [ub, Fin.append_left]
    · simp only [ub, Fin.append_right]
  rw [e, List.ofFn_fin_append, ofFn_getD_castB _ h1, ofFn_getD_castB _ h0]

theorem vectors_eq {n K : ℕ} (cast : Base →+* F) (bits : List (List Bool))
    (hlen : bits.length = K + 1) (lens : ∀ k, k ≤ K → (bits.getD k []).length = n) :
    vectors cast (bitRows bits) = (List.range K).map fun k =>
      (List.ofFn fun j : Fin (n + n) => castB (E := F) (ub (fun k => bits.getD k []) n k j)).reverse := by
  apply List.ext_getElem
  · simp [vectors, windows, bitRows, hlen]
  · intro i h1 h2
    have hi : i < K := by simpa using h2
    have g0 : bits.getD i [] = bits[i]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < bits.length)]
    have g1 : bits.getD (i + 1) [] = bits[i + 1]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i + 1 < bits.length)]
    have cb : (fun b => cast (baseBit b)) = castB (E := F) := funext (cast_baseBit cast)
    simp only [vectors, windows, bitRows, List.getElem_map, List.getElem_zip, List.getElem_tail,
      List.getElem_range]
    rw [ofFn_ub (fun k => bits.getD k []) i (lens i hi.le) (lens (i + 1) hi), g0, g1,
      List.reverse_append, List.map_append, List.map_reverse, List.map_reverse, List.map_map,
      List.map_map]
    simp only [Function.comp_def, cb]

theorem prefix_eq {κ n K : ℕ} (cast : Base →+* F) (bits : List (List Bool))
    (hlen : bits.length = K + 1) (lens : ∀ k, k ≤ K → (bits.getD k []).length = n)
    (hK : K ≤ 2 ^ κ) (zc : Fin κ → F) (ρ : Fin (n + n) → F) :
    prefixPolynomial cast (bitRows bits) (List.ofFn zc) (List.ofFn ρ).reverse =
      ∑ k ∈ range K, eqNat (List.ofFn zc) k *
        ∏ j, lit (ρ j) (ub (fun k => bits.getD k []) n k j) := by
  unfold prefixPolynomial
  rw [vectors_eq cast bits hlen lens, List.map_map, multilinear_eq, List.length_ofFn,
    sum_getD _ _ (by simpa using hK)]
  simp only [List.length_map, List.length_range]
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range.mp hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk), Option.getD_some,
    List.getElem_map, List.getElem_range,
    Function.comp_apply, equality_reverse _ _ (by simp), equality_bits, mul_comm]

theorem claim_eq {κ : ℕ} (vs : List F) (hK : vs.length ≤ 2 ^ κ) (zc : Fin κ → F) :
    multilinear (padCube vs) (List.ofFn zc) = batch vs.length zc (fun k => vs.getD k 0) := by
  unfold padCube batch
  rw [multilinear_eq, List.length_ofFn]
  simp only [getD_append_zeros]
  rw [sum_getD _ _ hK]
  exact sum_congr rfl fun k _ => mul_comm _ _

/-- **The extracted equations imply the counted checks.** -/
theorem inner_accepts {κ m n : ℕ} (cast : Base →+* F) (chip : Bool) (ω : F)
    (stacked : List F → F → Prop) (row : List F) (rs : List (Columns F))
    (bits : List (List Bool)) (lens : ∀ k, k ≤ (entries rs).length → (bits.getD k []).length = n)
    (Q : ℕ → F) (P : Prover κ m n F)
    (p : (Fin κ → F) × (Fin m → F) × (Fin (n + n) → F) → Reduction F) (tr : Transcript P p)
    (opened : ∀ c, stacked (p c).outer.point (p c).expected →
      (p c).expected = mle Q (p c).outer.point)
    (c : (Fin κ → F) × (Fin m → F) × (Fin (n + n) → F))
    (h : Inner cast chip ω (bitRows bits) stacked row rs (p c)) :
    (entries rs).length ≤ 2 ^ κ ∧ 0 < m ∧ 0 < n ∧
    Accepts ω row.reverse (fun k => bits.getD k []) (entries rs).length Q
      (fun k => (entries rs).getD k 0) P c := by
  obtain ⟨hlen, -, -, -, hcols, hclaim, ⟨one, ho, hop⟩, ⟨ine, hi, hip⟩, hiv, hov, hst⟩ := h
  have hlen : bits.length = (entries rs).length + 1 := by simpa [bitRows] using hlen
  have hκ : κ = Nat.clog 2 (entries rs).length := by simpa [tr.cols c] using hcols
  have hK : (entries rs).length ≤ 2 ^ κ := by rw [hκ]; exact Nat.le_pow_clog (by decide) _
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact absurd (by rw [tr.outer c]; rfl) one
    · exact hm
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (by rw [tr.inner c]; rfl) ine
    · exact hn
  have pt : (p c).outer.point = List.ofFn c.2.1 := by
    rw [← hop]
    simp [tr.outer c, List.map_ofFn, Function.comp_def]
  have ipt : (p c).inner.point = (List.ofFn c.2.2).reverse := by
    rw [← hip]
    simp [tr.inner c, List.map_ofFn, Function.comp_def]
  refine ⟨hK, hm, hn, ?_, ?_⟩
  · rw [tr.outer c, hov, opened c hst, pt, tr.claim c, hclaim, tr.cols c, claim_eq _ hK] at ho
    exact ho
  · rw [tr.inner c, tr.claim c, hiv, tr.cols c, pt, ipt] at hi
    change RoundEquations (prefixPolynomial cast (bitRows bits) (List.ofFn c.1)
      (List.ofFn c.2.2).reverse *
        evaluation ω (inputPoint row (List.ofFn c.2.1) (List.ofFn c.2.2).reverse)) _ _ at hi
    rw [prefix_eq cast bits hlen lens hK, inputPoint_eq] at hi
    exact hi

open scoped Classical in
/-- **Soundness of the jagged reduction for the extracted equations.** Fix the row point, the
    column claims `entries rs`, Boolean prefix sums with a valid layout, and a stacked table
    `Q` such that the stacked predicate only accepts true evaluations of `Q`. If some claim
    differs from the evaluation of its column of `Q`, then every fair prover satisfies the
    equations `Inner` of the recursive verifier on at most a `(κ + 2 * m + 4 * n) / |F|`
    fraction of the challenges. -/
theorem inner_count [Fintype F] {κ m n : ℕ} (cast : Base →+* F) (chip : Bool) (ω : F)
    (stacked : List F → F → Prop) (row : List F) (rs : List (Columns F))
    (bits : List (List Bool))
    (geo : Geometry row.reverse (fun k => bits.getD k []) (entries rs).length n m)
    (Q : ℕ → F) (P : Prover κ m n F) (fair : P.Fair)
    (p : (Fin κ → F) × (Fin m → F) × (Fin (n + n) → F) → Reduction F) (tr : Transcript P p)
    (opened : ∀ c, stacked (p c).outer.point (p c).expected →
      (p c).expected = mle Q (p c).outer.point)
    (wrong : ∃ k, k < (entries rs).length ∧
      (entries rs).getD k 0 ≠ colEval ω row.reverse (fun k => bits.getD k []) Q k) :
    #{c | Inner cast chip ω (bitRows bits) stacked row rs (p c)} * Fintype.card F ≤
      (κ + 2 * m + 2 * (n + n)) * Fintype.card F ^ (κ + m + (n + n)) := by
  by_cases ex : ∃ c, Inner cast chip ω (bitRows bits) stacked row rs (p c)
  · obtain ⟨c0, h0⟩ := ex
    obtain ⟨hK, hm, hn, -⟩ :=
      inner_accepts cast chip ω stacked row rs bits geo.len Q P p tr opened c0 h0
    refine (Nat.mul_le_mul_right _ (card_le_card ?_)).trans
      (jagged_count geo hK hm hn Q (fun k => (entries rs).getD k 0) P fair wrong)
    intro c hc
    exact mem_filter.mpr ⟨mem_univ _,
      (inner_accepts cast chip ω stacked row rs bits geo.len Q P p tr opened c
        (mem_filter.mp hc).2).2.2.2⟩
  · have : (univ.filter fun c => Inner cast chip ω (bitRows bits) stacked row rs (p c)) = ∅ :=
      filter_eq_empty_iff.mpr fun c _ hc => ex ⟨c, hc⟩
    rw [this]
    simp

end Composition.Ziren.Soundness
