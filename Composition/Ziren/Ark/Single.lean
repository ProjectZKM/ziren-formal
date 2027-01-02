module

public import Composition.Ziren.Ark.NatTable
public import Composition.Ziren.Ark.Eval
public import Composition.Ziren.Ark.DomainId
public import Projects.Ziren.ZkmRecursionCircuit.Spec.WhirRounds

/-!
# Single-commitment refinement: Ziren's opening equations against ArkLib's WHIR verifier

For one commitment, `batch_iff` relates Ziren's `Batch` to the acceptance of ArkLib's
`oracleVerifier (whir (whirSpec' monomialEncoder P))` on the encoded transcript.

* `enc` encodes a `Schedule` and the committed words `Words P` as the moves of ArkLib's run. A
  sum-check message `(a, b, c)` becomes ArkLib's `(a, b + 2 a)`; `c` is dropped.
* `Shaped` says that the schedule has the shape of the parameters `P`: the lengths, the sampled
  bits within the domain, and each domain equal to the powers of Ziren's generator of that round.
* `Binding` is Merkle binding, as a hypothesis: each authenticated opening shows a column of the
  word that ArkLib's verifier reads. It is not proved here.
* `Side` is what Ziren checks and ArkLib's oracle verifier does not: `p(0) + p(1) = σ` for each
  sum-check message, and the Merkle authentication of each opening buffer.

`rounds_iff` is the induction over the levels. Its invariant `Inv` links Ziren's list of terms to
ArkLib's weight table: the table is the sum of the terms' tables, each folded by the challenges
drawn since the term was created (`termsN`).
-/

@[expose] public section

open Spec.Ziren Spec.Ziren.Logup Spec.Ziren.Whir Whir Whir.ACFY24 Finset
open Interactive Interactive.Choreo
open Composition.Ziren.Ark.Interleaved Composition.Ziren.Ark.NatTable Composition.Ziren.Ark.Eval

namespace Composition.Ziren.Ark.Single

variable {F : Type} [Field F]

/-! ### Lists and powers -/

theorem sum_pow_getD {α : Type} (ρ : F) (g : α → F) (dflt : α) : ∀ (d : ℕ) (L : List α),
    ∑ i : Fin L.length, ρ ^ (d + i) * g (L.getD i dflt) = powers ρ d (L.map g)
  | d, [] => by simp [powers]
  | d, a :: L => by
    show ∑ i : Fin (L.length + 1), _ = _
    rw [Fin.sum_univ_succ, List.map_cons, powers, ← sum_pow_getD ρ g dflt (d + 1) L]
    simp only [Fin.val_zero, add_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
    congr 1
    · ring
    · exact sum_congr rfl fun i _ => by ring_nf

theorem powers_append (ρ : F) : ∀ (d : ℕ) (a b : List F),
    powers ρ d (a ++ b) = powers ρ d a + powers ρ (d + a.length) b
  | d, [], b => by simp [powers]
  | d, x :: a, b => by
    simp only [List.cons_append, powers, powers_append ρ (d + 1) a b, List.length_cons]
    rw [show d + 1 + a.length = d + (a.length + 1) by omega, add_assoc]

theorem ofFn_getD {α β : Type} (L : List α) (s : ℕ) (h : L.length = s) (d : α) (f : α → β) :
    List.ofFn (fun i : Fin s => f (L.getD i d)) = L.map f := by
  subst h
  have : (fun i : Fin L.length => f (L.getD i d)) = f ∘ L.get := by
    funext i; simp [List.getD_eq_getElem?_getD]
  rw [this, ← List.map_ofFn, List.ofFn_get]

theorem finRange_map_getD {α β : Type} (L : List α) (s : ℕ) (h : L.length = s) (d : α)
    (f : α → β) : (List.finRange s).map (fun i : Fin s => f (L.getD i d)) = L.map f := by
  rw [← ofFn_getD L s h d f, List.ofFn_eq_map]

theorem map_eq_ofFn_get {α β : Type} (g : α → β) (rs : List α) :
    rs.map g = List.ofFn fun i => g (rs.get i) :=
  calc rs.map g = (List.ofFn rs.get).map g := by rw [List.ofFn_get]
    _ = List.ofFn (g ∘ rs.get) := List.map_ofFn ..

theorem flatMap_single {α β : Type} (l : List α) (f : α → β) :
    l.flatMap (fun x => [f x]) = l.map f := by
  induction l <;> simp [*]

theorem zip_map_self {α β : Type} (l : List α) (f : α → β) :
    l.zip (l.map f) = l.map fun x => (x, f x) := by
  induction l <;> simp [*]

/-! ### ArkLib tables read on `ℕ` -/

/-- The weight `W` has the table `N` on its `2 ^ m` entries. -/
def Rep {m : ℕ} (W : EvaluableWeight F m) (N : ℕ → F) : Prop := ∀ j : Fin (2 ^ m), W.table j = N j

theorem rep_cast {m m' : ℕ} (h : m = m') (cl : LinearClaim F m) (N : ℕ → F) :
    Rep (cl.cast h).weight N ↔ Rep cl.weight N := by subst h; rfl

theorem value_cast {m m' : ℕ} (h : m = m') (cl : LinearClaim F m) :
    (cl.cast h).value = cl.value := by subst h; rfl

theorem rep_partialEvalLow {m : ℕ} (W : EvaluableWeight F (m + 1)) (N : ℕ → F) (r : F)
    (h : Rep W N) : Rep (W.partialEvalLow r) (foldN r N) := by
  intro j
  have h' : ∀ j, W.table j = N j := h
  simp only [EvaluableWeight.partialEvalLow, Whir.partialEvalLow, foldN, h']

/-- The equality weight of a point has the product table of the Lagrange factor. -/
theorem eq_table {κ : ℕ} (z : List F) (hz : z.length = κ) :
    Rep (EvaluableWeight.eq (Weights.pt κ z)) (gN (fK .lagrange) z) := by
  intro j
  show eqKernel (bitsOf j) (Weights.pt κ z) = _
  rw [Weights.eqKernel_bitsOf, gN_eq_prod, hz, ← Fin.prod_univ_eq_prod_range]
  rfl

/-- The column weight of the monomial code at `x` has the product table of the monomial factor
    at the power point of `D x`. -/
theorem mono_table {n κ : ℕ} (D : Fin (2 ^ n) ↪ F) (x : Fin (2 ^ n)) :
    Rep ((icode monomialEncoder D κ).colWeight x)
      (gN (fK .monomial) (FinalCheck.pows (D x) κ)) := by
  intro j
  rw [gN_eq_prod, FinalCheck.pows_length, ← Fin.prod_univ_eq_prod_range]
  show ∏ l, (ProductEncoding.monomial D κ).bitFactor (finFunctionFinEquiv.symm j l) l (D x) = _
  refine prod_congr rfl fun l _ => ?_
  have hv := finFunctionFinEquiv_symm_apply_val j l
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hg : (FinalCheck.pows (D x) κ).getD l 0 = D x ^ 2 ^ (l : ℕ) := by
    simp [FinalCheck.pows, List.getD_eq_getElem?_getD]
  rw [hg]
  generalize finFunctionFinEquiv.symm j l = e at hv
  simp only [ProductEncoding.bitFactor, ProductEncoding.monomial, fK, ← hv]
  fin_cases e <;> simp [Matrix.one_apply]

/-! ### The folding loop on encoded messages -/

section Fold
variable [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] {c : ℕ}

/-- The transcript of a folding loop of `k` scalar rounds, from a list of messages and
    challenges. A short list is padded with zeros. -/
def foldTr : (k : ℕ) → List ((F × F) × F) →
    OracleTranscript (foldLoopSpec (FoldingRound.scalar F ι c) k)
  | 0, _ => ⟨⟩
  | k + 1, l => ⟨PUnit.unit, (l.headD ((0, 0), 0)).1, (l.headD ((0, 0), 0)).2, foldTr k l.tail⟩

/-- The history of a list of challenges. -/
def histOf (ι : Type) [Fintype ι] (c : ℕ) (rs : List F) :
    List ((FoldingRound.scalar F ι c).PreChal × (FoldingRound.scalar F ι c).Chal) :=
  rs.map fun r => ((PUnit.unit : PUnit.{1}), r)

/-- **The folding loop on encoded messages.** The weight is folded by the challenges, the value
    follows ArkLib's claim chain `arkFold`, and the history gets the challenges. -/
theorem foldLoop_enc : ∀ (k : ℕ) (l : List ((F × F) × F)), l.length = k →
    ∀ (s : FoldStmt (FoldingRound.scalar F ι c) (k + c)) (N : ℕ → F), Rep s.claim.weight N →
      Rep (foldLoopEval _ k s (foldTr k l)).claim.weight (foldsN (l.map Prod.snd) N) ∧
      (foldLoopEval _ k s (foldTr k l)).claim.value = Refinement.arkFold s.claim.value l ∧
      (foldLoopEval _ k s (foldTr k l)).history = s.history ++ histOf ι c (l.map Prod.snd)
  | 0, [], _, s, N, hN => by
    refine ⟨?_, ?_, ?_⟩
    · exact (rep_cast _ _ _).mpr hN
    · exact value_cast _ _
    · exact (List.append_nil _).symm
  | k + 1, x :: l, hl, s, N, hN => by
    have ih := foldLoop_enc k l (by simpa using hl)
      ⟨(FoldingRound.scalar F ι c).updateClaim PUnit.unit x.2 x.1
        (s.claim.cast (Nat.add_right_comm k 1 c)), s.history ++ histOf ι c [x.2]⟩
      (foldN x.2 N)
      (rep_partialEvalLow _ _ _ ((rep_cast _ _ _).mpr hN))
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨h1, ?_, ?_⟩
    · refine h2.trans ?_
      show Refinement.arkFold (scalarFoldValue (s.claim.cast _).value x.2 x.1.1 x.1.2) l = _
      rw [value_cast]
      rfl
    · refine h3.trans ?_
      rw [List.append_assoc]
      rfl
  | k + 1, [], hl, _, _, _ => by simp at hl

/-- The scalar fold of a column by a list of challenges is Ziren's leaf fold. -/
theorem foldList_eq (z : F) (rs : List F) {k : ℕ} (hk : rs.length = k)
    (col : Fin (2 ^ k) → F) :
    (FoldingRound.scalar F ι c).foldList z (histOf ι c rs) col =
      multilinear (List.ofFn col) rs := by
  subst hk
  have h := FoldingRound.scalar_foldList (ι := ι) (c := c) z rs.get col
  have e : histOf ι c rs = List.ofFn fun i => ((PUnit.unit : PUnit.{1}), rs.get i) :=
    map_eq_ofFn_get (fun r => ((PUnit.unit : PUnit.{1}), r)) rs
  refine (congrArg (fun hs => (FoldingRound.scalar F ι c).foldList z hs col) e).trans
    (h.trans ?_)
  rw [Whir.foldColumn, Weights.multilinear_eq_tableEval _ _ (by simp)]
  congr 1 <;> funext i <;> simp [Weights.tab, Weights.pt, List.getD_eq_getElem?_getD]

end Fold

/-! ### The encoded moves of a level -/

section Level
variable [Fintype F] [DecidableEq F] {k n : ℕ}

/-- The position of a list of sampled bits, least significant first. -/
def posOf (n : ℕ) (bits : List Bool) : Fin (2 ^ n) :=
  ⟨Spec.Ziren.Whir.index bits % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩

/-- The out-of-domain points of a layer. -/
def zOf (κ s : ℕ) (ood : List (F × List F)) : Fin s → Fin κ → F :=
  fun i => Weights.pt κ (ood.getD i (0, [])).2

/-- The out-of-domain answers of a layer. -/
def ansOf (s : ℕ) (ood : List (F × List F)) : Fin s → Fin 1 → F :=
  fun i _ => (ood.getD i (0, [])).1

/-- The positions of the sampled indices. -/
def posFn (n t : ℕ) (idx : List (List Bool)) : Fin t → Fin (2 ^ n) :=
  fun i => posOf n (idx.getD i [])

/-- Ziren's leaf folds of the oracle's columns at the sampled indices. -/
def reads (o : Fin (2 ^ n) → Fin (2 ^ k) → F) (rs : List F) (idx : List (List Bool)) : List F :=
  idx.map fun b => multilinear (List.ofFn (o (posOf n b))) rs

/-- The read claim of the monomial code at sampled bits. -/
def readClaim {κ : ℕ} (D : Fin (2 ^ n) ↪ F)
    (hist : List ((FoldingRound.scalar F (Fin (2 ^ n)) κ).PreChal ×
      (FoldingRound.scalar F (Fin (2 ^ n)) κ).Chal))
    (o : Fin (2 ^ n) → Fin (2 ^ k) → F) (b : List Bool) : LinearClaim F κ :=
  ⟨(icode monomialEncoder D κ).colWeight (posOf n b),
    (FoldingRound.scalar F (Fin (2 ^ n)) κ).foldList (D (posOf n b)) hist (o (posOf n b))⟩

theorem readClaims_enc {κ : ℕ} (D : Fin (2 ^ n) ↪ F)
    (st : ReadStmt (FoldingRound.scalar F (Fin (2 ^ n)) κ)) (o : Fin (2 ^ n) → Fin (2 ^ k) → F)
    (idx : List (List Bool)) (hp : st.positions = idx.map (posOf n)) :
    readClaims (icode monomialEncoder D κ) st
        (readValues (⇑(monomialEncoder.enc D κ).dom) st fun i => o (st.positions.get i)) =
      idx.map (readClaim D st.history o) := by
  unfold readClaims readValues
  rw [← map_eq_ofFn_get (fun x => (FoldingRound.scalar F (Fin (2 ^ n)) κ).foldList
    ((monomialEncoder.enc D κ).dom x) st.history (o x)) st.positions, zip_map_self, hp,
    List.map_map, List.map_map]
  rfl

theorem levelClaims_enc {k' c' : ℕ} (D : Fin (2 ^ n) ↪ F) (s t : ℕ)
    (fs : FoldStmt (FoldingRound.scalar F (Fin (2 ^ n)) (k' + c')) (k' + c'))
    (o : Fin (2 ^ n) → Fin (2 ^ k) → F) (ood : List (F × List F)) (idx : List (List Bool))
    (hs : ood.length = s) (ht : idx.length = t) :
    levelClaims monomialEncoder D s t fs o (zOf (k' + c') s ood) (ansOf s ood) (posFn n t idx) =
      fs.claim :: (ood.map (fun z => ⟨EvaluableWeight.eq (Weights.pt (k' + c') z.2), z.1⟩) ++
        idx.map (readClaim D fs.history o)) := by
  unfold levelClaims readOut
  rw [readClaims_enc D _ o idx (ofFn_getD idx t ht [] (posOf n))]
  simp only [levelRead, List.cons_append, List.nil_append, List.cons.injEq, true_and,
    List.append_cancel_right_eq]
  rw [← finRange_map_getD ood s hs (0, [])
    (fun z => (⟨EvaluableWeight.eq (Weights.pt (k' + c') z.2), z.1⟩ : LinearClaim F (k' + c')))]
  simp only [oodBlockClaims, oodClaims, zOf, ansOf, List.length_cons, List.length_nil,
    List.ofFn_succ, List.ofFn_zero, List.getD_eq_getElem?_getD]
  exact flatMap_single _ _

omit [Fintype F] [DecidableEq F] in
theorem combine_power {m : ℕ} (T : ℕ) (L : List (LinearClaim F m)) (hL : L.length = T) (ρ : F)
    (g : LinearClaim F m → F) :
    ∑ i : Fin T, ρ ^ (i : ℕ) * g (LinearClaim.nth L i) = powers ρ 0 (L.map g) := by
  subst hL
  have h := sum_pow_getD ρ g LinearClaim.zero 0 L
  simp only [zero_add] at h
  exact h

omit [Fintype F] [DecidableEq F] in
theorem D_posOf (D : Fin (2 ^ n) ↪ F) (g : F) (hD : ∀ i : Fin (2 ^ n), D i = g ^ (i : ℕ))
    (b : List Bool) (hb : b.length ≤ n) : D (posOf n b) = g ^ Spec.Ziren.Whir.index b := by
  rw [hD, posOf]
  congr 1
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (DomainId.index_lt b)
    (Nat.pow_le_pow_right (by norm_num) hb))

/-- **The batched claim of a level on encoded moves.** Its table adds, to the folded table, the
    tables of the out-of-domain points and of the query points with the coefficients
    `ρ, ρ², …`, and its value adds the answers with the same coefficients. -/
theorem levelOut_enc {k' c' : ℕ} (D : Fin (2 ^ n) ↪ F) (s t : ℕ)
    (fs : FoldStmt (FoldingRound.scalar F (Fin (2 ^ n)) (k' + c')) (k' + c'))
    (o : Fin (2 ^ n) → Fin (2 ^ k) → F) (ood : List (F × List F)) (idx : List (List Bool))
    (hs : ood.length = s) (ht : idx.length = t) (ρ : F) (N : ℕ → F)
    (hN : Rep fs.claim.weight N) (rs : List F)
    (hh : fs.history = histOf (Fin (2 ^ n)) (k' + c') rs) (hk : rs.length = k)
    (hz : ∀ z ∈ ood, z.2.length = k' + c') (g : F) (hD : ∀ i : Fin (2 ^ n), D i = g ^ (i : ℕ))
    (hb : ∀ b ∈ idx, b.length ≤ n) :
    Rep (levelOut monomialEncoder D s t fs o (zOf (k' + c') s ood) (ansOf s ood)
        (posFn n t idx) ρ).weight
      (fun j => N j + powers ρ 1 (ood.map (fun z => gN (fK .lagrange) z.2 j) ++
        idx.map (fun b => gN (fK .monomial) (point g b (k' + c')) j))) ∧
    (levelOut monomialEncoder D s t fs o (zOf (k' + c') s ood) (ansOf s ood)
        (posFn n t idx) ρ).value =
      fs.claim.value + powers ρ 1 (ood.map Prod.fst ++ reads o rs idx) := by
  have hL := levelClaims_enc D s t fs o ood idx hs ht
  have hlen := length_levelClaims monomialEncoder D s t fs o (zOf (k' + c') s ood) (ansOf s ood)
    (posFn n t idx)
  constructor
  · intro j
    refine (combine_power _ _ hlen ρ (fun cl => cl.weight.table j)).trans ?_
    rw [hL]
    simp only [List.map_cons, List.map_append, List.map_map, powers, pow_zero, mul_one, zero_add]
    rw [hN j]
    congr 3
    · exact List.map_congr_left fun z hz' => eq_table z.2 (hz z hz') j
    · refine List.map_congr_left fun b hb' => ?_
      simp only [Function.comp_apply, readClaim]
      rw [mono_table D (posOf n b) j, D_posOf D g hD b (hb b hb')]
      rfl
  · refine (combine_power _ _ hlen ρ (fun cl => cl.value)).trans ?_
    rw [hL]
    simp only [List.map_cons, List.map_append, List.map_map, powers, pow_zero, mul_one, zero_add,
      reads]
    congr 3
    refine List.map_congr_left fun b _ => ?_
    simp only [Function.comp_apply, readClaim]
    rw [hh, foldList_eq _ rs hk]

/-- The read claims of the closing stage on encoded positions. -/
theorem closeClaims_enc {c : ℕ} (D : Fin (2 ^ n) ↪ F) (t : ℕ)
    (fs : FoldStmt (FoldingRound.scalar F (Fin (2 ^ n)) c) c)
    (o : Fin (2 ^ n) → Fin (2 ^ k) → F) (idx : List (List Bool)) (ht : idx.length = t) :
    closeClaims monomialEncoder D t fs o (posFn n t idx) = idx.map (readClaim D fs.history o) := by
  unfold closeClaims readOut
  rw [readClaims_enc D _ o idx (ofFn_getD idx t ht [] (posOf n))]
  rfl

end Level

/-! ### Ziren's terms as one table -/

section Terms

/-- The table of Ziren's term list after the challenges `done`, out of `N` variables: each term's
    product table, folded by the challenges drawn since the term was created, times its
    coefficient. -/
def termsN (N : ℕ) (done : List F) (ts : List (Term F)) : ℕ → F :=
  fun j => (ts.map fun t =>
    t.coeff * foldsN (done.drop (N - t.vars)) (gN (fK t.kind) t.point) j).sum

theorem termsN_append (N : ℕ) (done rs : List F) (ts : List (Term F))
    (h : ∀ t ∈ ts, N - t.vars ≤ done.length) :
    termsN N (done ++ rs) ts = foldsN rs (termsN N done ts) := by
  unfold termsN
  rw [foldsN_sum]
  funext j
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  rw [List.drop_append_of_le_length (h t ht), foldsN_append]

theorem termsN_app (N : ℕ) (done : List F) (ts ts' : List (Term F)) (j : ℕ) :
    termsN N done (ts ++ ts') j = termsN N done ts j + termsN N done ts' j := by
  simp [termsN]

theorem termsAt_sum (N m : ℕ) (done : List F) (hd : done.length + m = N) (kind : Basis) (ρ : F)
    (j : ℕ) : ∀ (d : ℕ) (zs : List (F × List F)),
    termsN N done (termsAt kind m ρ d zs) j = powers ρ d (zs.map fun z => gN (fK kind) z.2 j)
  | _, [] => by simp [termsN, termsAt, powers]
  | d, z :: zs => by
    have ih := termsAt_sum N m done hd kind ρ j (d + 1) zs
    unfold termsN at ih ⊢
    simp only [termsAt, List.map_cons, List.sum_cons, powers, ih]
    rw [show N - m = done.length by omega, List.drop_length, foldsN_nil, mul_comm]

theorem mem_termsAt (kind : Basis) (m : ℕ) (ρ : F) : ∀ (d : ℕ) (zs : List (F × List F)) (t : Term F),
    t ∈ termsAt kind m ρ d zs → t.vars = m ∧ ∃ z ∈ zs, t.point = z.2
  | _, [], t, h => by simp [termsAt] at h
  | d, z :: zs, t, h => by
    simp only [termsAt, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨rfl, z, by simp, rfl⟩
    · obtain ⟨h1, z', hz', h2⟩ := mem_termsAt kind m ρ (d + 1) zs t h
      exact ⟨h1, z', by simp [hz'], h2⟩

/-- The link between Ziren's state `(claim, ts)` and ArkLib's claim on `m` bits, after the
    challenges `done` out of `N` variables. -/
structure Inv (N m : ℕ) (done : List F) (ts : List (Term F)) (cl : LinearClaim F m) (claim : F) :
    Prop where
  rep : Rep cl.weight (termsN N done ts)
  val : cl.value = claim
  len : done.length + m = N
  wf : ∀ t ∈ ts, t.point.length = t.vars ∧ m ≤ t.vars ∧ t.vars ≤ N

theorem sum_swap (ts : List (Term F)) (s : Finset ℕ) (c : Term F → F) (A : Term F → ℕ → F)
    (p : ℕ → F) :
    (ts.map fun t => c t * ∑ j ∈ s, A t j * p j).sum =
      ∑ j ∈ s, (ts.map fun t => c t * A t j).sum * p j := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, ih, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [List.map_cons, List.sum_cons]
    ring

/-- **Ziren's closing equation is ArkLib's direct sum.** -/
theorem closing_iff (N c : ℕ) (fr poly : List F) (ts : List (Term F)) (y : F)
    (hp : poly.length = 2 ^ c) (hfr : fr.length + c = N)
    (wf : ∀ t ∈ ts, t.point.length = t.vars ∧ c ≤ t.vars ∧ t.vars ≤ N) :
    Closing N c fr poly ts y ↔
      ∑ j : Fin (2 ^ c), termsN N fr ts j * poly.getD j 0 = y := by
  unfold Closing
  rw [Fin.sum_univ_eq_sum_range (fun j => termsN N fr ts j * poly.getD j 0)]
  have h : ts.map (contribution N c fr poly) = ts.map fun t =>
      t.coeff * ∑ j ∈ range (2 ^ c),
        foldsN (fr.drop (N - t.vars)) (gN (fK t.kind) t.point) j * poly.getD j 0 :=
    List.map_congr_left fun t ht => by
      obtain ⟨h1, h2, h3⟩ := wf t ht
      exact contribution_eq N c fr poly t hp h1 h2 (by rw [List.length_drop]; omega)
  rw [h, sum_swap]
  rfl

end Terms

/-! ### Ziren's queries under Merkle binding -/

section Queries

/-- Some packing of the opening buffer authenticates against the source. -/
def Auth (h : Hashing F) (src : Source) (last : Bool) (width : ℕ) (raw : Openings F) : Prop :=
  ∃ qs, Packed src raw qs ∧ ∀ q ∈ qs, Valid h src last width q

/-- **Merkle binding, as a hypothesis.** Every authenticated opening of the source shows the
    column of the word `o` at the sampled position. For the first source the shown values are
    the combination by `x` of the opened rows. -/
def Binds (h : Hashing F) (x : F) (src : Source) (last : Bool) (k n : ℕ)
    (o : Fin (2 ^ n) → Fin (2 ^ k) → F) (raw : Openings F) : Prop :=
  ∀ qs, Packed src raw qs → (∀ q ∈ qs, Valid h src last (2 ^ k) q) →
    ∀ q ∈ qs, values h src x (2 ^ k) q = List.ofFn (o (posOf n q.bits))

/-- Under binding, Ziren's queries hold exactly when the buffer authenticates, the outputs are
    the leaf folds of the word's columns, and the final comparison holds. -/
theorem queries_iff (h : Hashing F) (x : F) (src : Source) (g : Jagged.Base) (m : ℕ) (rs : List F)
    (poly : Option (List F)) (raw : Openings F) (out : List (F × List F)) {k n : ℕ}
    (o : Fin (2 ^ n) → Fin (2 ^ k) → F) (hk : rs.length = k)
    (hb : Binds h x src poly.isSome k n o raw) :
    Queries h src x g m rs poly raw out ↔
      Auth h src poly.isSome (2 ^ k) raw ∧
      out = raw.indices.map (fun b =>
        (multilinear (List.ofFn (o (posOf n b))) rs, point (h.cast g) b m)) ∧
      ∀ p, poly = some p → ∀ z ∈ out, z.1 = expansion p z.2 := by
  subst hk
  have key : ∀ qs, Packed src raw qs → (∀ q ∈ qs, Valid h src poly.isSome (2 ^ rs.length) q) →
      qs.map (fun q => (answer h src x rs q, point (h.cast g) q.bits m)) =
        raw.indices.map (fun b =>
          (multilinear (List.ofFn (o (posOf n b))) rs, point (h.cast g) b m)) := by
    intro qs hp hv
    rw [← hp.1, List.map_map]
    refine List.map_congr_left fun q hq => ?_
    simp only [Function.comp_apply, answer, hb qs hp hv q hq]
  constructor
  · rintro ⟨qs, hp, hv, ho, hf⟩
    exact ⟨⟨qs, hp, hv⟩, ho.trans (key qs hp hv), hf⟩
  · rintro ⟨⟨qs, hp, hv⟩, ho, hf⟩
    exact ⟨qs, hp, hv, ho.trans (key qs hp hv).symm, hf⟩

end Queries

/-! ### The encoder and the refinement -/

section Main
variable [Fintype F] [DecidableEq F]

/-- A layer with no moves, for a schedule with too few layers. -/
def emptyLayer : Whir.Layer F := ⟨[], fun _ => 0, 0, [], ⟨[], []⟩, 0⟩

/-- A Ziren sum-check message and its challenge as ArkLib's scalar round. The third coefficient
    is dropped: the sum check determines it. -/
def encM (m : Message F) : (F × F) × F := (Refinement.encode m, m.challenge)

omit [Fintype F] [DecidableEq F] in
theorem encM_eq : (fun m : Message F => (Refinement.encode m, m.challenge)) = encM := rfl

omit [Fintype F] [DecidableEq F] in
theorem map_encM_snd (ms : List (Message F)) :
    (ms.map encM).map Prod.snd = ms.map Message.challenge := by
  rw [List.map_map]; rfl

/-- The committed words after the first: one per level. -/
def Words : {k c n : ℕ} → IParams F k c n → Type
  | _, _, _, .close _ _ => PUnit
  | _, _, _, @IParams.level _ _ _ k' _ _ n' _ _ rest => (Fin (2 ^ n') → Fin (2 ^ k') → F) × Words rest

/-- **The encoder.** The moves of ArkLib's run for a Ziren schedule and the committed words. -/
def enc (tr : Schedule F) : {k c n : ℕ} → (P : IParams F k c n) → List (Whir.Layer F) → Words P →
    IData P
  | k, _, n, .close _ t, _, _ =>
    ⟨foldTr k (tr.messages.map encM), fun i => tr.poly.getD i 0, posFn n t tr.openings.indices⟩
  | _, _, _, @IParams.level _ _ k k' c' n _ _ p rest, ls, w =>
    (⟨foldTr k ((ls.headD emptyLayer).messages.map encM), w.1,
      zOf (k' + c') p.ood (ls.headD emptyLayer).ood, ansOf p.ood (ls.headD emptyLayer).ood,
      posFn n p.queries (ls.headD emptyLayer).openings.indices, (ls.headD emptyLayer).rho⟩,
     enc tr rest ls.tail w.2)

/-- **The schedule has the shape of the parameters.** Lengths agree, the sampled bits fit the
    domain, and each domain is the powers of Ziren's generator for that round. -/
def Shaped (h : Hashing F) (gen : ℕ → Jagged.Base) (tr : Schedule F) :
    {k c n : ℕ} → IParams F k c n → List (Whir.Layer F) → ℕ → Prop
  | k, c, n, .close D t, ls, rate =>
    ls = [] ∧ tr.messages.length = k ∧ tr.finalLog = c ∧ tr.poly.length = 2 ^ c ∧
    tr.openings.indices.length = t ∧ (∀ b ∈ tr.openings.indices, b.length ≤ n) ∧
    ∀ i : Fin (2 ^ n), D i = h.cast (gen (c + rate)) ^ (i : ℕ)
  | _, _, _, @IParams.level _ _ k k' c' n _ D p rest, ls, rate =>
    ∃ l ls', ls = l :: ls' ∧ l.messages.length = k ∧ l.ood.length = p.ood ∧
      (∀ z ∈ l.ood, z.2.length = k' + c') ∧ l.openings.indices.length = p.queries ∧
      (∀ b ∈ l.openings.indices, b.length ≤ n) ∧
      (∀ i : Fin (2 ^ n), D i = h.cast (gen (k' + c' + rate)) ^ (i : ℕ)) ∧
      Shaped h gen tr rest ls' l.nextRate

/-- **Merkle binding for the run**: every source binds to its word. -/
def Binding (h : Hashing F) (tr : Schedule F) : {k c n : ℕ} → (P : IParams F k c n) →
    List (Whir.Layer F) → Words P → Source → (Fin (2 ^ n) → Fin (2 ^ k) → F) → Prop
  | k, _, n, .close _ _, _, _, src, o => Binds h tr.lambda src true k n o tr.openings
  | _, _, _, @IParams.level _ _ k _ _ n _ _ _ rest, ls, w, src, o =>
    Binds h tr.lambda src false k n o (ls.headD emptyLayer).openings ∧
    Binding h tr rest ls.tail w.2 (.folded (ls.headD emptyLayer).nextRoot) w.1

/-- **What Ziren checks and ArkLib's oracle verifier does not.** Each sum-check message passes
    its sum check against the running claim, and each opening buffer authenticates against its
    source. -/
def Side (h : Hashing F) (tr : Schedule F) : {k c n : ℕ} → (P : IParams F k c n) →
    List (Whir.Layer F) → Words P → Source → (Fin (2 ^ n) → Fin (2 ^ k) → F) → F → Prop
  | k, _, _, .close _ _, _, _, src, _, claim =>
    Refinement.Checks claim tr.messages ∧ Auth h src true (2 ^ k) tr.openings
  | _, _, _, @IParams.level _ _ k _ _ _ _ _ _ rest, ls, w, src, o, claim =>
    Refinement.Checks claim (ls.headD emptyLayer).messages ∧
    Auth h src false (2 ^ k) (ls.headD emptyLayer).openings ∧
    Side h tr rest ls.tail w.2 (.folded (ls.headD emptyLayer).nextRoot) w.1
      (Refinement.arkFold claim ((ls.headD emptyLayer).messages.map encM) +
        powers (ls.headD emptyLayer).rho 1 ((ls.headD emptyLayer).ood.map Prod.fst ++
          reads o ((ls.headD emptyLayer).messages.map Message.challenge)
            (ls.headD emptyLayer).openings.indices))

omit [Field F] [Fintype F] [DecidableEq F] in
theorem folds_cons (l : Whir.Layer F) (ls : List (Whir.Layer F)) (ms : List (Message F)) :
    folds (l :: ls) ms = l.messages.map Message.challenge ++ folds ls ms := by
  simp [folds]

omit [Fintype F] [DecidableEq F] in
theorem shaped_length (h : Hashing F) (gen : ℕ → Jagged.Base) (tr : Schedule F) :
    ∀ {k c n : ℕ} (P : IParams F k c n) (ls : List (Whir.Layer F)) (rate : ℕ),
      Shaped h gen tr P ls rate →
        (folds ls tr.messages).length + tr.finalLog = k + c ∧ tr.poly.length = 2 ^ tr.finalLog
  | k, c, n, .close D t, ls, rate, hs => by
    obtain ⟨rfl, h1, h2, h3, -⟩ := hs
    simp [folds, h1, h2, h3]
  | _, _, _, @IParams.level _ _ k k' c' n _ D p rest, ls, rate, hs => by
    obtain ⟨l, ls', rfl, h1, -, -, -, -, -, hr⟩ := hs
    obtain ⟨ih, ih2⟩ := shaped_length h gen tr rest ls' l.nextRate hr
    refine ⟨?_, ih2⟩
    rw [folds_cons, List.length_append, List.length_map, h1]
    omega


/-- **The rounds, stage by stage.** From a Ziren state linked to an ArkLib claim, Ziren's
    remaining round equations hold exactly when its extra checks hold and ArkLib accepts the
    encoded moves. -/
theorem rounds_iff (h : Hashing F) (gen : ℕ → Jagged.Base) (tr : Schedule F) (N : ℕ) :
    ∀ {k c n : ℕ} (P : IParams F k c n) (ls : List (Whir.Layer F)) (w : Words P) (src : Source)
      (rate : ℕ) (o : Fin (2 ^ n) → Fin (2 ^ k) → F) (claim : F) (ts : List (Term F))
      (cl : LinearClaim F (k + c)) (done : List F),
      Shaped h gen tr P ls rate → Binding h tr P ls w src o → Inv N (k + c) done ts cl claim →
      done ++ folds ls tr.messages = folds tr.layers tr.messages →
      (Rounds h gen N tr ls src rate claim ts ↔
        Side h tr P ls w src o claim ∧ Accepts monomialEncoder P (enc tr P ls w) cl o)
  | k, c, n, .close D t, ls, w, src, rate, o, claim, ts, cl, done, hs, hb, inv, hd => by
    obtain ⟨rfl, h1, h2, h3, h4, h5, h6⟩ := hs
    have hrs : (tr.messages.map Message.challenge).length = k := by simpa using h1
    obtain ⟨f1, f2, f3⟩ := foldLoop_enc (ι := Fin (2 ^ n)) (c := c) k (tr.messages.map encM)
      (by simpa using h1) ⟨cl, []⟩ _ inv.rep
    rw [map_encM_snd] at f1 f3
    rw [List.nil_append] at f3
    replace f2 := f2.trans (congrArg (Refinement.arkFold · _) inv.val)
    have hd' : folds tr.layers tr.messages = done ++ tr.messages.map Message.challenge := by
      rw [← hd]; simp [folds]
    have hq := fun out => queries_iff h tr.lambda src (gen (tr.finalLog + rate)) tr.finalLog
      (tr.messages.map Message.challenge) (some tr.poly) tr.openings out (k := k) (n := n) o
      hrs hb
    have hc := fun y => closing_iff N c (done ++ tr.messages.map Message.challenge) tr.poly ts y
      h3 (by rw [List.length_append, hrs]; have := inv.len; omega)
      (fun t ht => ⟨(inv.wf t ht).1, by have := (inv.wf t ht).2.1; omega, (inv.wf t ht).2.2⟩)
    have hfin : ∀ (W : EvaluableWeight F c) (T : ℕ → F), Rep W T →
        W.inner (finalTable (fun i : Fin (2 ^ c + 0) => tr.poly.getD i 0)) =
          ∑ j : Fin (2 ^ c), T j * tr.poly.getD j 0 := fun W T hT =>
      Finset.sum_congr rfl fun j _ => by rw [hT j]; rfl
    have hread : ∀ b ∈ tr.openings.indices,
        ((readClaim D (histOf (Fin (2 ^ n)) c (tr.messages.map Message.challenge)) o b).Holds
            (finalTable (fun i : Fin (2 ^ c + 0) => tr.poly.getD i 0)) ↔
          multilinear (List.ofFn (o (posOf n b))) (tr.messages.map Message.challenge) =
            expansion tr.poly (point (h.cast (gen (tr.finalLog + rate))) b tr.finalLog)) := by
      intro b hb'
      show ((icode monomialEncoder D c).colWeight (posOf n b)).inner _ =
        (FoldingRound.scalar F (Fin (2 ^ n)) c).foldList _ _ _ ↔ _
      rw [hfin _ _ (mono_table D (posOf n b)), foldList_eq _ _ hrs,
        D_posOf D _ h6 b (h5 b hb'), h2, FinalCheck.point_eq_pows, Weights.expansion_eq,
        genSum_eq_gN _ _ _ (by rw [FinalCheck.pows_length]; exact h3), FinalCheck.pows_length,
        Fin.sum_univ_eq_sum_range (fun j => gN (fK .monomial)
          (FinalCheck.pows (h.cast (gen (c + rate)) ^ Spec.Ziren.Whir.index b) c) j *
            tr.poly.getD j 0)]
      exact eq_comm
    show (∃ y answers, _ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ (AllHold _ _ ∧ LinearClaim.Holds _ _)
    simp only [h2, Option.isSome_some] at hq hread
    simp only [Refinement.roundEquations_iff, hq, h2, hd', hc, encM_eq, enc]
    rw [closeClaims_enc D t _ o tr.openings.indices h4, f3]
    unfold AllHold LinearClaim.Holds
    rw [hfin _ _ f1, f2, termsN_append N done _ ts
      (fun t ht => by have := inv.len; have := (inv.wf t ht).2.1; omega)]
    constructor
    · rintro ⟨y, answers, ⟨c1, rfl⟩, ⟨a1, rfl, a3⟩, cz⟩
      refine ⟨⟨c1, a1⟩, ?_, cz⟩
      intro cl' hcl
      obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hcl
      exact (hread b hb').mpr
        (a3 tr.poly rfl _ (List.mem_map.mpr ⟨b, hb', rfl⟩))
    · rintro ⟨⟨c1, a1⟩, a3, cz⟩
      refine ⟨_, _, ⟨c1, rfl⟩, ⟨a1, rfl, ?_⟩, cz⟩
      intro p hp z hz
      obtain rfl := Option.some.inj hp
      obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hz
      exact (hread b hb').mp (a3 _ (List.mem_map.mpr ⟨b, hb', rfl⟩))
  | _, _, _, @IParams.level _ _ k k' c' n n' D p rest, ls, w, src, rate, o, claim, ts, cl, done,
      hs, hb, inv, hd => by
    obtain ⟨l, ls', rfl, h1, h2, h3, h4, h5, h6, hr⟩ := hs
    obtain ⟨hb1, hb2⟩ := hb
    have hrs : (l.messages.map Message.challenge).length = k := by simpa using h1
    have hrem := (shaped_length h gen tr rest ls' l.nextRate hr).1
    obtain ⟨f1, f2, f3⟩ := foldLoop_enc (ι := Fin (2 ^ n)) (c := k' + c') k (l.messages.map encM)
      (by simpa using h1) ⟨cl, []⟩ _ inv.rep
    rw [map_encM_snd] at f1 f3
    rw [List.nil_append] at f3
    replace f2 := f2.trans (congrArg (Refinement.arkFold · _) inv.val)
    have hq := fun out => queries_iff h tr.lambda src
      (gen ((folds ls' tr.messages).length + tr.finalLog + rate))
      ((folds ls' tr.messages).length + tr.finalLog)
      (l.messages.map Message.challenge) none l.openings out (k := k) (n := n) o hrs hb1
    obtain ⟨g1, g2⟩ := levelOut_enc (k := k) D p.ood p.queries
      (foldLoopEval (FoldingRound.scalar F (Fin (2 ^ n)) (k' + c')) k ⟨cl, []⟩
        (foldTr k (l.messages.map encM)))
      o l.ood l.openings.indices h2 h4 l.rho _ f1 (l.messages.map Message.challenge)
      f3 hrs h3 _ h6 h5
    have hlen := inv.len
    set answers : List (F × List F) := l.openings.indices.map (fun b =>
      (multilinear (List.ofFn (o (posOf n b))) (l.messages.map Message.challenge),
        point (h.cast (gen (k' + c' + rate))) b (k' + c'))) with hans
    have hcl : (l.ood ++ answers).map Prod.fst = l.ood.map Prod.fst ++
        reads o (l.messages.map Message.challenge) l.openings.indices := by
      rw [List.map_append, hans, List.map_map]
      rfl
    have inv' : Inv N (k' + c') (done ++ l.messages.map Message.challenge)
        (ts ++ termsAt .lagrange (k' + c') l.rho 1 l.ood ++
          termsAt .monomial (k' + c') l.rho (1 + l.ood.length) answers)
        (levelOut monomialEncoder D p.ood p.queries
          (foldLoopEval (FoldingRound.scalar F (Fin (2 ^ n)) (k' + c')) k ⟨cl, []⟩
            (foldTr k (l.messages.map encM)))
          o (zOf (k' + c') p.ood l.ood) (ansOf p.ood l.ood) (posFn n p.queries l.openings.indices)
          l.rho)
        (Refinement.arkFold claim (l.messages.map encM) +
          powers l.rho 1 ((l.ood ++ answers).map Prod.fst)) := by
      have hdl : (done ++ l.messages.map Message.challenge).length + (k' + c') = N := by
        rw [List.length_append, hrs]; omega
      refine ⟨?_, ?_, hdl, ?_⟩
      · intro j
        rw [g1 j]
        beta_reduce
        rw [termsN_app, termsN_app, termsAt_sum N _ _ hdl, termsAt_sum N _ _ hdl,
          termsN_append N done _ ts
            (fun t ht => by have := (inv.wf t ht).2.1; omega),
          powers_append, List.length_map, ← add_assoc]
        congr 2
        rw [hans, List.map_map]
        rfl
      · rw [g2, f2, hcl]
      · intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · rcases List.mem_append.mp ht with ht | ht
          · exact ⟨(inv.wf t ht).1, by have := (inv.wf t ht).2.1; omega, (inv.wf t ht).2.2⟩
          · obtain ⟨e1, z, hz, e2⟩ := mem_termsAt _ _ _ _ _ _ ht
            exact ⟨by rw [e1, e2, h3 z hz], by omega, by omega⟩
        · obtain ⟨e1, z, hz, e2⟩ := mem_termsAt _ _ _ _ _ _ ht
          obtain ⟨b, -, rfl⟩ := List.mem_map.mp hz
          exact ⟨by rw [e1, e2]; simp [point], by omega, by omega⟩
    have ih := rounds_iff h gen tr N rest ls' w.2 (.folded l.nextRoot) l.nextRate w.1 _ _ _ _ hr
      hb2 inv' (by rw [List.append_assoc, ← folds_cons]; exact hd)
    rw [hcl] at ih
    show (∃ y answers, _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _) ∧ _
    simp only [Refinement.roundEquations_iff, hq, Option.isSome_none, encM_eq]
    rw [hrem]
    constructor
    · rintro ⟨y, out, ⟨c1, rfl⟩, ⟨a1, rfl, -⟩, rd⟩
      rw [hcl] at rd
      obtain ⟨s1, s2⟩ := ih.mp rd
      exact ⟨⟨c1, a1, s1⟩, s2⟩
    · rintro ⟨⟨c1, a1, s1⟩, s2⟩
      refine ⟨_, _, ⟨c1, rfl⟩, ⟨a1, rfl, fun p hp => by cases hp⟩, ?_⟩
      rw [hcl]
      exact ih.mpr ⟨s1, s2⟩

/-- ArkLib's input claim for a Ziren opening: the equality weight of the point, with the
    combination by `lambda` of the claimed values. -/
def inputClaim (m : ℕ) (lambda : F) (point b : List F) : LinearClaim F m :=
  ⟨EvaluableWeight.eq (Weights.pt m point), powers lambda 0 b⟩

/-- **Single-commitment refinement.** For one commitment and under Merkle binding, Ziren's
    opening equations hold exactly when its sum checks and Merkle authentications hold and
    ArkLib's WHIR oracle verifier accepts the encoded transcript. -/
theorem batch_iff (h : Hashing F) (gen : ℕ → Jagged.Base) (tr : Schedule F) {k c n : ℕ}
    (P : IParams F k c n) (w : Words P) (o : Fin (2 ^ n) → Fin (2 ^ k) → F)
    (root : Digest Jagged.Base) (point b : List F)
    (hs : Shaped h gen tr P tr.layers tr.firstRate) (hp : point.length = k + c)
    (hb : Binding h tr P tr.layers w (.initial [root] [b.length]) o) :
    Batch h gen tr [root] point [b] ↔
      Side h tr P tr.layers w (.initial [root] [b.length]) o (powers tr.lambda 0 b) ∧
      ((oracleVerifier (whir (whirSpec' monomialEncoder P))).verifyWith
        (inputClaim (k + c) tr.lambda point b)
        (toView _ (toTr monomialEncoder P (enc tr P tr.layers w)))
        (o, viewMessages _ (toTr monomialEncoder P (enc tr P tr.layers w)))).isSome := by
  obtain ⟨hl, hpoly⟩ := shaped_length h gen tr P tr.layers tr.firstRate hs
  have inv : Inv point.length (k + c) [] [⟨.lagrange, point, 1, point.length⟩]
      (inputClaim (k + c) tr.lambda point b) (powers tr.lambda 0 b) := by
    refine ⟨?_, rfl, by simpa using hp.symm, ?_⟩
    · intro j
      rw [inputClaim, eq_table point hp j]
      simp [termsN]
    · intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact ⟨rfl, hp.ge, le_rfl⟩
  have hr := rounds_iff h gen tr point.length P tr.layers w (.initial [root] [b.length])
    tr.firstRate o _ _ _ [] hs hb inv rfl
  rw [verify_iff, ← hr]
  unfold Batch LayoutOK
  simp [hl, hp, hpoly]

end Main

/-! ### A small instance

One sum-check round, no queries, a final polynomial of one coefficient. The hypotheses of
`batch_iff` hold for it, and Ziren's equations reduce to the sum check and one closing equation. -/

namespace Tiny
variable {F : Type} [Field F]

/-- The domain of one point. -/
def D : Fin (2 ^ 0) ↪ F :=
  ⟨fun _ => 1, fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩

/-- One closing stage with one fold and no query. -/
def P : IParams F 1 0 0 := .close D 0

/-- The schedule: one message and the final coefficient `q`. -/
def tr (lam q : F) (m : Message F) : Schedule F := ⟨lam, 0, [], [m], ⟨[], []⟩, 0, [q]⟩

theorem shaped (h : Hashing F) (gen : ℕ → Jagged.Base) (lam q : F) (m : Message F) :
    Shaped h gen (tr lam q m) P (tr lam q m).layers (tr lam q m).firstRate := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by simp [tr], fun i => ?_⟩
  simp [D]

theorem binding (h : Hashing F) (lam q : F) (m : Message F) (root : Digest Jagged.Base)
    (o : Fin (2 ^ 0) → Fin (2 ^ 1) → F) :
    Binding h (tr lam q m) P (tr lam q m).layers PUnit.unit (.initial [root] [1]) o := by
  intro qs hp _ q' hq
  have : qs = [] := by simpa [tr] using hp.1
  simp [this] at hq

theorem side_iff (h : Hashing F) (lam q v : F) (m : Message F) (root : Digest Jagged.Base)
    (o : Fin (2 ^ 0) → Fin (2 ^ 1) → F) :
    Side h (tr lam q m) P (tr lam q m).layers PUnit.unit (.initial [root] [1]) o
      (powers lam 0 [v]) ↔ 2 * m.a + m.b + m.c = v := by
  have ha : Auth h (.initial [root] [1]) true 2 ⟨[], []⟩ :=
    ⟨[], ⟨rfl, rfl, by simp⟩, by simp⟩
  show _ ∧ _ ↔ _
  simp [ha, tr, Refinement.Checks, powers]

theorem batch_iff' (h : Hashing F) (gen : ℕ → Jagged.Base) (lam v q p : F) (m : Message F)
    (root : Digest Jagged.Base) :
    Batch h gen (tr lam q m) [root] [p] [[v]] ↔
      2 * m.a + m.b + m.c = v ∧ (1 - p - m.challenge + 2 * p * m.challenge) * q =
        m.a + m.challenge * m.b + m.challenge ^ 2 * m.c := by
  simp [Batch, LayoutOK, Rounds, tr, folds, RoundEquations, Queries, Packed, Closing,
    contribution, powers, equality, multilinear, vertices, basis, asRound]
  exact and_congr ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩

end Tiny

end Composition.Ziren.Ark.Single
