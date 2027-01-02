module

public import Projects.Ziren.ZkmRecursionGnark.Spec.Circuit
public import Projects.Ziren.ZkmRecursionGnark.Proofs.Gnark
public import Projects.Ziren.ZkmRecursionGnark.Proofs.Permutation
public import Projects.Ziren.ZkmRecursionGnark.Proofs.Limbs
public import Projects.Ziren.ZkmRecursionGnark.Proofs.Packing
public import Projects.Ziren.ZkmRecursionGnark.Proofs.Emit
public import CompPoly.Fields.BN254.Basic
public import CompPoly.Fields.KoalaBear.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Values that satisfy the constraints of the Go circuit run the opcodes on the field elements
that the variables stand for. -/
namespace zkm_recursion_gnark.circuit
open chip packing Spec.Ziren.Machine

instance : Fact scalar.Prime := ⟨BN254.ScalarField_is_prime⟩
instance : NeZero scalar := ⟨by norm_num [scalar]⟩
instance : Fact (Nat.Prime modulus) := ⟨KoalaBear.is_prime⟩
instance : NeZero modulus := ⟨by norm_num [modulus]⟩

/-! ### Coefficient vectors in the extension field -/

section represents
variable {E : Type} [CommRing E] [Algebra (ZMod modulus) E] {ext : (Fin 5 → ZMod modulus) → E}
  {coords : E → Fin 5 → ZMod modulus}

theorem Represents.mul (h : Represents ext coords) (a b : Fin 5 → ZMod modulus) :
    ext (quinticMul a b) = ext a * ext b := by
  obtain ⟨x, hx, e⟩ := h.root
  simp only [e, Fin.sum_univ_five, quinticMul, Matrix.cons_val, map_add, map_sub, map_mul]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  have v3 : ((3 : Fin 5) : Nat) = 3 := rfl
  have v4 : ((4 : Fin 5) : Nat) = 4 := rfl
  rw [v3, v4]
  generalize algebraMap (ZMod modulus) E (a 0) = a0
  generalize algebraMap (ZMod modulus) E (a 1) = a1
  generalize algebraMap (ZMod modulus) E (a 2) = a2
  generalize algebraMap (ZMod modulus) E (a 3) = a3
  generalize algebraMap (ZMod modulus) E (a 4) = a4
  generalize algebraMap (ZMod modulus) E (b 0) = b0
  generalize algebraMap (ZMod modulus) E (b 1) = b1
  generalize algebraMap (ZMod modulus) E (b 2) = b2
  generalize algebraMap (ZMod modulus) E (b 3) = b3
  generalize algebraMap (ZMod modulus) E (b 4) = b4
  linear_combination (-(a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1) -
    (a2 * b4 + a3 * b3 + a4 * b2) * x - (a3 * b4 + a4 * b3) * x ^ 2 -
    a4 * b4 * (x ^ 3 - 1)) * hx

theorem Represents.add (h : Represents ext coords) (a b : Fin 5 → ZMod modulus) :
    ext (a + b) = ext a + ext b := by
  obtain ⟨x, -, e⟩ := h.root
  simp only [e, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem Represents.sub (h : Represents ext coords) (a b : Fin 5 → ZMod modulus) :
    ext (a - b) = ext a - ext b := by
  obtain ⟨x, -, e⟩ := h.root
  simp only [e, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem Represents.neg (h : Represents ext coords) (a : Fin 5 → ZMod modulus) :
    ext (-a) = -ext a := by
  obtain ⟨x, -, e⟩ := h.root
  simp only [e, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]

theorem Represents.scale (h : Represents ext coords) (a : Fin 5 → ZMod modulus)
    (b : ZMod modulus) : ext (fun i => a i * b) = ext a * algebraMap (ZMod modulus) E b := by
  obtain ⟨x, -, e⟩ := h.root
  simp only [e, map_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Represents.first (h : Represents ext coords) (a : Fin 5 → ZMod modulus)
    (b : ZMod modulus) :
    ext (Function.update a 0 (a 0 + b)) = ext a + algebraMap (ZMod modulus) E b := by
  obtain ⟨x, -, e⟩ := h.root
  have n1 : (1 : Fin 5) ≠ 0 := by decide
  have n2 : (2 : Fin 5) ≠ 0 := by decide
  have n3 : (3 : Fin 5) ≠ 0 := by decide
  have n4 : (4 : Fin 5) ≠ 0 := by decide
  simp only [e, Fin.sum_univ_five, Function.update_self, Function.update_of_ne n1,
    Function.update_of_ne n2, Function.update_of_ne n3, Function.update_of_ne n4, map_add,
    Fin.val_zero, pow_zero]
  ring

theorem Represents.one (h : Represents ext coords) : ext ![1, 0, 0, 0, 0] = 1 := by
  obtain ⟨x, -, e⟩ := h.root
  simp [e, Fin.sum_univ_five]

end represents

/-! ### Updates of the maps -/

variable {r : Nat} {E : Type} {ext : (Fin 5 → ZMod modulus) → E}

theorem values_setF (s : Wires r) (a : Ref) (x : Variable r) :
    (s.setF a x).values ext = (s.values ext).setF a x.felt := by
  ext k
  · rfl
  · show (Function.update s.felts a x k).felt = Function.update (fun k => (s.felts k).felt) a x.felt k
    by_cases h : k = a
    · subst h; simp
    · simp [Function.update_of_ne h]
  · rfl

theorem values_setE (s : Wires r) (a : Ref) (x : Quintic r) :
    (s.setE a x).values ext = (s.values ext).setE a (ext x.felts) := by
  ext k
  · rfl
  · rfl
  · show ext (Function.update s.exts a x k).felts =
      Function.update (fun k => ext (s.exts k).felts) a (ext x.felts) k
    by_cases h : k = a
    · subst h; simp
    · simp [Function.update_of_ne h]

theorem values_setV (s : Wires r) (a : Ref) (x : ZMod r) :
    (s.setV a x).values ext = (s.values ext).setV a x := rfl

theorem values_setVs (s : Wires r) (as : List Ref) (xs : List (ZMod r)) :
    (s.setVs as xs).values ext = (s.values ext).setVs as xs := rfl

theorem assign_map {K V W : Type} [DecidableEq K] (g : V → W) (m : K → V) (as : List K)
    (xs : List V) : (fun k => g (assign m as xs k)) = assign (fun k => g (m k)) as (xs.map g) := by
  induction as generalizing m xs with
  | nil => rfl
  | cons a as ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [assign, List.map_cons, ih]
      congr 1
      funext k
      by_cases h : k = a
      · subst h; simp
      · simp [Function.update_of_ne h]

theorem values_setFs (s : Wires r) (as : List Ref) (xs : List (Variable r)) :
    (s.setFs as xs).values ext = (s.values ext).setFs as (xs.map Variable.felt) := by
  have := assign_map Variable.felt s.felts as xs
  simp only [Wires.values, Wires.setFs, Env.setFs, this]

theorem assign_all {K V : Type} [DecidableEq K] (P : V → Prop) (m : K → V) (as : List K)
    (xs : List V) (hm : ∀ k, P (m k)) (hx : ∀ x ∈ xs, P x) (k : K) : P (assign m as xs k) := by
  induction as generalizing m xs with
  | nil => exact hm k
  | cons a as ih =>
    cases xs with
    | nil => exact hm k
    | cons x xs =>
      refine ih _ _ (fun j => ?_) fun y hy => hx y (List.mem_cons_of_mem _ hy)
      by_cases h : j = a
      · subst h; simpa using hx x List.mem_cons_self
      · simpa [Function.update_of_ne h] using hm j

theorem bounded_setV {s : Wires r} (h : s.Bounded) (a : Ref) (x : ZMod r) : (s.setV a x).Bounded := h

theorem bounded_setF {s : Wires r} (h : s.Bounded) (a : Ref) {x : Variable r} (hx : x.Stored) :
    (s.setF a x).Bounded := fun k => ⟨assign_all Variable.Stored s.felts [a] [x] (fun k => (h k).1)
      (by simpa using hx) k, (h k).2⟩

theorem bounded_setE {s : Wires r} (h : s.Bounded) (a : Ref) {x : Quintic r} (hx : x.Stored) :
    (s.setE a x).Bounded := fun k => ⟨(h k).1, assign_all Quintic.Stored s.exts [a] [x]
      (fun k => (h k).2) (by simpa using hx) k⟩

theorem bounded_setFs {s : Wires r} (h : s.Bounded) (as : List Ref) {xs : List (Variable r)}
    (hx : ∀ x ∈ xs, x.Stored) : (s.setFs as xs).Bounded := fun k =>
  ⟨assign_all Variable.Stored s.felts as xs (fun k => (h k).1) hx k, (h k).2⟩

theorem setF_same (σ : Env Ref r modulus E) (a : Ref) {x : ZMod modulus} (h : x = σ.felts a) :
    σ.setF a x = σ := by subst h; simp [Env.setF]

theorem setE_same (σ : Env Ref r modulus E) (a : Ref) {x : E} (h : x = σ.exts a) :
    σ.setE a x = σ := by subst h; simp [Env.setE]

/-! ### The opcodes over the scalar field of BN254 -/

theorem large : 2 ^ 253 ≤ scalar := by norm_num [scalar]

theorem fitFelts_sound {s s' : Wires scalar} {x y : Ref} {a b : Variable scalar} (h : s.Bounded)
    (fit : FitFelts s x y s' a b) : s'.Bounded ∧ s'.values ext = s.values ext ∧
      a.Stored ∧ b.Stored ∧ a.felt = (s.felts x).felt ∧ b.felt = (s.felts y).felt := by
  unfold FitFelts at fit
  split at fit
  next e =>
    subst e
    obtain ⟨sq, rfl, rfl⟩ := fit
    obtain ⟨sa, fa⟩ := fitSquare_sound large (h x).1 sq
    exact ⟨bounded_setF h x sa, by rw [values_setF]; exact setF_same _ _ fa, sa, sa, fa, fa⟩
  next =>
    obtain ⟨fit, rfl⟩ := fit
    obtain ⟨sa, sb⟩ := fit_stored large fit (h x).1 (h y).1
    obtain ⟨-, -, fa, fb, -⟩ := fit_sound large fit (h x).1.1 (h y).1.1
      (le_trans (stored_size (h x).1) (by norm_num)) (le_trans (stored_size (h y).1) (by norm_num))
    refine ⟨bounded_setF (bounded_setF h x sa) y sb, ?_, sa, sb, fa, fb⟩
    rw [values_setF, values_setF, setF_same _ x fa]
    exact setF_same _ _ fb

theorem fitExts_sound {s s' : Wires scalar} {x y : Ref} {a b : Quintic scalar} (h : s.Bounded)
    (fit : FitExts s x y s' a b) : s'.Bounded ∧ s'.values ext = s.values ext ∧
      a.Stored ∧ b.Stored ∧ a.felts = (s.exts x).felts ∧ b.felts = (s.exts y).felts := by
  unfold FitExts at fit
  split at fit
  next e =>
    subst e
    obtain ⟨sq, rfl, rfl⟩ := fit
    obtain ⟨sa, fa⟩ := fitSquareE_sound large (h x).2 sq
    exact ⟨bounded_setE h x sa, by rw [values_setE, fa]; exact setE_same _ _ rfl, sa, sa, fa, fa⟩
  next =>
    obtain ⟨fit, rfl⟩ := fit
    obtain ⟨sa, sb⟩ := fitE_stored large fit (h x).2 (h y).2
    obtain ⟨-, -, fa, fb, -⟩ := fitE_sound large fit (fun i => ((h x).2 i).1)
      (fun i => ((h y).2 i).1) (stored_bits (h x).2) (stored_bits (h y).2)
    refine ⟨bounded_setE (bounded_setE h x sa) y sb, ?_, sa, sb, fa, fb⟩
    have ex : (s.values ext).setE x (ext (s.exts x).felts) = s.values ext := setE_same _ _ rfl
    rw [values_setE, values_setE, fa, ex, fb]
    exact setE_same _ _ rfl

theorem newF_sound {n : Nat} (h : n ≤ 2 ^ 32) :
    (newF n : Variable scalar).Stored ∧ (newF n : Variable scalar).felt = (n : ZMod modulus) := by
  have small : n < scalar := lt_of_le_of_lt h (by norm_num [scalar])
  have v : ((n : ZMod scalar)).val = n := val_cast small
  refine ⟨newF_stored (by show ((n : ZMod scalar)).val ≤ _; omega) rfl, ?_⟩
  show ((((n : ZMod scalar)).val : Nat) : ZMod modulus) = _
  rw [v]

theorem select_stored {a b : Variable scalar} {c z : ZMod scalar} (ha : a.Stored) (hb : b.Stored)
    (h : gnark.Select c a.value b.value z) :
    (⟨z, max a.ub b.ub⟩ : Variable scalar).Stored ∧
      (c = 1 → (⟨z, max a.ub b.ub⟩ : Variable scalar).felt = a.felt) ∧
      (c = 0 → (⟨z, max a.ub b.ub⟩ : Variable scalar).felt = b.felt) := by
  obtain ⟨hc, rfl⟩ := gnark.select_sound h
  rcases hc with rfl | rfl
  · have := selectF_stored ha hb false
    simp only [Bool.false_eq_true, if_false] at this
    simp only [zero_ne_one, if_false]
    exact ⟨this.1, fun h => absurd h (by simp), fun _ => this.2⟩
  · have := selectF_stored ha hb true
    simp only [if_true] at this ⊢
    exact ⟨this.1, fun _ => this.2, fun h => absurd h (by simp)⟩

theorem take_bits {x : ZMod scalar} {n k : Nat} {ds : List (ZMod scalar)} (h : gnark.ToBinary x n ds)
    (le : k ≤ n) : ds.take k = (bits x.val k).map Nat.cast := by
  obtain ⟨len, -, dig⟩ := gnark.toBinary_sound h
  refine List.ext_getElem (by simp [bits]; omega) fun i h1 h2 => ?_
  rw [List.getElem_take, dig]
  simp [bits]

/-- The tables of the Go code are those of the permutation of width 16, and have 32 bits. -/
structure Tables.Checked (t : Tables) : Prop where
  small : ∀ k i, entry t.rc16 k i ≤ 2 ^ 32
  diagonal : ∀ i : Fin 16, t.diagonal.getD i 0 = Hash.diagonal i

/-- The permutation of width 16 on a list of 16 values, with the constants of the tables. -/
noncomputable def Tables.perm16 (t : Tables) (l : List (ZMod modulus)) : List (ZMod modulus) :=
  List.ofFn (Hash.permutation (fun k i => (entry t.rc16 k i : ZMod modulus)) fun i => l.getD i 0)

/-- An opcode as the backend writes it: constants of the base field have at most 32 bits, and a
native value is split into seven limbs. -/
def Regular (c : Constraint) : Prop :=
  Canonical c ∧ (c.opcode = .CircuitVar2FieldOrderLimbs → ∀ l, c.args[0]? = some l → l.length = 7)

theorem limbs_sound {x : ZMod scalar} {ls : List (ZMod scalar)} (len : ls.length = 7)
    (h : FieldOrderLimbs x ls) :
    (∀ l ∈ ls, (⟨l, modulus - 1⟩ : Variable scalar).Stored) ∧
      (ls.map fun l => (⟨l, modulus - 1⟩ : Variable scalar).felt) =
        (limbsOf modulus x.val 7).map Nat.cast := by
  have key : ∀ (i : Nat) (lt : i < ls.length),
      ls[i].val = x.val / modulus ^ i % modulus ∧ ls[i].val < modulus := by
    refine fieldOrderLimbs_sound (by norm_num [scalar]) ?_ ?_ h
    · rw [len]; norm_num [modulus, scalar]
    · rw [len]
      have : Nat.size ((scalar - 1) / modulus ^ 7) ≤ 40 := by
        rw [Nat.size_le]; norm_num [modulus, scalar]
      calc 2 ^ (Nat.size ((scalar - 1) / modulus ^ 7) + 1) ≤ 2 ^ 41 :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ scalar := by norm_num [scalar]
  constructor
  · intro l hl
    obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem hl
    have := (key i lt).2
    exact ⟨by show ls[i].val ≤ modulus - 1; omega, by norm_num [modulus]⟩
  · refine List.ext_getElem (by simp [limbsOf, len]) fun i h1 h2 => ?_
    simp only [List.getElem_map, limbsOf, List.getElem_range]
    have lt : i < ls.length := by simpa using h1
    show ((ls[i].val : Nat) : ZMod modulus) = _
    rw [(key i lt).1]

theorem permute_list {t : Tables} (ht : t.Checked) {s : Wires scalar} (hs : s.Bounded)
    {l : List Ref} (len : l.length = 16) {o : State scalar}
    (g : Permute t.rc16 t.diagonal (fun i => s.felts (l.getD i (.felt 0))) o) :
    (∀ x ∈ List.ofFn o, x.Stored) ∧
      (List.ofFn o).map Variable.felt = t.perm16 (l.map fun k => (s.felts k).felt) := by
  obtain ⟨so, fo⟩ := permute_sound large ht.small ht.diagonal (fun i => (hs _).1) g
  constructor
  · intro x hx
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hx
    exact so i
  · have arg : State.felts (fun i : Fin 16 => s.felts (l.getD i (.felt 0))) =
        fun i : Fin 16 => (l.map fun k => (s.felts k).felt).getD i 0 := by
      funext i
      have lt : i.val < l.length := by omega
      simp [State.felts, List.getD_eq_getElem?_getD, lt]
    rw [List.map_ofFn, Tables.perm16, ← arg, ← fo]
    rfl

section step
variable {E : Type} [CommRing E] [Algebra (ZMod modulus) E] {ext : (Fin 5 → ZMod modulus) → E}
  {coords : E → Fin 5 → ZMod modulus} {t : Tables} {w : Assignment scalar}

/-- The constraints of an opcode keep all bounds and make the opcode hold for the field elements. -/
theorem step_sound (rep : Represents ext coords) (ht : t.Checked) (hw : w.Checked)
    {s s' : Wires scalar} {c : Constraint} (hc : Regular c) (hs : s.Bounded)
    (h : Step t w s s' c) :
    s'.Bounded ∧ c.step (w.context t t.perm16 ext coords) (s.values ext) (s'.values ext) := by
  obtain ⟨op, args⟩ := c
  obtain ⟨small, limbs⟩ := hc
  have cap {x : Variable scalar} (hx : x.Stored) : Nat.size x.ub ≤ 252 :=
    le_trans (stored_size hx) (by norm_num)
  cases op <;> simp only [Step, Constraint.step] at h ⊢
  case ImmV => obtain ⟨a, k, e, rfl⟩ := h; exact ⟨hs, a, k, e, rfl⟩
  case ImmF =>
    obtain ⟨a, k, e, rfl⟩ := h
    subst e
    obtain ⟨st, f⟩ := newF_sound (small (Or.inl rfl) [.num k] (by simp) _ (by simp) k rfl)
    exact ⟨bounded_setF hs a st, a, k, rfl, by rw [values_setF, f]⟩
  case ImmE =>
    obtain ⟨a, c0, c1, c2, c3, c4, e, rfl⟩ := h
    subst e
    have sm := small (Or.inr rfl) [.num c0, .num c1, .num c2, .num c3, .num c4] (by simp)
    have f0 := newF_sound (sm _ (by simp) c0 rfl)
    have f1 := newF_sound (sm _ (by simp) c1 rfl)
    have f2 := newF_sound (sm _ (by simp) c2 rfl)
    have f3 := newF_sound (sm _ (by simp) c3 rfl)
    have f4 := newF_sound (sm _ (by simp) c4 rfl)
    have st : Quintic.Stored (![newF c0, newF c1, newF c2, newF c3, newF c4] : Quintic scalar) := by
      intro i
      fin_cases i
      exacts [f0.1, f1.1, f2.1, f3.1, f4.1]
    refine ⟨bounded_setE hs a st, a, c0, c1, c2, c3, c4, rfl, ?_⟩
    have : Quintic.felts (![newF c0, newF c1, newF c2, newF c3, newF c4] : Quintic scalar) =
        ![(c0 : ZMod modulus), c1, c2, c3, c4] := by
      funext i
      fin_cases i
      exacts [f0.2, f1.2, f2.2, f3.2, f4.2]
    rw [values_setE, this]; rfl
  case AddV | SubV | MulV => obtain ⟨a, x, y, e, rfl⟩ := h; exact ⟨hs, a, x, y, e, rfl⟩
  case AddF =>
    obtain ⟨a, x, y, o, e, g, rfl⟩ := h
    obtain ⟨st, f⟩ := addF_sound large (hs x).1 (hs y).1 g
    exact ⟨bounded_setF hs a st, a, x, y, e, by rw [values_setF, f]; rfl⟩
  case SubF =>
    obtain ⟨a, x, y, o, e, g, rfl⟩ := h
    obtain ⟨st, f⟩ := subF_sound large (hs x).1 (hs y).1 g
    exact ⟨bounded_setF hs a st, a, x, y, e, by rw [values_setF, f]; rfl⟩
  case DivF =>
    obtain ⟨a, x, y, o, e, g, rfl⟩ := h
    obtain ⟨st, i, hi, f⟩ := divF_sound large (hs x).1 (hs y).1 g
    exact ⟨bounded_setF hs a st, a, x, y, i, e, hi, by rw [values_setF, f]; rfl⟩
  case MulF =>
    obtain ⟨a, x, y, s₁, u, v, o, e, fit, g, rfl⟩ := h
    obtain ⟨b1, v1, su, sv, fu, fv⟩ := fitFelts_sound (ext := ext) hs fit
    obtain ⟨st, f⟩ := mulF_sound large su.1 sv.1 (cap su) (cap sv) g
    exact ⟨bounded_setF b1 a st, a, x, y, e, by rw [values_setF, v1, f, fu, fv]; rfl⟩
  case AddE =>
    obtain ⟨a, x, y, o, e, g, rfl⟩ := h
    obtain ⟨st, f⟩ := addE_sound large (hs x).2 (hs y).2 g
    exact ⟨bounded_setE hs a st, a, x, y, e, by rw [values_setE, f, rep.add]; rfl⟩
  case SubE =>
    obtain ⟨a, x, y, o, e, g, rfl⟩ := h
    obtain ⟨st, f⟩ := subE_sound large (hs x).2 (hs y).2 g
    exact ⟨bounded_setE hs a st, a, x, y, e, by rw [values_setE, f, rep.sub]; rfl⟩
  case AddEF =>
    obtain ⟨a, x, y, o, e, g, rfl⟩ := h
    obtain ⟨st, f⟩ := addEF_sound large (hs x).2 (hs y).1 g
    exact ⟨bounded_setE hs a st, a, x, y, e, by rw [values_setE, f, rep.first]; rfl⟩
  case SubEF =>
    obtain ⟨a, x, y, o, e, g, rfl⟩ := h
    obtain ⟨st, f⟩ := subEF_sound large (hs x).2 (hs y).1 g
    refine ⟨bounded_setE hs a st, a, x, y, e, ?_⟩
    rw [values_setE, f, sub_eq_add_neg, rep.first, map_neg, ← sub_eq_add_neg]; rfl
  case MulE =>
    obtain ⟨a, x, y, s₁, u, v, o, e, fit, g, rfl⟩ := h
    obtain ⟨b1, v1, su, sv, fu, fv⟩ := fitExts_sound (ext := ext) hs fit
    obtain ⟨st, f⟩ := mulE_sound large (fun i => (su i).1) (fun i => (sv i).1) (stored_bits su)
      (stored_bits sv) g
    exact ⟨bounded_setE b1 a st, a, x, y, e, by rw [values_setE, v1, f, fu, fv, rep.mul]; rfl⟩
  case MulEF =>
    obtain ⟨a, x, y, u, v, o, e, fit, g, rfl⟩ := h
    obtain ⟨su, sv⟩ := fitEF_stored large fit (hs x).2 (hs y).1
    obtain ⟨-, -, fu, fv, -⟩ := fitEF_sound large fit (fun i => ((hs x).2 i).1) (hs y).1.1
      (stored_bits (hs x).2) (cap (hs y).1)
    obtain ⟨st, f⟩ := mulEF_sound large su sv g
    refine ⟨bounded_setE (bounded_setF (bounded_setE hs x su) y sv) a st, a, x, y, e, ?_⟩
    have ex : (s.values ext).setE x (ext (s.exts x).felts) = s.values ext := setE_same _ _ rfl
    have ey : (s.values ext).setF y (s.felts y).felt = s.values ext := setF_same _ _ rfl
    rw [values_setE, values_setF, values_setE, fu, ex, fv, ey, f, rep.scale, fu, fv]; rfl
  case DivE =>
    obtain ⟨a, x, y, o, e, g, rfl⟩ := h
    obtain ⟨st, i, hi, f⟩ := divE_sound large (hs x).2 (hs y).2 g
    refine ⟨bounded_setE hs a st, a, x, y, ext i, e, ?_, by rw [values_setE, f, rep.mul]; rfl⟩
    show ext (s.exts y).felts * ext i = 1
    rw [← rep.mul, hi, rep.one]
  case DivEF =>
    obtain ⟨a, x, y, o, e, g, rfl⟩ := h
    obtain ⟨st, i, hi, f⟩ := divEF_sound large (hs x).2 (hs y).1 g
    exact ⟨bounded_setE hs a st, a, x, y, i, e, hi, by rw [values_setE, f, rep.scale]; rfl⟩
  case NegE =>
    obtain ⟨a, x, o, e, g, rfl⟩ := h
    obtain ⟨st, f⟩ := negE_sound large (hs x).2 g
    exact ⟨bounded_setE hs a st, a, x, e, by rw [values_setE, f, rep.neg]; rfl⟩
  case AssertEqV => obtain ⟨x, y, e, rfl, g⟩ := h; exact ⟨hs, x, y, e, rfl, g⟩
  case AssertEqF =>
    obtain ⟨x, y, e, rfl, g⟩ := h
    exact ⟨hs, x, y, e, rfl, assertEqF_sound large (hs x).1.1 (hs y).1.1 (cap (hs x).1)
      (cap (hs y).1) g⟩
  case AssertNeF =>
    obtain ⟨x, y, e, rfl, g⟩ := h
    exact ⟨hs, x, y, e, rfl, assertNeF_sound large (hs x).1.1 (hs y).1.1 (cap (hs x).1)
      (cap (hs y).1) g⟩
  case AssertEqE =>
    obtain ⟨x, y, e, rfl, g⟩ := h
    exact ⟨hs, x, y, e, rfl, congrArg ext (assertEqE_sound large (fun i => ((hs x).2 i).1)
      (fun i => ((hs y).2 i).1) (stored_bits (hs x).2) (stored_bits (hs y).2) g)⟩
  case AssertNeE =>
    obtain ⟨x, y, e, rfl, g⟩ := h
    obtain ⟨i, hi⟩ := assertNeE_sound large (hs x).2 (hs y).2 g
    refine ⟨hs, x, y, e, rfl, ext i, ?_⟩
    show (ext (s'.exts x).felts - ext (s'.exts y).felts) * ext i = 1
    rw [← rep.sub, ← rep.mul, hi, rep.one]
  case Permute => obtain ⟨a, b, d, e, rfl⟩ := h; exact ⟨hs, a, b, d, e, rfl⟩
  case PermuteKoalaBear =>
    obtain ⟨l, o, e, len, g, rfl⟩ := h
    obtain ⟨so, fo⟩ := permute_list ht hs len g
    exact ⟨bounded_setFs hs l so, l, e, len, by rw [values_setFs, fo]; rfl⟩
  case Num2BitsV =>
    obtain ⟨out, x, n, ds, e, len, g, rfl⟩ := h
    have lt := (gnark.toBinary_sound g).2.1
    refine ⟨hs, out, x, n, (s.vars x).val, e, len, lt, ZMod.val_lt _, ZMod.natCast_zmod_val _, ?_⟩
    rw [take_bits g len]; rfl
  case Num2BitsF =>
    obtain ⟨out, x, y, ds, e, len, red, g, rfl⟩ := h
    refine ⟨hs, out, x, e, len, ?_⟩
    have v := reduceSlow_value large (hs x).1.1 (cap (hs x).1) red
    have lt : (s.felts x).felt.val < scalar :=
      lt_trans (ZMod.val_lt _) (by norm_num [modulus, scalar])
    have v' : y.value.val = (s.felts x).felt.val := by rw [v, val_cast lt]
    rw [take_bits g len, v']; rfl
  case SelectV =>
    obtain ⟨o, b, x, y, z, e, g, rfl⟩ := h
    obtain ⟨-, rfl⟩ := gnark.select_sound g
    exact ⟨hs, o, b, x, y, _, e, fun h => if_pos h, fun h => if_neg fun h1 : s.vars b = 1 =>
      zero_ne_one ((show s.vars b = 0 from h).symm.trans h1), rfl⟩
  case SelectF =>
    obtain ⟨o, b, x, y, z, e, g, rfl⟩ := h
    obtain ⟨st, h1, h0⟩ := select_stored (hs x).1 (hs y).1 g
    exact ⟨bounded_setF hs o st, o, b, x, y, _, e, h1, h0, values_setF _ _ _⟩
  case SelectE =>
    obtain ⟨o, b, x, y, z, e, g, rfl⟩ := h
    have G := fun i => select_stored ((hs x).2 i) ((hs y).2 i) (g i)
    refine ⟨bounded_setE hs o fun i => (G i).1, o, b, x, y, _, e, fun h => ?_, fun h => ?_,
      values_setE _ _ _⟩
    · exact congrArg ext (funext fun i => (G i).2.1 h)
    · exact congrArg ext (funext fun i => (G i).2.2 h)
  case Ext2Felt =>
    obtain ⟨f0, f1, f2, f3, f4, x, e, rfl⟩ := h
    refine ⟨bounded_setFs hs _ (fun y hy => ?_), f0, f1, f2, f3, f4, x, e, ?_⟩
    · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hy
      exact (hs x).2 i
    · rw [values_setFs, List.map_ofFn]
      congr 2
      exact (rep.coords _).symm
  case PrintV | PrintF | PrintE => obtain ⟨a, e, rfl⟩ := h; exact ⟨hs, a, e, rfl⟩
  case ReduceE =>
    obtain ⟨a, y, e, red, rfl⟩ := h
    obtain ⟨st, f⟩ := reduceE_stored large (hs a).2 red
    exact ⟨bounded_setE hs a st, a, e, by rw [values_setE, f]; exact setE_same _ _ rfl⟩
  case WitnessV => obtain ⟨a, i, x, e, hx, rfl⟩ := h; exact ⟨hs, a, i, x, e, hx, rfl⟩
  case WitnessF =>
    obtain ⟨a, i, x, e, hx, rfl⟩ := h
    obtain ⟨lt, ub⟩ := hw.1 x (List.mem_of_getElem? hx)
    have st : x.Stored := newF_stored (by omega) ub
    exact ⟨bounded_setF hs a st, a, i, x.felt, e, by simp [Assignment.context, hx],
      values_setF _ _ _⟩
  case WitnessE =>
    obtain ⟨a, i, x, e, hx, rfl⟩ := h
    have st : x.Stored := fun j => by
      obtain ⟨lt, ub⟩ := hw.2 x (List.mem_of_getElem? hx) j
      exact newF_stored (by omega) ub
    exact ⟨bounded_setE hs a st, a, i, ext x.felts, e, by simp [Assignment.context, hx],
      values_setE _ _ _⟩
  case CommitVkeyHash | CommitCommittedValuesDigest | CommitVkRoot =>
    obtain ⟨a, e, rfl, g⟩ := h; exact ⟨hs, a, e, rfl, g⟩
  case CircuitFelts2Ext =>
    obtain ⟨x, f0, f1, f2, f3, f4, e, rfl⟩ := h
    have st : Quintic.Stored (![s.felts f0, s.felts f1, s.felts f2, s.felts f3, s.felts f4] :
        Quintic scalar) := by
      intro i
      fin_cases i
      exacts [(hs f0).1, (hs f1).1, (hs f2).1, (hs f3).1, (hs f4).1]
    refine ⟨bounded_setE hs x st, x, f0, f1, f2, f3, f4, e, ?_⟩
    rw [values_setE]
    congr 2
    funext i
    fin_cases i <;> rfl
  case CircuitFelt2Var =>
    obtain ⟨a, x, y, e, red, rfl⟩ := h
    refine ⟨hs, a, x, e, ?_⟩
    rw [reduceSlow_value large (hs x).1.1 (cap (hs x).1) red]; rfl
  case CircuitVar2FieldOrderLimbs =>
    obtain ⟨out, x, ls, e, len, g, rfl⟩ := h
    subst e
    have l7 : out.length = 7 := by
      have := limbs rfl (out.map .ref) rfl
      simpa using this
    obtain ⟨st, f⟩ := limbs_sound (len.trans l7) g
    refine ⟨bounded_setFs hs out (fun y hy => ?_), out, x, rfl, ?_⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hy
      exact st l hl
    · rw [values_setFs, List.map_map, l7]
      congr 1

/-- Values that satisfy the constraints which the circuit adds for a list of opcodes run the
opcodes on the field elements that the variables stand for. -/
theorem satisfied_sound (rep : Represents ext coords) (ht : t.Checked) (hw : w.Checked)
    {s s' : Wires scalar} {cs : List Constraint} (hc : ∀ c ∈ cs, Regular c) (hs : s.Bounded)
    (h : Satisfied t w s cs s') :
    s'.Bounded ∧ Run (w.context t t.perm16 ext coords) (s.values ext) cs (s'.values ext) := by
  induction cs generalizing s with
  | nil => cases h; exact ⟨hs, rfl⟩
  | cons c cs ih =>
    obtain ⟨m, h1, h2⟩ := h
    obtain ⟨b, st⟩ := step_sound rep ht hw (hc c List.mem_cons_self) hs h1
    obtain ⟨b', run⟩ := ih (fun c hc' => hc c (List.mem_cons_of_mem _ hc')) b h2
    exact ⟨b', _, st, run⟩

end step

/-! ### The operations of the builder -/

def _root_.zkm_recursion_gnark.Ext.Small (c : Ext) : Prop :=
  c.c0 ≤ 2 ^ 32 ∧ c.c1 ≤ 2 ^ 32 ∧ c.c2 ≤ 2 ^ 32 ∧ c.c3 ≤ 2 ^ 32 ∧ c.c4 ≤ 2 ^ 32

instance (c : Ext) : Decidable c.Small := by unfold zkm_recursion_gnark.Ext.Small; infer_instance

/-- The constants of an operation in the base field and the extension have at most 32 bits, and a
native value is split into seven limbs. -/
def _root_.zkm_recursion_gnark.Ir.Regular : Ir → Prop
  | .ImmF _ c | .AddFI _ _ c | .AddEFI _ _ c | .SubFI _ _ c | .SubFIN _ c _ | .MulFI _ _ c
  | .DivFIN _ c _ | .AssertEqFI _ c | .AssertNeFI _ c => c ≤ 2 ^ 32
  | .ImmE _ c | .AddEI _ _ c | .AddEFFI _ _ c | .SubEI _ _ c | .SubEIN _ c _ | .MulEI _ _ c
  | .DivEIN _ c _ | .AssertNeEI _ c | .AssertEqEI _ c => c.Small
  | .CircuitVar2FieldOrderLimbs _ limbs => limbs.length = 7
  | _ => True

instance (ir : Ir) : Decidable ir.Regular := by cases ir <;> unfold Ir.Regular <;> infer_instance

theorem one_regular (k : Nat) (ir : Ir) (h : ir.Regular) : ∀ c ∈ (emit.one k ir).2, Regular c := by
  cases ir <;> simp only [Ir.Regular, Ext.Small] at h <;> intro c hc <;>
    simp only [emit.one, List.mem_cons, List.not_mem_nil, or_false] at hc
  all_goals
    try rcases hc with rfl | rfl
    all_goals
      first
      | (refine ⟨fun o => ?_, fun o => ?_⟩ <;>
          simp [emit.op3, emit.op2, emit.imm, emit.immE] at o; done)
      | (refine ⟨fun _ l hl a ha n e => ?_, fun o => ?_⟩
         · subst e
           simp [emit.imm, emit.immE, emit.coeffs] at hl
           rcases hl with rfl | rfl <;> simp at ha
           try omega
         · simp [emit.imm, emit.immE] at o)
      | (refine ⟨fun o => ?_, fun _ l hl => ?_⟩
         · simp at o
         · simp at hl
           subst hl
           simpa using h)

theorem run_regular (k : Nat) (irs : List Ir) (h : ∀ ir ∈ irs, ir.Regular) :
    ∀ c ∈ (emit.run k irs).2, Regular c := by
  induction irs generalizing k with
  | nil => simp [emit.run]
  | cons ir rest ih =>
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact one_regular k ir (h ir List.mem_cons_self) c hc
    · exact ih _ (fun i hi => h i (List.mem_cons_of_mem _ hi)) c hc

section circuit
variable {E : Type} [CommRing E] [Algebra (ZMod modulus) E] {ext : (Fin 5 → ZMod modulus) → E}
  {coords : E → Fin 5 → ZMod modulus} {t : Tables} {w : Assignment scalar}

/-- Values that satisfy the constraints of the circuit for the opcodes of a list of builder
operations run those operations on the field elements of the builder's names. -/
theorem circuit_sound (rep : Represents ext coords) (ht : t.Checked) (hw : w.Checked)
    {s s' : Wires scalar} (k : Nat) (irs : List Ir) (hi : ∀ ir ∈ irs, ir.Regular) (hs : s.Bounded)
    (h : Satisfied t w s (emit.run k irs).2 s') :
    Ir.Run (w.context t t.perm16 ext coords) (s.values ext).restrict irs (s'.values ext).restrict :=
  emit_sound k irs (satisfied_sound rep ht hw (run_regular k irs hi) hs h).2

end circuit

end zkm_recursion_gnark.circuit
