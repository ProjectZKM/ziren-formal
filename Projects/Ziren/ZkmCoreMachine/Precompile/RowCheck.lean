import Projects.Ziren.ZkmCoreMachine.Precompile.FieldRange

set_option autoImplicit false

/-! A checker for rows of field operations, and its soundness.

The extracted relation of a curve row has thousands of constraints over thousands of columns.
This file represents the constraints as data and decides by kernel evaluation that they imply

* an integer identity `a b + … = r + c p` between limb values, for a field operation,
* `r < p`, for a comparison of limbs, and
* the equality of two lists of columns.

A check uses a certificate: for every equation to derive, the extracted equations that add up
to it. The certificates are not trusted. `Op.sound`, `LtOp.sound` and `same_sound` state what an
accepted check proves about every satisfying row. -/

namespace ZirenDet.Bridge.Precompile.Rows
open ZirenDet

noncomputable section

/-- An expression of an extracted constraint over numbered columns. -/
inductive E where
  | v (n : ℕ)
  | c (k : ℕ)
  | zero
  | one
  | neg (a : E)
  | add (a b : E)
  | sub (a b : E)
  | mul (a b : E)

/-- The value of an expression on a row in the KoalaBear field. -/
def E.ev (ρ : ℕ → F) : E → F
  | .v n => ρ n
  | .c k => ((k : ℕ) : F)
  | .zero => 0
  | .one => 1
  | .neg a => -a.ev ρ
  | .add a b => a.ev ρ + b.ev ρ
  | .sub a b => a.ev ρ - b.ev ρ
  | .mul a b => a.ev ρ * b.ev ρ

/-- The value of an expression over the integers. -/
def E.int (σ : ℕ → ℤ) : E → ℤ
  | .v n => σ n
  | .c k => (k : ℤ)
  | .zero => 0
  | .one => 1
  | .neg a => -a.int σ
  | .add a b => a.int σ + b.int σ
  | .sub a b => a.int σ - b.int σ
  | .mul a b => a.int σ * b.int σ

/-- The canonical representatives of the columns of a row. -/
def ints (ρ : ℕ → F) (n : ℕ) : ℤ := (((ρ n).val : ℕ) : ℤ)

theorem E.int_cast (ρ : ℕ → F) (e : E) : ((e.int (ints ρ) : ℤ) : F) = e.ev ρ := by
  induction e <;> simp_all [E.int, E.ev, ints]

/-- An extracted constraint: a polynomial identity, a bound or a comparison of canonical
representatives. -/
inductive C where
  | eq (a : E)
  | le (a : E) (b : ℕ)
  | bound (a : E) (b : ℕ)
  | lt (a b : E)

def C.holds (ρ : ℕ → F) : C → Prop
  | .eq a => a.ev ρ = 0
  | .le a b => (a.ev ρ).val ≤ b
  | .bound a b => (a.ev ρ).val < b
  | .lt a b => (a.ev ρ).val < (b.ev ρ).val

/-- The conjunction of a list of constraints, in the form of the extracted relation. -/
def Chunk (ρ : ℕ → F) : List C → Prop
  | [] => True
  | c :: t => match t with
    | [] => c.holds ρ
    | _ :: _ => c.holds ρ ∧ Chunk ρ t

/-- The conjunction of the chunks of a relation. -/
def All (ρ : ℕ → F) : List (List C) → Prop
  | [] => True
  | c :: t => match t with
    | [] => Chunk ρ c
    | _ :: _ => Chunk ρ c ∧ All ρ t

/-- Constraint `p` of chunk `k`. A missing entry is the trivial constraint. -/
def at' (cs : List (List C)) (k p : ℕ) : C := (cs.getD k []).getD p (.eq .zero)

/-- Every constraint holds on the row. -/
def Sat (ρ : ℕ → F) (cs : List (List C)) : Prop := ∀ k p, (at' cs k p).holds ρ

theorem chunk_get (ρ : ℕ → F) : ∀ (l : List C) (p : ℕ), Chunk ρ l →
    (l.getD p (.eq .zero)).holds ρ
  | [], _, _ => by simp [C.holds, E.ev]
  | [c], 0, h => h
  | [_], _ + 1, _ => by simp [C.holds, E.ev]
  | _ :: _ :: _, 0, h => h.1
  | _ :: d :: t, p + 1, h => by
    have := chunk_get ρ (d :: t) p h.2
    simpa using this

theorem all_get (ρ : ℕ → F) : ∀ (l : List (List C)) (k : ℕ), All ρ l → Chunk ρ (l.getD k [])
  | [], _, _ => trivial
  | [_], 0, h => h
  | [_], _ + 1, _ => trivial
  | _ :: _ :: _, 0, h => h.1
  | _ :: d :: t, k + 1, h => by
    have := all_get ρ (d :: t) k h.2
    simpa using this

theorem All.sat {ρ : ℕ → F} {cs : List (List C)} (h : All ρ cs) : Sat ρ cs :=
  fun k p => chunk_get ρ _ p (all_get ρ cs k h)

/-! ### Normal forms of polynomials of degree two -/

/-- Columns of a monomial are digits in this base. -/
def base : ℕ := 65536

/-- Digit zero is the constant one and digit `n + 1` is column `n`. -/
def atom (ρ : ℕ → F) : ℕ → F
  | 0 => 1
  | n + 1 => ρ n

/-- The monomial with the given key. -/
def mono (ρ : ℕ → F) (k : ℕ) : F := atom ρ (k / base) * atom ρ (k % base)

/-- A polynomial: keys with coefficients modulo the KoalaBear prime. -/
abbrev P := List (ℕ × ℕ)

def P.ev (ρ : ℕ → F) : P → F
  | [] => 0
  | (k, c) :: t => ((c : ℕ) : F) * mono ρ k + P.ev ρ t

theorem cast_mod (a : ℕ) : ((a % KB : ℕ) : F) = (a : F) := ZMod.natCast_mod a KB

theorem cast_neg (s : ℕ) : ((KB - s % KB : ℕ) : F) = -(s : F) := by
  have h : s % KB ≤ KB := (Nat.mod_lt _ (by decide)).le
  rw [Nat.cast_sub h, cast_mod, ZMod.natCast_self, zero_sub]

/-- Add a term to a polynomial with increasing keys. This function and the ones below are
written with recursors and the bare operations on naturals, which the kernel evaluates fastest. -/
def ins (k c : ℕ) (p : P) : P :=
  List.rec [(k, c)] (fun h t r =>
    Bool.rec
      (Bool.rec (h :: r) ((k, Nat.mod (Nat.add c h.2) 2130706433) :: t) (Nat.beq k h.1))
      ((k, c) :: h :: t) (Nat.blt k h.1)) p

theorem ins_cons (k c l d : ℕ) (t : P) : ins k c ((l, d) :: t) =
    bif Nat.blt k l then (k, c) :: (l, d) :: t
    else bif Nat.beq k l then (k, (c + d) % KB) :: t
    else (l, d) :: ins k c t := by
  cases h : Nat.blt k l <;> cases h' : Nat.beq k l <;> simp only [ins, h, h'] <;> rfl

theorem ins_ev (ρ : ℕ → F) (k c : ℕ) : ∀ p : P, (ins k c p).ev ρ = (c : F) * mono ρ k + p.ev ρ
  | [] => rfl
  | (l, d) :: t => by
    rw [ins_cons]
    cases h1 : Nat.blt k l
    · cases h2 : Nat.beq k l
      · simp only [Bool.cond_false, P.ev, ins_ev ρ k c t]
        ring
      · have := Nat.eq_of_beq_eq_true h2
        subst this
        simp only [Bool.cond_true, Bool.cond_false, P.ev, cast_mod, Nat.cast_add]
        ring
    · simp only [Bool.cond_true, P.ev]

/-- The key of a product of monomials, if its degree is at most two. -/
def key (k l : ℕ) : Option ℕ :=
  Bool.rec
    (Bool.rec
      (Bool.rec none
        (some (Bool.rec (Nat.add (Nat.mul k 65536) l) (Nat.add (Nat.mul l 65536) k) (Nat.ble k l)))
        (and (Nat.blt k 65536) (Nat.blt l 65536)))
      (some k) (Nat.beq l 0))
    (some l) (Nat.beq k 0)

theorem key_def (k l : ℕ) : key k l =
    bif Nat.beq k 0 then some l
    else bif Nat.beq l 0 then some k
    else bif Nat.blt k base && Nat.blt l base then
      some (bif Nat.ble k l then l * base + k else k * base + l)
    else none := by
  unfold key base
  cases Nat.beq k 0 <;> cases Nat.beq l 0 <;>
    cases (Nat.blt k 65536 && Nat.blt l 65536) <;> cases Nat.ble k l <;> rfl

theorem mono_small (ρ : ℕ → F) {k : ℕ} (h : k < base) : mono ρ k = atom ρ k := by
  unfold mono
  rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  simp [atom]

theorem mono_pair (ρ : ℕ → F) {k l : ℕ} (h : k < base) :
    mono ρ (l * base + k) = atom ρ l * atom ρ k := by
  unfold mono
  have : 0 < base := by decide
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ this, Nat.div_eq_of_lt h, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

theorem key_ev (ρ : ℕ → F) {k l m : ℕ} (h : key k l = some m) :
    mono ρ m = mono ρ k * mono ρ l := by
  have zero : mono ρ 0 = 1 := by simp [mono, atom]
  rw [key_def] at h
  cases hk : Nat.beq k 0
  · rw [hk, Bool.cond_false] at h
    cases hl : Nat.beq l 0
    · rw [hl, Bool.cond_false] at h
      cases hs : Nat.blt k base && Nat.blt l base
      · rw [hs, Bool.cond_false] at h
        cases h
      · rw [hs, Bool.cond_true] at h
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hs
        have h1 : k < base := by simpa using h1
        have h2 : l < base := by simpa using h2
        injection h with h
        rw [mono_small ρ h1, mono_small ρ h2]
        cases hc : Nat.ble k l
        · rw [hc, Bool.cond_false] at h
          rw [← h, mono_pair ρ h2]
        · rw [hc, Bool.cond_true] at h
          rw [← h, mono_pair ρ h1, mul_comm]
    · rw [hl, Bool.cond_true] at h
      injection h with h
      rw [Nat.eq_of_beq_eq_true hl, zero, mul_one, h]
  · rw [hk, Bool.cond_true] at h
    injection h with h
    rw [Nat.eq_of_beq_eq_true hk, zero, one_mul, h]

/-- Add `s` times a monomial times a polynomial to an accumulator. -/
def scale (k s : ℕ) (p : P) : P → Option P :=
  List.rec (motive := fun _ => P → Option P) some
    (fun h _ r acc => Option.rec none
      (fun m => r (ins m (Nat.mod (Nat.mul s h.2) 2130706433) acc)) (key k h.1)) p

theorem scale_cons (k s l d : ℕ) (t acc : P) : scale k s ((l, d) :: t) acc =
    match key k l with
    | none => none
    | some m => scale k s t (ins m (s * d % KB) acc) := by
  cases h : key k l <;> simp only [scale, h] <;> rfl

theorem scale_ev (ρ : ℕ → F) (k s : ℕ) : ∀ (p acc q : P), scale k s p acc = some q →
    q.ev ρ = (s : F) * mono ρ k * p.ev ρ + acc.ev ρ
  | [], acc, q, h => by
    injection h with h
    subst h
    simp [P.ev]
  | (l, d) :: t, acc, q, h => by
    rw [scale_cons] at h
    cases hm : key k l with
    | none => rw [hm] at h; cases h
    | some m =>
      rw [hm] at h
      rw [scale_ev ρ k s t _ q h, ins_ev, key_ev ρ hm, cast_mod, Nat.cast_mul]
      simp only [P.ev]
      ring

/-- Add `s` times a product to an accumulator. -/
def prod (s : ℕ) (p q : P) : P → Option P :=
  List.rec (motive := fun _ => P → Option P) some
    (fun h _ r acc => Option.rec none r
      (scale h.1 (Nat.mod (Nat.mul s h.2) 2130706433) q acc)) p

theorem prod_cons (s k c : ℕ) (t q acc : P) : prod s ((k, c) :: t) q acc =
    match scale k (s * c % KB) q acc with
    | none => none
    | some r => prod s t q r := by
  have : scale k (Nat.mod (Nat.mul s c) 2130706433) q acc = scale k (s * c % KB) q acc := rfl
  cases h : scale k (s * c % KB) q acc <;> simp only [prod, this, h]

theorem prod_ev (ρ : ℕ → F) (s : ℕ) (q : P) : ∀ (p acc r : P), prod s p q acc = some r →
    r.ev ρ = (s : F) * (p.ev ρ * q.ev ρ) + acc.ev ρ
  | [], acc, r, h => by
    injection h with h
    subst h
    simp [P.ev]
  | (k, c) :: t, acc, r, h => by
    rw [prod_cons] at h
    cases hm : scale k (s * c % KB) q acc with
    | none => rw [hm] at h; cases h
    | some m =>
      rw [hm] at h
      rw [prod_ev ρ s q t _ r h, scale_ev ρ _ _ _ _ _ hm, cast_mod, Nat.cast_mul]
      simp only [P.ev]
      ring

/-- Add `s` times an expression to a polynomial, if the degree is at most two. -/
def norm (e : E) : ℕ → P → Option P :=
  E.rec (motive := fun _ => ℕ → P → Option P)
    (fun n s acc => Bool.rec none (some (ins (Nat.succ n) s acc)) (Nat.blt (Nat.succ n) 65536))
    (fun k s acc => some (ins 0 (Nat.mod (Nat.mul s k) 2130706433) acc))
    (fun _ acc => some acc)
    (fun s acc => some (ins 0 s acc))
    (fun _ r s acc => r (Nat.sub 2130706433 (Nat.mod s 2130706433)) acc)
    (fun _ _ ra rb s acc => Option.rec none (fun q => ra s q) (rb s acc))
    (fun _ _ ra rb s acc => Option.rec none (fun q => ra s q)
      (rb (Nat.sub 2130706433 (Nat.mod s 2130706433)) acc))
    (fun _ _ ra rb s acc => Option.rec none
      (fun p => Option.rec none (fun q => prod s p q acc) (rb 1 [])) (ra 1 [])) e

theorem norm_v (n s : ℕ) (acc : P) : norm (.v n) s acc =
    bif Nat.blt (n + 1) base then some (ins (n + 1) s acc) else none := by
  cases h : Nat.blt (n + 1) base <;>
    simp only [norm, show Nat.blt (Nat.succ n) 65536 = Nat.blt (n + 1) base from rfl, h] <;> rfl

theorem norm_add (a b : E) (s : ℕ) (acc : P) : norm (.add a b) s acc =
    match norm b s acc with
    | none => none
    | some r => norm a s r := by
  cases h : norm b s acc <;> simp only [norm] at h ⊢ <;> rw [h]

theorem norm_sub (a b : E) (s : ℕ) (acc : P) : norm (.sub a b) s acc =
    match norm b (KB - s % KB) acc with
    | none => none
    | some r => norm a s r := by
  have same : Nat.sub 2130706433 (Nat.mod s 2130706433) = KB - s % KB := rfl
  cases h : norm b (KB - s % KB) acc <;> simp only [norm, same] at h ⊢ <;> rw [h]

theorem norm_mul (a b : E) (s : ℕ) (acc : P) : norm (.mul a b) s acc =
    match norm a 1 [] with
    | none => none
    | some p => match norm b 1 [] with
      | none => none
      | some q => prod s p q acc := by
  cases h : norm a 1 [] <;> cases h' : norm b 1 [] <;> simp only [norm] at h h' ⊢ <;>
    rw [h] <;> simp only [h']

theorem norm_ev (ρ : ℕ → F) : ∀ (e : E) (s : ℕ) (acc q : P), norm e s acc = some q →
    q.ev ρ = (s : F) * e.ev ρ + acc.ev ρ := by
  intro e
  induction e with
  | v n =>
    intro s acc q h
    rw [norm_v] at h
    cases hn : Nat.blt (n + 1) base
    · rw [hn] at h; cases h
    · rw [hn] at h
      injection h with h
      have hn : n + 1 < base := by simpa using hn
      rw [← h, ins_ev, mono_small ρ hn]
      rfl
  | c k =>
    intro s acc q h
    have h : ins 0 (s * k % KB) acc = q := Option.some.inj h
    rw [← h, ins_ev, mono_small ρ (by decide), cast_mod, Nat.cast_mul]
    simp [atom, E.ev]
  | zero =>
    intro s acc q h
    injection h with h
    simp [← h, E.ev]
  | one =>
    intro s acc q h
    injection h with h
    rw [← h, ins_ev, mono_small ρ (by decide)]
    simp [atom, E.ev]
  | neg a ih =>
    intro s acc q h
    have h : norm a (KB - s % KB) acc = some q := h
    rw [ih _ _ _ h, cast_neg]
    simp only [E.ev]
    ring
  | add a b iha ihb =>
    intro s acc q h
    rw [norm_add] at h
    cases hm : norm b s acc with
    | none => rw [hm] at h; cases h
    | some m =>
      rw [hm] at h
      rw [iha _ _ _ h, ihb _ _ _ hm]
      simp only [E.ev]
      ring
  | sub a b iha ihb =>
    intro s acc q h
    rw [norm_sub] at h
    cases hm : norm b (KB - s % KB) acc with
    | none => rw [hm] at h; cases h
    | some m =>
      rw [hm] at h
      rw [iha _ _ _ h, ihb _ _ _ hm, cast_neg]
      simp only [E.ev]
      ring
  | mul a b iha ihb =>
    intro s acc q h
    rw [norm_mul] at h
    cases hm : norm a 1 [] with
    | none => rw [hm] at h; cases h
    | some m =>
      rw [hm] at h
      cases hn : norm b 1 [] with
      | none => simp only [hn] at h; cases h
      | some n =>
        simp only [hn] at h
        rw [prod_ev ρ _ _ _ _ _ h, iha _ _ _ hm, ihb _ _ _ hn]
        simp only [E.ev, P.ev, Nat.cast_one]
        ring

/-! ### Derived equations -/

/-- The extracted equations that add up to a derived one: a sign, a chunk and a position. -/
abbrev Cert := List (Bool × ℕ × ℕ)

/-- Subtract the signed equations of a certificate from a polynomial. -/
def addAll (cs : List (List C)) : Cert → P → Option P
  | [], acc => some acc
  | (s, k, p) :: t, acc => match at' cs k p with
    | .eq e => match norm e (bif s then KB - 1 else 1) acc with
      | none => none
      | some r => addAll cs t r
    | _ => none

/-- Whether an expression cancels against the equations of its certificate. -/
def derive (cs : List (List C)) (e : E) (c : Cert) : Bool :=
  match norm e 1 [] with
  | none => false
  | some p => match addAll cs c p with
    | none => false
    | some r => r.all fun t => Nat.beq (t.2 % KB) 0

theorem addAll_ev {ρ : ℕ → F} {cs : List (List C)} (h : Sat ρ cs) : ∀ (c : Cert) (p q : P),
    addAll cs c p = some q → q.ev ρ = p.ev ρ
  | [], p, q, e => by
    injection e with e
    rw [e]
  | (s, k, i) :: t, p, q, e => by
    unfold addAll at e
    have hk := h k i
    cases hc : at' cs k i with
    | eq a =>
      rw [hc] at e hk
      cases hm : norm a (bif s then KB - 1 else 1) p with
      | none => simp only [hm] at e; cases e
      | some m =>
        simp only [hm] at e
        rw [addAll_ev h t _ _ e, norm_ev ρ _ _ _ _ hm, show a.ev ρ = 0 from hk, mul_zero,
          zero_add]
    | le => rw [hc] at e; cases e
    | bound => rw [hc] at e; cases e
    | lt => rw [hc] at e; cases e

theorem all_zero (ρ : ℕ → F) : ∀ p : P, (p.all fun t => Nat.beq (t.2 % KB) 0) = true →
    p.ev ρ = 0
  | [], _ => rfl
  | (k, c) :: t, h => by
    rw [List.all_cons, Bool.and_eq_true_iff] at h
    have hc := Nat.eq_of_beq_eq_true h.1
    have : ((c : ℕ) : F) = 0 := by rw [← cast_mod, hc, Nat.cast_zero]
    simp only [P.ev, this, zero_mul, all_zero ρ t h.2, add_zero]

theorem derive_sound {ρ : ℕ → F} {cs : List (List C)} (h : Sat ρ cs) {e : E} {c : Cert}
    (d : derive cs e c = true) : e.ev ρ = 0 := by
  unfold derive at d
  cases hm : norm e 1 [] with
  | none => rw [hm] at d; cases d
  | some p =>
    rw [hm] at d
    cases hn : addAll cs c p with
    | none => simp only [hn] at d; cases d
    | some r =>
      simp only [hn] at d
      have e1 := norm_ev ρ _ _ _ _ hm
      have e2 := addAll_ev h _ _ _ hn
      rw [all_zero ρ r d] at e2
      rw [← e2] at e1
      simpa [P.ev] using e1.symm

/-! ### Column bounds -/

/-- The bits of `m` mark columns whose canonical representative is at most `b`. -/
def Marked (ρ : ℕ → F) (m b : ℕ) : Prop := ∀ n, m.testBit n = true → (ρ n).val ≤ b

/-- The columns with an extracted bound of at most `b`. -/
def marks (b : ℕ) : List (List C) → ℕ :=
  List.foldr (fun c acc => c.foldr (fun t acc => match t with
    | .le (.v n) a => bif Nat.ble a b then acc ||| (1 <<< n) else acc
    | _ => acc) acc) 0

theorem marked_chunk {ρ : ℕ → F} {b : ℕ} : ∀ (l : List C) (acc : ℕ), (∀ t ∈ l, t.holds ρ) →
    Marked ρ acc b → Marked ρ (l.foldr (fun t acc => match t with
    | .le (.v n) a => bif Nat.ble a b then acc ||| (1 <<< n) else acc
    | _ => acc) acc) b
  | [], _, _, h => h
  | t :: l, acc, hl, h => by
    have ih := marked_chunk l acc (fun u hu => hl u (List.mem_cons_of_mem _ hu)) h
    have ht := hl t List.mem_cons_self
    rw [List.foldr_cons]
    split
    · rename_i n a
      cases hb : Nat.ble a b
      · exact ih
      · rw [Bool.cond_true]
        intro m hm
        rw [Nat.testBit_or, Bool.or_eq_true_iff] at hm
        rcases hm with hm | hm
        · exact ih m hm
        · rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_iff] at hm
          subst hm
          exact le_trans ht (Nat.le_of_ble_eq_true hb)
    · exact ih

theorem mem_holds {ρ : ℕ → F} {cs : List (List C)} (h : Sat ρ cs) {l : List C} (hl : l ∈ cs)
    {t : C} (ht : t ∈ l) : t.holds ρ := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem ht
  have := h k p
  simpa [at', List.getD_eq_getElem?_getD, hk, hp] using this

theorem marked {ρ : ℕ → F} {cs : List (List C)} (h : Sat ρ cs) (b : ℕ) :
    Marked ρ (marks b cs) b := by
  suffices ∀ l : List (List C), (∀ c ∈ l, c ∈ cs) → Marked ρ (marks b l) b from
    this cs fun _ hc => hc
  intro l
  induction l with
  | nil =>
    intro _ n hn
    simp [marks] at hn
  | cons c l ih =>
    intro hl
    exact marked_chunk c _ (fun t ht => mem_holds h (hl c List.mem_cons_self) ht)
      (ih fun u hu => hl u (List.mem_cons_of_mem _ hu))

/-- A bound of the absolute value of an expression over the integers. The bits of `m8` mark
byte columns and those of `m16` columns below `2^16`. -/
def mag (m8 m16 : ℕ) : E → ℕ
  | .v n => bif m8.testBit n then 255 else bif m16.testBit n then 65535 else KB
  | .c k => k
  | .zero => 0
  | .one => 1
  | .neg a => mag m8 m16 a
  | .add a b => mag m8 m16 a + mag m8 m16 b
  | .sub a b => mag m8 m16 a + mag m8 m16 b
  | .mul a b => mag m8 m16 a * mag m8 m16 b

theorem mag_sound {ρ : ℕ → F} {m8 m16 : ℕ} (h8 : Marked ρ m8 255) (h16 : Marked ρ m16 65535)
    (e : E) : |e.int (ints ρ)| ≤ (mag m8 m16 e : ℤ) := by
  induction e with
  | v n =>
    have pos : (0 : ℤ) ≤ ints ρ n := Int.natCast_nonneg _
    simp only [E.int, mag, abs_of_nonneg pos]
    refine Int.ofNat_le.mpr ?_
    cases hm : m8.testBit n
    · cases hn : m16.testBit n
      · exact (ZMod.val_lt _).le
      · exact h16 n hn
    · exact h8 n hm
  | c k => simp [E.int, mag]
  | zero => simp [E.int, mag]
  | one => simp [E.int, mag]
  | neg a ih => simpa [E.int, mag] using ih
  | add a b iha ihb =>
    simp only [E.int, mag, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add iha ihb)
  | sub a b iha ihb =>
    simp only [E.int, mag, Nat.cast_add]
    exact (abs_sub _ _).trans (add_le_add iha ihb)
  | mul a b iha ihb =>
    simp only [E.int, mag, Nat.cast_mul, abs_mul]
    exact mul_le_mul iha ihb (abs_nonneg _) (Int.natCast_nonneg _)

/-- A derived equation between small integers holds over the integers. -/
theorem int_zero {ρ : ℕ → F} {m8 m16 : ℕ} (h8 : Marked ρ m8 255) (h16 : Marked ρ m16 65535)
    {e : E} (h : e.ev ρ = 0) (hm : mag m8 m16 e < KB) : e.int (ints ρ) = 0 := by
  have bound := mag_sound h8 h16 e
  have hm : (mag m8 m16 e : ℤ) < 2130706433 := by exact_mod_cast hm
  rw [abs_le] at bound
  exact vanishes ⟨by omega, by omega⟩ ((E.int_cast ρ e).trans h)

/-! ### Field operations -/

/-- The value of a list of coefficients at 256. -/
def horner (σ : ℕ → ℤ) (l : List E) : ℤ := l.foldr (fun a t => a.int σ + 256 * t) 0

theorem horner_cons (σ : ℕ → ℤ) (a : E) (l : List E) :
    horner σ (a :: l) = a.int σ + 256 * horner σ l := rfl

def addX : List E → List E → List E
  | [], b => b
  | a :: as, [] => a :: as
  | a :: as, b :: bs => .add a b :: addX as bs

theorem addX_horner (σ : ℕ → ℤ) : ∀ a b : List E,
    horner σ (addX a b) = horner σ a + horner σ b
  | [], b => by simp [addX, horner]
  | a :: as, [] => by simp [addX, horner]
  | a :: as, b :: bs => by
    simp only [addX, horner_cons, addX_horner σ as bs, E.int]
    ring

def negX (a : List E) : List E := a.map .neg

theorem negX_horner (σ : ℕ → ℤ) : ∀ a : List E, horner σ (negX a) = -horner σ a
  | [] => by simp [negX, horner]
  | a :: as => by
    have := negX_horner σ as
    unfold negX at this ⊢
    simp only [List.map_cons, horner_cons, this, E.int]
    ring

/-- The product of two expressions without the products by zero. -/
def times : E → E → E
  | .zero, _ => .zero
  | _, .zero => .zero
  | a, b => .mul a b

theorem times_int (σ : ℕ → ℤ) (a b : E) : (times a b).int σ = a.int σ * b.int σ := by
  unfold times
  split <;> simp [E.int]

def mulX : List E → List E → List E
  | [], _ => []
  | a :: as, b => addX (b.map (times a)) (.zero :: mulX as b)

theorem scaleX_horner (σ : ℕ → ℤ) (a : E) : ∀ b : List E,
    horner σ (b.map (times a)) = a.int σ * horner σ b
  | [] => by simp [horner]
  | b :: bs => by
    rw [List.map_cons, horner_cons, horner_cons, scaleX_horner σ a bs, times_int]
    ring

theorem mulX_horner (σ : ℕ → ℤ) : ∀ a b : List E,
    horner σ (mulX a b) = horner σ a * horner σ b
  | [], b => by simp [mulX, horner]
  | a :: as, b => by
    simp only [mulX, addX_horner, scaleX_horner, horner_cons, mulX_horner σ as b, E.int]
    ring

/-- An operand: columns or constants, from the least significant limb. -/
inductive Opd where
  | cols (ns : List ℕ)
  | num (ks : List ℕ)

def lit : ℕ → E
  | 0 => .zero
  | k + 1 => .c (k + 1)

theorem lit_int (σ : ℕ → ℤ) (k : ℕ) : (lit k).int σ = (k : ℤ) := by
  cases k <;> simp [lit, E.int]

def Opd.es : Opd → List E
  | .cols ns => ns.map .v
  | .num ks => ks.map lit

/-- The little-endian base-256 value of an operand on a row. -/
def Opd.val (ρ : ℕ → F) : Opd → ℤ
  | .cols ns => limbs (ns.map ρ)
  | .num ks => ((ks.foldr (fun a t => a + 256 * t) 0 : ℕ) : ℤ)

theorem Opd.es_horner (ρ : ℕ → F) : ∀ a : Opd, horner (ints ρ) a.es = a.val ρ
  | .cols ns => by
    simp only [Opd.es, Opd.val]
    induction ns with
    | nil => rfl
    | cons n ns ih =>
      rw [List.map_cons, horner_cons, ih]
      rfl
  | .num ks => by
    simp only [Opd.es, Opd.val]
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      rw [List.map_cons, horner_cons, ih, lit_int, List.foldr_cons]
      push_cast
      rfl

/-- A field operation of a row: the sum of the products and of the summands is the result plus
the carry times the modulus. -/
structure Op where
  prods : List (Opd × Opd)
  sums : List Opd
  res : Opd
  carry : List ℕ
  modulus : Opd

/-- The integer identity of an operation. -/
def Op.claim (ρ : ℕ → F) (o : Op) : Prop :=
  (o.prods.map fun t => t.1.val ρ * t.2.val ρ).sum + (o.sums.map (Opd.val ρ)).sum =
    o.res.val ρ + limbs (o.carry.map ρ) * o.modulus.val ρ

def Op.left (o : Op) : List E :=
  o.prods.foldr (fun t acc => addX (mulX t.1.es t.2.es) acc)
    (o.sums.foldr (fun s acc => addX s.es acc) [])

/-- The coefficients of `left - res - carry modulus - (wit - offset) (X - 256)`. -/
def Op.coefs (o : Op) (wit : List ℕ) (offset : ℕ) : List E :=
  let q := wit.map fun n => E.sub (.v n) (.c offset)
  addX o.left (addX (negX o.res.es) (addX (negX (mulX (Opd.cols o.carry).es o.modulus.es))
    (addX (q.map (E.mul (.c 256))) (.zero :: negX q))))

theorem left_horner (ρ : ℕ → F) (o : Op) : horner (ints ρ) o.left =
    (o.prods.map fun t => t.1.val ρ * t.2.val ρ).sum + (o.sums.map (Opd.val ρ)).sum := by
  unfold Op.left
  have sums : ∀ l : List Opd, horner (ints ρ) (l.foldr (fun s acc => addX s.es acc) []) =
      (l.map (Opd.val ρ)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons s l ih => rw [List.foldr_cons, addX_horner, ih, Opd.es_horner, List.map_cons,
        List.sum_cons]
  induction o.prods with
  | nil => rw [List.foldr_nil, sums, List.map_nil, List.sum_nil, zero_add]
  | cons t l ih =>
    rw [List.foldr_cons, addX_horner, ih, mulX_horner, Opd.es_horner, Opd.es_horner,
      List.map_cons, List.sum_cons, add_assoc]

theorem coefs_horner (ρ : ℕ → F) (o : Op) (wit : List ℕ) (offset : ℕ) :
    horner (ints ρ) (o.coefs wit offset) =
      (o.prods.map fun t => t.1.val ρ * t.2.val ρ).sum + (o.sums.map (Opd.val ρ)).sum -
        (o.res.val ρ + limbs (o.carry.map ρ) * o.modulus.val ρ) := by
  have scale : ∀ l : List E, horner (ints ρ) (l.map (E.mul (.c 256))) =
      256 * horner (ints ρ) l := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, horner_cons, horner_cons, ih]
      simp only [E.int]
      push_cast
      ring
  simp only [Op.coefs, addX_horner, left_horner, negX_horner, mulX_horner, Opd.es_horner, scale,
    horner_cons, E.int]
  simp only [Opd.val]
  ring

/-- Every coefficient follows from the extracted equations and is small. -/
def zeros (cs : List (List C)) (m8 m16 : ℕ) : List E → List Cert → Bool
  | [], [] => true
  | e :: es, c :: t => derive cs e c && (Nat.blt (mag m8 m16 e) KB && zeros cs m8 m16 es t)
  | _, _ => false

theorem zeros_sound {ρ : ℕ → F} {cs : List (List C)} {m8 m16 : ℕ} (h : Sat ρ cs)
    (h8 : Marked ρ m8 255) (h16 : Marked ρ m16 65535) : ∀ (l : List E) (c : List Cert),
    zeros cs m8 m16 l c = true → horner (ints ρ) l = 0
  | [], [], _ => rfl
  | e :: es, c :: t, hz => by
    simp only [zeros, Bool.and_eq_true_iff] at hz
    obtain ⟨h1, h2, h3⟩ := hz
    rw [horner_cons, zeros_sound h h8 h16 es t h3,
      int_zero h8 h16 (derive_sound h h1) (by simpa using h2)]
    rfl
  | [], _ :: _, hz => by cases hz
  | _ :: _, [], hz => by cases hz

/-- An accepted certificate proves the integer identity of the operation. -/
theorem Op.sound {ρ : ℕ → F} {cs : List (List C)} {m8 m16 : ℕ} (h : Sat ρ cs)
    (h8 : Marked ρ m8 255) (h16 : Marked ρ m16 65535) {o : Op} {wit : List ℕ} {offset : ℕ}
    {c : List Cert} (hc : zeros cs m8 m16 (o.coefs wit offset) c = true) : o.claim ρ := by
  have := zeros_sound h h8 h16 _ _ hc
  rw [coefs_horner] at this
  exact sub_eq_zero.mp this

/-! ### Comparison of limbs -/

/-- A comparison of two operands. The flags are listed from the least significant limb. -/
structure LtOp where
  flags : List ℕ
  lhs : Opd
  rhs : Opd

/-- The certificates of a comparison: each flag is a bit, the flags sum to one, each limb above
the flag agrees, and the two selected limbs are compared by constraint `at`. -/
structure LtCert where
  bits : List Cert
  one : Cert
  chain : List Cert
  place : ℕ × ℕ
  left : Cert
  right : Cert

def sumE : List ℕ → E
  | [] => .zero
  | [n] => .v n
  | n :: t => .add (.v n) (sumE t)

/-- The sum of products of flags and limbs. -/
def dotE : List ℕ → List E → E
  | f :: fs, r :: rs => .add (times r (.v f)) (dotE fs rs)
  | _, _ => .zero

def bitsOk (cs : List (List C)) : List ℕ → List Cert → Bool
  | [], [] => true
  | f :: fs, c :: t => derive cs (.mul (.v f) (.sub (.v f) .one)) c && bitsOk cs fs t
  | _, _ => false

def chainOk (cs : List (List C)) : List ℕ → List E → List E → List Cert → Bool
  | [], [], [], [] => true
  | f :: fs, r :: rs, q :: qs, c :: t =>
    derive cs (.mul (.sub (sumE (f :: fs)) .one) (.sub r q)) c && chainOk cs fs rs qs t
  | _, _, _, _ => false

/-- A byte column or a constant below 256. -/
def limb (m8 : ℕ) : E → Bool
  | .v n => m8.testBit n
  | .c k => Nat.ble k 255
  | .zero => true
  | .one => true
  | _ => false

def LtOp.check (cs : List (List C)) (m8 : ℕ) (o : LtOp) (c : LtCert) : Bool :=
  bitsOk cs o.flags c.bits && (derive cs (.sub (sumE o.flags) .one) c.one &&
    (chainOk cs o.flags o.lhs.es o.rhs.es c.chain &&
      (match at' cs c.place.1 c.place.2 with
        | .lt a b => derive cs (.sub a (dotE o.flags o.lhs.es)) c.left &&
            derive cs (.sub b (dotE o.flags o.rhs.es)) c.right
        | _ => false) &&
      (o.lhs.es.all (limb m8) && (o.rhs.es.all (limb m8) && Nat.blt o.flags.length 256))))

/-- The value on a row of a sum of flags. -/
theorem sumE_ev (ρ : ℕ → F) : ∀ l : List ℕ, (sumE l).ev ρ = (l.map ρ).sum
  | [] => rfl
  | [n] => by simp [sumE, E.ev]
  | n :: m :: t => by
    rw [sumE, E.ev, sumE_ev ρ (m :: t), List.map_cons, List.sum_cons]
    · rfl
    · simp

theorem times_ev (ρ : ℕ → F) (a b : E) : (times a b).ev ρ = a.ev ρ * b.ev ρ := by
  unfold times
  split <;> simp [E.ev]

theorem bits_sound {ρ : ℕ → F} {cs : List (List C)} (h : Sat ρ cs) : ∀ (l : List ℕ)
    (c : List Cert), bitsOk cs l c = true → ∀ x ∈ l.map ρ, x = 0 ∨ x = 1
  | [], [], _, x, hx => by simp at hx
  | f :: fs, c :: t, hb, x, hx => by
    simp only [bitsOk, Bool.and_eq_true_iff] at hb
    rw [List.map_cons] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have := derive_sound h hb.1
      simp only [E.ev] at this
      rcases mul_eq_zero.mp this with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    · exact bits_sound h fs t hb.2 x hx
  | [], _ :: _, hb, _, _ => by cases hb
  | _ :: _, [], hb, _, _ => by cases hb

theorem limb_val {ρ : ℕ → F} {m8 : ℕ} (h8 : Marked ρ m8 255) {e : E} (h : limb m8 e = true) :
    (((e.ev ρ).val : ℕ) : ℤ) = e.int (ints ρ) ∧ (e.ev ρ).val ≤ 255 := by
  cases e with
  | v n => exact ⟨rfl, h8 n h⟩
  | c k =>
    have hk : k ≤ 255 := Nat.le_of_ble_eq_true h
    have : ((k : ℕ) : F).val = k := ZMod.val_natCast_of_lt (by unfold KB; omega)
    simp only [E.ev, E.int, this]
    exact ⟨trivial, hk⟩
  | zero => exact ⟨rfl, by simp [E.ev]⟩
  | one => exact ⟨rfl, show (1 : F).val ≤ 255 by decide⟩
  | neg a => cases h
  | add a b => cases h
  | sub a b => cases h
  | mul a b => cases h

/-- Limbs agree where neither their flag nor the flag of a more significant limb is set. -/
theorem chain_eq {ρ : ℕ → F} {cs : List (List C)} {m8 : ℕ} (h : Sat ρ cs)
    (h8 : Marked ρ m8 255) : ∀ (fs : List ℕ) (rs qs : List E) (c : List Cert),
    chainOk cs fs rs qs c = true → (∀ e ∈ rs, limb m8 e = true) → (∀ e ∈ qs, limb m8 e = true) →
    (∀ x ∈ fs.map ρ, x = 0) →
    horner (ints ρ) rs = horner (ints ρ) qs ∧ (dotE fs rs).ev ρ = 0 ∧ (dotE fs qs).ev ρ = 0
  | [], [], [], [], _, _, _, _ => ⟨rfl, rfl, rfl⟩
  | f :: fs, r :: rs, q :: qs, c :: t, hc, hr, hq, hz => by
    simp only [chainOk, Bool.and_eq_true_iff] at hc
    obtain ⟨e1, e2, e3⟩ := chain_eq h h8 fs rs qs t hc.2
      (fun e he => hr e (List.mem_cons_of_mem _ he)) (fun e he => hq e (List.mem_cons_of_mem _ he))
      (fun x hx => hz x (by rw [List.map_cons]; exact List.mem_cons_of_mem _ hx))
    have hf : ρ f = 0 := hz _ (by rw [List.map_cons]; exact List.mem_cons_self)
    have key := derive_sound h hc.1
    simp only [E.ev] at key
    rw [sumE_ev, List.sum_eq_zero hz] at key
    have same : r.ev ρ = q.ev ρ := by linear_combination (-1 : F) * key
    have int : r.int (ints ρ) = q.int (ints ρ) := by
      rw [← (limb_val h8 (hr r List.mem_cons_self)).1, ← (limb_val h8 (hq q List.mem_cons_self)).1,
        same]
    refine ⟨by rw [horner_cons, horner_cons, e1, int], ?_, ?_⟩
    · simp only [dotE, E.ev, times_ev, hf, e2, mul_zero, add_zero]
    · simp only [dotE, E.ev, times_ev, hf, e3, mul_zero, add_zero]
  | [], [], [], _ :: _, hc, _, _, _ => by cases hc
  | [], [], _ :: _, _, hc, _, _, _ => by cases hc
  | [], _ :: _, _, _, hc, _, _, _ => by cases hc
  | _ :: _, [], _, _, hc, _, _, _ => by cases hc
  | _ :: _, _ :: _, [], _, hc, _, _, _ => by cases hc
  | _ :: _, _ :: _, _ :: _, [], hc, _, _, _ => by cases hc

/-- If one flag is set, the limb it selects decides the comparison. -/
theorem chain_lt {ρ : ℕ → F} {cs : List (List C)} {m8 : ℕ} (h : Sat ρ cs)
    (h8 : Marked ρ m8 255) : ∀ (fs : List ℕ) (rs qs : List E) (c : List Cert),
    chainOk cs fs rs qs c = true → (∀ e ∈ rs, limb m8 e = true) → (∀ e ∈ qs, limb m8 e = true) →
    fs.length < 256 → (∀ x ∈ fs.map ρ, x = 0 ∨ x = 1) → (fs.map ρ).sum = 1 →
    ((dotE fs rs).ev ρ).val < ((dotE fs qs).ev ρ).val →
    horner (ints ρ) rs < horner (ints ρ) qs
  | [], _, _, _, _, _, _, _, _, hs, _ => by
    rw [List.map_nil, List.sum_nil] at hs
    exact absurd hs (by decide)
  | f :: fs, r :: rs, q :: qs, c :: t, hc, hr, hq, hl, hb, hs, hlt => by
    simp only [chainOk, Bool.and_eq_true_iff] at hc
    have hr' : ∀ e ∈ rs, limb m8 e = true := fun e he => hr e (List.mem_cons_of_mem _ he)
    have hq' : ∀ e ∈ qs, limb m8 e = true := fun e he => hq e (List.mem_cons_of_mem _ he)
    have hb' : ∀ x ∈ fs.map ρ, x = 0 ∨ x = 1 := fun x hx =>
      hb x (by rw [List.map_cons]; exact List.mem_cons_of_mem _ hx)
    obtain ⟨vr, br⟩ := limb_val h8 (hr r List.mem_cons_self)
    obtain ⟨vq, bq⟩ := limb_val h8 (hq q List.mem_cons_self)
    rw [List.length_cons] at hl
    rw [List.map_cons, List.sum_cons] at hs
    simp only [dotE, E.ev, times_ev] at hlt
    rw [horner_cons, horner_cons, ← vr, ← vq]
    rcases hb _ (by rw [List.map_cons]; exact List.mem_cons_self) with hf | hf
    · rw [hf, zero_add] at hs
      rw [hf, mul_zero, mul_zero, zero_add, zero_add] at hlt
      have := chain_lt h h8 fs rs qs t hc.2 hr' hq' (by omega) hb' hs hlt
      omega
    · rw [hf] at hs hlt
      have zero := flags_zero _ hb' (by rw [List.length_map]; unfold KB; omega)
        (show (fs.map ρ).sum = 0 by linear_combination hs)
      obtain ⟨e1, e2, e3⟩ := chain_eq h h8 fs rs qs t hc.2 hr' hq' zero
      rw [e2, e3, mul_one, mul_one, add_zero, add_zero] at hlt
      omega
  | _ :: _, [], _, _, hc, _, _, _, _, _, _ => by cases hc
  | _ :: _, _ :: _, [], _, hc, _, _, _, _, _, _ => by cases hc
  | _ :: _, _ :: _, _ :: _, [], hc, _, _, _, _, _, _ => by cases hc

/-- An accepted certificate proves the comparison over the integers. -/
theorem LtOp.sound {ρ : ℕ → F} {cs : List (List C)} {m8 : ℕ} (h : Sat ρ cs)
    (h8 : Marked ρ m8 255) {o : LtOp} {c : LtCert} (hc : o.check cs m8 c = true) :
    o.lhs.val ρ < o.rhs.val ρ := by
  simp only [LtOp.check, Bool.and_eq_true_iff] at hc
  obtain ⟨h1, h2, ⟨h3, h4⟩, h5, h6, h7⟩ := hc
  have place := h c.place.1 c.place.2
  cases hp : at' cs c.place.1 c.place.2 with
  | eq => rw [hp] at h4; cases h4
  | le => rw [hp] at h4; cases h4
  | bound => rw [hp] at h4; cases h4
  | lt a b =>
    rw [hp] at h4 place
    simp only [Bool.and_eq_true_iff] at h4
    have ea := derive_sound h h4.1
    have eb := derive_sound h h4.2
    have es := derive_sound h h2
    simp only [E.ev, sumE_ev] at ea eb es
    have place : (a.ev ρ).val < (b.ev ρ).val := place
    rw [sub_eq_zero.mp ea, sub_eq_zero.mp eb] at place
    rw [← Opd.es_horner, ← Opd.es_horner]
    exact chain_lt h h8 _ _ _ _ h3 (List.all_eq_true.mp h5) (List.all_eq_true.mp h6)
      (by simpa using h7) (bits_sound h _ _ h1) (sub_eq_zero.mp es) place

/-! ### Equal columns and fixed columns -/

/-- Two lists of columns agree by the extracted equations. -/
def same (cs : List (List C)) : List ℕ → List ℕ → List Cert → Bool
  | [], [], [] => true
  | n :: ns, m :: ms, c :: t => derive cs (.sub (.v n) (.v m)) c && same cs ns ms t
  | _, _, _ => false

theorem same_sound {ρ : ℕ → F} {cs : List (List C)} (h : Sat ρ cs) : ∀ (ns ms : List ℕ)
    (c : List Cert), same cs ns ms c = true → ns.map ρ = ms.map ρ
  | [], [], [], _ => rfl
  | n :: ns, m :: ms, c :: t, hc => by
    simp only [same, Bool.and_eq_true_iff] at hc
    have : ρ n - ρ m = 0 := derive_sound h hc.1
    rw [List.map_cons, List.map_cons, sub_eq_zero.mp this, same_sound h ns ms t hc.2]
  | [], [], _ :: _, hc => by cases hc
  | [], _ :: _, _, hc => by cases hc
  | _ :: _, [], _, hc => by cases hc
  | _ :: _, _ :: _, [], hc => by cases hc

/-- Replace a column by a constant. -/
def E.fix (n k : ℕ) : E → E
  | .v m => bif Nat.beq m n then lit k else .v m
  | .c a => .c a
  | .zero => .zero
  | .one => .one
  | .neg a => .neg (a.fix n k)
  | .add a b => .add (a.fix n k) (b.fix n k)
  | .sub a b => .sub (a.fix n k) (b.fix n k)
  | .mul a b => .mul (a.fix n k) (b.fix n k)

def C.fix (n k : ℕ) : C → C
  | .eq a => .eq (a.fix n k)
  | .le a b => .le (a.fix n k) b
  | .bound a b => .bound (a.fix n k) b
  | .lt a b => .lt (a.fix n k) (b.fix n k)

/-- The relation with one column replaced by a constant. -/
def fixed (n k : ℕ) (cs : List (List C)) : List (List C) := cs.map (List.map (C.fix n k))

theorem E.fix_ev {ρ : ℕ → F} {n k : ℕ} (h : ρ n = (k : F)) (e : E) :
    (e.fix n k).ev ρ = e.ev ρ := by
  induction e with
  | v m =>
    cases hm : Nat.beq m n
    · simp [E.fix, hm]
    · have := Nat.eq_of_beq_eq_true hm
      subst this
      have : ∀ j : ℕ, (lit j).ev ρ = (j : F) := fun j => by cases j <;> simp [lit, E.ev]
      simp only [E.fix, hm, Bool.cond_true, this, E.ev, h]
  | c => rfl
  | zero => rfl
  | one => rfl
  | neg a ih => simp only [E.fix, E.ev, ih]
  | add a b iha ihb => simp only [E.fix, E.ev, iha, ihb]
  | sub a b iha ihb => simp only [E.fix, E.ev, iha, ihb]
  | mul a b iha ihb => simp only [E.fix, E.ev, iha, ihb]

/-- A row on which the column has the constant value satisfies the specialized relation. -/
theorem Sat.fixed {ρ : ℕ → F} {cs : List (List C)} (h : Sat ρ cs) {n k : ℕ}
    (hn : ρ n = (k : F)) : Sat ρ (fixed n k cs) := by
  intro i p
  have := h i p
  have row : (Rows.fixed n k cs).getD i [] = (cs.getD i []).map (C.fix n k) := by
    unfold Rows.fixed
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases cs[i]? <;> rfl
  have entry : ∀ l : List C, (l.map (C.fix n k)).getD p (.eq .zero) =
      (l.getD p (.eq .zero)).fix n k := by
    intro l
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases l[p]? <;> rfl
  unfold at' at this ⊢
  rw [row, entry]
  cases hc : (cs.getD i []).getD p (.eq .zero) with
  | eq a => rw [hc] at this; simpa only [C.fix, C.holds, E.fix_ev hn] using this
  | le a b => rw [hc] at this; simpa only [C.fix, C.holds, E.fix_ev hn] using this
  | bound a b => rw [hc] at this; simpa only [C.fix, C.holds, E.fix_ev hn] using this
  | lt a b => rw [hc] at this; simpa only [C.fix, C.holds, E.fix_ev hn] using this

end

end ZirenDet.Bridge.Precompile.Rows
