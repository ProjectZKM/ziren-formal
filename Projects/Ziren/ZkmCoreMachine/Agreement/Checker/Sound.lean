module

public import Projects.Ziren.ZkmCoreMachine.Agreement.Checker.Relation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.Prime

@[expose] public noncomputable section

/-! A row that satisfies the exported chip satisfies every conjunct of a checked relation. -/
namespace Ziren.Agreement
open Lib.StraightLine zkm_recursion_core

/-- The facts about the Byte table that the extractor relies on. -/
structure ByteTable (T : Nat → Nat → Nat → Nat → Nat → Prop) : Prop where
  first : ∀ {op a r b c}, T op a r b c → a ≤ limit op 1 b
  left : ∀ {op a r b c}, T op a r b c → op ≠ 10 → b ≤ limit op 3 0
  right : ∀ {op a r b c}, T op a r b c → op ≠ 10 → c ≤ limit op 4 0
  and : ∀ {a r b c}, T 0 a r b c → a = b &&& c
  less : ∀ {a r b c}, T 6 a r b c → a = if b < c then 1 else 0
  high : ∀ {a r b c}, T 7 a r b c → a = b / 128
  zero : T 0 0 0 0 0 ∧ T 1 0 0 0 0 ∧ T 2 0 0 0 0 ∧ T 9 255 0 0 0 ∧ T 5 0 0 0 0

set_option maxRecDepth 100000 in
instance prime : Fact (Nat.Prime modulus) := ⟨by norm_num⟩

/-! ### The values of the variables -/

theorem update_same (s : Nat → F) (i : Nat) (x : F) : update s i x i = x := by
  unfold update; simp

theorem update_other (s : Nat → F) {i j : Nat} (x : F) (h : i ≠ j) : update s i x j = s j := by
  unfold update
  split
  · rename_i e; exact absurd (Nat.eq_of_beq_eq_true e) h
  · rfl

theorem earlier_value {n : Nat} {t : Term} (h : earlier n t = true) {s s' : Nat → F}
    (eq : ∀ i < n, s i = s' i) : t.at s = t.at s' := by
  have split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by simpa using h
  induction t with
  | num | inv => rfl
  | var i => exact eq i (by simpa [earlier] using h)
  | entry i => rfl
  | add a b iha ihb =>
    obtain ⟨h1, h2⟩ := split (h : (earlier n a && earlier n b) = true)
    exact congrArg₂ (· + ·) (iha h1) (ihb h2)
  | sub a b iha ihb =>
    obtain ⟨h1, h2⟩ := split (h : (earlier n a && earlier n b) = true)
    exact congrArg₂ (· - ·) (iha h1) (ihb h2)
  | mul a b iha ihb =>
    obtain ⟨h1, h2⟩ := split (h : (earlier n a && earlier n b) = true)
    exact congrArg₂ (· * ·) (iha h1) (ihb h2)
  | neg a iha => exact congrArg Neg.neg (iha h)

theorem ordered_cons {d : Definition} {defs : List Definition} {n : Nat}
    (h : ordered (d :: defs) n = true) :
    n ≤ d.name ∧ earlier d.name d.term = true ∧ ordered defs (d.name + 1) = true := by
  change (Nat.ble n d.name && earlier d.name d.term && ordered defs (Nat.succ d.name)) = true at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1.1, h.1.2, h.2⟩

theorem assign_earlier {defs : List Definition} {n : Nat} (h : ordered defs n = true)
    (s : Nat → F) {i : Nat} (hi : i < n) : assign defs s i = s i := by
  induction defs generalizing n s with
  | nil => rfl
  | cons d defs ih =>
    obtain ⟨h1, _, h3⟩ := ordered_cons h
    change assign defs (update s d.name (d.term.at s)) i = s i
    rw [ih h3 _ (by omega), update_other _ _ (by omega)]

theorem assign_defined {defs : List Definition} {n : Nat} (h : ordered defs n = true)
    (s : Nat → F) {d : Definition} (hd : d ∈ defs) :
    assign defs s d.name = d.term.at (assign defs s) := by
  induction defs generalizing n s with
  | nil => exact absurd hd List.not_mem_nil
  | cons d' defs ih =>
    obtain ⟨h1, h2, h3⟩ := ordered_cons h
    rcases List.mem_cons.mp hd with rfl | hd
    · change assign defs (update s d.name (d.term.at s)) d.name =
        d.term.at (assign defs (update s d.name (d.term.at s)))
      rw [assign_earlier h3 _ (Nat.lt_succ_self _), update_same]
      refine earlier_value h2 fun i hi => ?_
      rw [assign_earlier h3 _ (by omega), update_other _ _ (by omega)]
    · exact ih h3 _ hd

theorem alike_value {x y : Term} (h : alike x y = true) (s : Nat → F) : x.at s = y.at s := by
  have split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by simpa using h
  induction x generalizing y with
  | num n =>
    cases y with
    | num k => rw [Nat.eq_of_beq_eq_true (show Nat.beq n k = true from h)]
    | _ => exact absurd h (by simp [alike])
  | inv n =>
    cases y with
    | inv k => rw [Nat.eq_of_beq_eq_true (show Nat.beq n k = true from h)]
    | _ => exact absurd h (by simp [alike])
  | var n =>
    cases y with
    | var k => rw [Nat.eq_of_beq_eq_true (show Nat.beq n k = true from h)]
    | _ => exact absurd h (by simp [alike])
  | entry i => exact absurd h (by simp [alike])
  | add a b iha ihb =>
    cases y with
    | add c d =>
      obtain ⟨h1, h2⟩ := split (h : (alike a c && alike b d) = true)
      exact congrArg₂ (· + ·) (iha h1) (ihb h2)
    | _ => exact absurd h (by simp [alike])
  | sub a b iha ihb =>
    cases y with
    | sub c d =>
      obtain ⟨h1, h2⟩ := split (h : (alike a c && alike b d) = true)
      exact congrArg₂ (· - ·) (iha h1) (ihb h2)
    | _ => exact absurd h (by simp [alike])
  | mul a b iha ihb =>
    cases y with
    | mul c d =>
      obtain ⟨h1, h2⟩ := split (h : (alike a c && alike b d) = true)
      exact congrArg₂ (· * ·) (iha h1) (ihb h2)
    | _ => exact absurd h (by simp [alike])
  | neg a iha =>
    cases y with
    | neg c => exact congrArg Neg.neg (iha (show alike a c = true from h))
    | _ => exact absurd h (by simp [alike])

theorem definition_mem {defs : List Definition} {i : Nat} {t : Term}
    (h : definition defs i = some t) : ∃ d ∈ defs, d.name = i ∧ d.term = t := by
  induction defs with
  | nil => exact absurd h (by simp [definition])
  | cons d defs ih =>
    change (match Nat.beq d.name i with
      | true => some d.term
      | false => definition defs i) = some t at h
    split at h
    · rename_i e
      exact ⟨d, List.mem_cons_self, Nat.eq_of_beq_eq_true e, Option.some.inj h⟩
    · obtain ⟨d', hd, h⟩ := ih h
      exact ⟨d', List.mem_cons_of_mem _ hd, h⟩

theorem polys_holds {defs : List Definition} {s : Nat → F}
    (eq : ∀ d ∈ defs, s d.name = d.term.at s) {l : Known} (hl : l.Holds s) :
    (polys defs l).Holds s := by
  induction defs generalizing l with
  | nil => exact hl
  | cons d defs ih =>
    have rest := fun d' h => eq d' (List.mem_cons_of_mem d h)
    change Known.Holds (match d.entry with
      | some _ => polys defs l
      | none => polys defs ((d.name, expand l d.term) :: l)) s
    split
    · exact ih rest hl
    · refine ih rest fun x hx q hq => ?_
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (eq d List.mem_cons_self).trans (expand_value hl _ hq)
      · exact hl x hx q hq

/-! ### A row -/

variable {T : Nat → Nat → Nat → Nat → Nat → Prop} {c : Chip} {r : Relation} {p m v : Nat → F}

/-- The values of the variables `s` are those of a row. -/
structure Values (c : Chip) (r : Relation) (p m v s : Nat → F) : Prop where
  agrees : r.layout.Agrees r.env p m v s
  defined : ∀ d ∈ r.defs, s d.name = d.term.at s
  known : ∀ d ∈ named r.defs, s d.1 = entries c.folder.native c.folder.consts p m v d.2
  polys : r.known.Holds s

theorem entriesCheck_value {defs : List Definition} {s : Nat → F}
    (agrees : r.layout.Agrees r.env p m v s) (eq : ∀ d ∈ defs, s d.name = d.term.at s)
    {l : List (Nat × Nat)}
    (hl : ∀ d ∈ l, s d.1 = entries c.folder.native c.folder.consts p m v d.2)
    (h : entriesCheck c r defs l = true) :
    ∀ d ∈ named defs, s d.1 = entries c.folder.native c.folder.consts p m v d.2 := by
  induction defs generalizing l with
  | nil => intro d hd; exact absurd hd (by simp [named])
  | cons d defs ih =>
    have rest := fun d' h => eq d' (List.mem_cons_of_mem d h)
    change (match d.entry with
      | none => entriesCheck c r defs l
      | some i => same l (entryTerm c r i) d.term && entriesCheck c r defs ((d.name, i) :: l)) =
        true at h
    intro x hx
    cases he : d.entry with
    | none =>
      rw [he] at h
      exact ih rest hl h x (by simpa [named, he] using hx)
    | some i =>
      rw [he] at h
      have h : (same l (entryTerm c r i) d.term && entriesCheck c r defs ((d.name, i) :: l)) =
        true := h
      rw [Bool.and_eq_true] at h
      have e : s d.name = entries c.folder.native c.folder.consts p m v i := by
        rw [eq d List.mem_cons_self, Term.at, ← same_value _ hl h.1]
        exact node_value agrees (fun j => convert_value agrees _ _ j) i
      have hl' : ∀ d' ∈ (d.name, i) :: l,
          s d'.1 = entries c.folder.native c.folder.consts p m v d'.2 := by
        intro d' hd'
        rcases List.mem_cons.mp hd' with rfl | hd'
        · exact e
        · exact hl d' hd'
      have hx : x = (d.name, i) ∨ x ∈ named defs := by simpa [named, he] using hx
      rcases hx with rfl | hx
      · exact e
      · exact ih rest hl' h.2 x hx

/-- The assignment of a relation has the values of the row. -/
theorem row_values (ho : ordered r.defs r.layout.fresh = true)
    (he : entriesCheck c r r.defs [] = true) (chosen : ∀ d ∈ r.env, m d.1 = (d.2 : F)) :
    Values c r p m v (r.values p m v) := by
  have agrees : r.layout.Agrees r.env p m v (r.values p m v) :=
    ⟨fun i hi => assign_earlier ho _ hi, chosen⟩
  have defined : ∀ d ∈ r.defs, r.values p m v d.name = d.term.at (r.values p m v) :=
    fun d hd => assign_defined ho _ hd
  exact ⟨agrees, defined, entriesCheck_value agrees defined (fun _ h => absurd h List.not_mem_nil) he,
    polys_holds defined fun _ h => absurd h List.not_mem_nil⟩

section
variable {s : Nat → F}

theorem affineTerm_value (h : Values c r p m v s) {a : Affine} {t : Term}
    (ht : affineTerm r a = some t) : t.at s = a.value p m v := by
  obtain ⟨n, ts⟩ := a
  have key : ∀ ts t, affineTerm r ⟨n, ts⟩ = some t → t.at s = Affine.value ⟨n, ts⟩ p m v := by
    intro ts
    induction ts with
    | nil =>
      intro t ht
      rw [← Option.some.inj (show some (Term.num n) = some t from ht)]
      exact value_num _ _ _
    | cons q ts ih =>
      intro t ht
      change (match r.layout.source r.env q.1 q.2.1, affineTerm r ⟨n, ts⟩ with
        | some x, some y => some (plus (scale x q.2.2) y)
        | _, _ => none) = some t at ht
      split at ht
      · rename_i x y hx hy
        have e := ih y hy
        rw [← Option.some.inj ht, Term.at, plus_value, scale_value, source_value h.agrees _ hx]
        rw [Term.at] at e
        rw [e]
        change _ = (q.2.2 : F) * inputs 0 p m v q.1 q.2.1 + Affine.value ⟨n, ts⟩ p m v
        ring
      · exact absurd ht (by simp)
  exact key ts t ht

theorem isForm_value (h : Values c r p m v s) {l : Known} (hl : l.Holds s) {x : Term} {a : Affine}
    (hx : isForm r l x a = true) : x.at s = a.value p m v := by
  unfold isForm at hx
  split at hx
  · rename_i y hy
    rw [Term.at, equal_value hl _ hx]
    exact affineTerm_value h hy
  · exact absurd hx (by simp)

theorem constraint_zero (row : Row T c p m v) (h : Values c r p m v s) {k : Nat}
    (hk : Nat.blt k c.folder.count = true) :
    (constraintTerm c r k).value (entries c.folder.native c.folder.consts p m v) s = 0 := by
  rw [constraintTerm, convert_value h.agrees]
  exact row.zero _ (List.mem_map.mpr ⟨k, List.mem_range.mpr (by simpa using hk), rfl⟩)

/-- Terms of sources, gates and lookups hold no entry, so that their value does not depend on
the values of the entries whenever they expand. -/
theorem equal_zero {l : Known} (hl : l.Holds s) (e : Nat → F) {x y : Term}
    (h : equal l x y = true) : x.at s = y.value e s := by
  unfold equal at h
  split at h
  · rename_i z
    have h1 := expand_value hl (fun _ => 0) z
    have h2 := expand_value hl e z
    rw [value_sub, poly_nil] at h1 h2
    have key : ∀ {t : Term} {q : Poly}, expand l t = some q → t.at s = t.value e s :=
      fun hq => (expand_value hl _ hq).trans (expand_value hl _ hq).symm
    obtain ⟨a, b, ha, hb, _⟩ := both_some
      (z : both (fun a b => sum a (negate b)) (expand l x) (expand l y) = some [])
    rw [key ha]
    exact sub_eq_zero.mp h2
  · exact absurd h (by simp)

theorem bit_of_square {x : F} (h : x * (x - 1) = 0) : x = 0 ∨ x = 1 := by
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

theorem square_of_bit {x : F} (h : x = 0 ∨ x = 1) : x * (x - 1) = 0 := by
  rcases h with rfl | rfl <;> ring

theorem no_known : Known.Holds [] s := fun _ h => absurd h List.not_mem_nil

theorem affineTerm_entries (h : Values c r p m v s) {a : Affine} {y : Term}
    (hy : affineTerm r a = some y) (e : Nat → F) : y.value e s = y.at s := by
  obtain ⟨n, ts⟩ := a
  induction ts generalizing y with
  | nil => rw [← Option.some.inj (show some (Term.num n) = some y from hy)]; rfl
  | cons q ts ih =>
    change (match r.layout.source r.env q.1 q.2.1, affineTerm r ⟨n, ts⟩ with
      | some x, some y => some (plus (scale x q.2.2) y)
      | _, _ => none) = some y at hy
    split at hy
    · rename_i a b ha hb
      rw [← Option.some.inj hy, Term.at, plus_value, plus_value, scale_value, scale_value,
        source_value h.agrees _ ha, source_value h.agrees _ ha, ih hb]
    · exact absurd hy (by simp)

theorem sourceTerm_zero (row : Row T c p m v) (h : Values c r p m v s) {q : Source} {t : Term}
    (ht : sourceTerm c r q = some t) :
    t.value (entries c.folder.native c.folder.consts p m v) s = 0 := by
  unfold sourceTerm at ht
  split at ht
  · split at ht
    · rename_i hk
      rw [← Option.some.inj ht]
      exact constraint_zero row h hk
    · exact absurd ht (by simp)
  · split at ht
    · rename_i x hx
      split at ht
      · rename_i a h1 h2 h3 h4 ha
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp ht
        have one := isForm_value h no_known h4
        have mem := List.mem_of_getElem? hx
        have bit := row.program x mem h1 h2 (Nat.eq_of_beq_eq_true h3)
          (by rw [← one]; exact (value_num _ _ _).trans_ne (by decide)) a (List.mem_of_getElem? ha)
        rw [← affineTerm_value h hy] at bit
        have e := affineTerm_entries h hy (entries c.folder.native c.folder.consts p m v)
        rw [value_mul, value_sub, value_num, Nat.cast_one, e]
        exact square_of_bit bit
      · exact absurd ht (by simp)
    · exact absurd ht (by simp)
  · exact absurd ht (by simp)

/-- A term that is zero or one and holds no entry of the table. -/
def Bit (s : Nat → F) (t : Term) : Prop :=
  (t.at s = 0 ∨ t.at s = 1) ∧ ∀ e : Nat → F, t.value e s = t.at s

theorem partTerm_zero (row : Row T c p m v) (h : Values c r p m v s) {gates : List Term}
    (bits : ∀ t ∈ gates, Bit s t) {q : Source} {t : Term} (ht : partTerm c r gates q = some t) :
    t.value (entries c.folder.native c.folder.consts p m v) s = 0 := by
  unfold partTerm at ht
  split at ht
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp ht
    obtain ⟨bit, free⟩ := bits y (List.mem_of_getElem? hy)
    rw [value_mul, value_sub, value_num, Nat.cast_one, free]
    exact square_of_bit bit
  · exact sourceTerm_zero row h ht

theorem partsTerm_zero (row : Row T c p m v) (h : Values c r p m v s) {gates : List Term}
    (bits : ∀ t ∈ gates, Bit s t) {parts : List (Source × Term)} {t : Term}
    (ht : partsTerm c r gates parts = some t) :
    t.value (entries c.folder.native c.folder.consts p m v) s = 0 := by
  induction parts generalizing t with
  | nil =>
    rw [← Option.some.inj (show some (Term.num 0) = some t from ht), value_num, Nat.cast_zero]
  | cons q parts ih =>
    change (match partTerm c r gates q.1, partsTerm c r gates parts with
      | some x, some y => some (.add (.mul x q.2) y)
      | _, _ => none) = some t at ht
    split at ht
    · rename_i x y hx hy
      rw [← Option.some.inj ht, value_add, value_mul, partTerm_zero row h bits hx, ih hy]
      ring
    · exact absurd ht (by simp)

theorem gatesCheck_bits (row : Row T c p m v) (h : Values c r p m v s) {gates : List Gate}
    {l : List Term} (bits : ∀ t ∈ l, Bit s t)
    (hg : gatesCheck c r r.known gates l = true) : ∀ g ∈ gates, Bit s g.gate := by
  induction gates generalizing l with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons g gates ih =>
    change ((match partsTerm c r l g.parts with
      | some t => equal r.known (.mul g.gate (.sub g.gate (.num 1))) t
      | none => false) && gatesCheck c r r.known gates (l ++ [g.gate])) = true at hg
    rw [Bool.and_eq_true] at hg
    obtain ⟨h1, h2⟩ := hg
    have bit : Bit s g.gate := by
      split at h1
      · rename_i t ht
        have e := equal_zero h.polys (entries c.folder.native c.folder.consts p m v) h1
        rw [partsTerm_zero row h bits ht, Term.at, value_mul, value_sub, value_num,
          Nat.cast_one] at e
        refine ⟨bit_of_square e, fun e' => ?_⟩
        unfold equal at h1
        split at h1
        · rename_i z
          obtain ⟨_, _, hx, _, _⟩ := both_some
            (z : both (fun a b => sum a (negate b))
              (expand r.known (.mul g.gate (.sub g.gate (.num 1)))) (expand r.known t) = some [])
          obtain ⟨_, _, hy, _, _⟩ := both_some
            (hx : both product (expand r.known g.gate)
              (expand r.known (.sub g.gate (.num 1))) = some _)
          exact (expand_value h.polys e' hy).trans (expand_value h.polys _ hy).symm
        · exact absurd h1 (by simp)
      · exact absurd h1 (by simp)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact bit
    · refine ih (fun t ht => ?_) h2 x hx
      rcases List.mem_append.mp ht with ht | ht
      · exact bits t ht
      · rw [List.mem_singleton.mp ht]; exact bit

/-! ### The facts of a lookup -/

theorem multiplicity_value (h : Values c r p m v s) (bits : ∀ g ∈ r.gates, Bit s g.gate)
    {x : Lookup} {t : Term} (ht : multiplicity r r.known x = some t) :
    (t.at s = 0 ∨ t.at s = 1) ∧ t.at s = x.mult.value p m v := by
  unfold multiplicity at ht
  split at ht
  · rename_i y hy
    split at ht
    · rename_i hb
      rw [← Option.some.inj ht]
      refine ⟨?_, affineTerm_value h hy⟩
      rcases Bool.or_eq_true_iff.mp hb with hb | hb
      · right
        rw [Term.at, equal_value h.polys _ hb, value_num, Nat.cast_one]
      · obtain ⟨g, hg, e⟩ := List.any_eq_true.mp hb
        rw [Term.at, equal_value h.polys _ e]
        exact (bits g hg).1
    · exact absurd ht (by simp)
  · exact absurd ht (by simp)

theorem byteTerms_value (row : Row T c p m v) (h : Values c r p m v s)
    (bits : ∀ g ∈ r.gates, Bit s g.gate) {l op : Nat} {g a k b e : Term}
    (ht : byteTerms c r r.known l op = some (g, a, k, b, e)) :
    g.at s = 0 ∨ g.at s = 1 ∧ T op (a.at s).val (k.at s).val (b.at s).val (e.at s).val := by
  unfold byteTerms at ht
  split at ht
  · rename_i x hx
    split at ht
    · rename_i o a' k' b' e' h1 h2 h3 hv
      split at ht
      · rename_i g' ta tk tb te ho hm ha hk hb he
        rw [Bool.and_eq_true] at h3
        have small : op < 11 := by simpa using h3.2
        obtain ⟨bit, eq⟩ := multiplicity_value h bits hm
        simp only [Option.some.injEq, Prod.mk.injEq] at ht
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ht
        rcases bit with bit | bit
        · exact Or.inl bit
        · refine Or.inr ⟨bit, ?_⟩
          have mem := row.byte x (List.mem_of_getElem? hx) h1 h2 (Nat.eq_of_beq_eq_true h3.1)
            (by rw [← eq, bit]; exact one_ne_zero)
          rw [hv] at mem
          have mem : T (o.value p m v).val (a'.value p m v).val (k'.value p m v).val
            (b'.value p m v).val (e'.value p m v).val := mem
          rw [← isForm_value h h.polys ho, ← affineTerm_value h ha, ← affineTerm_value h hk,
            ← affineTerm_value h hb, ← affineTerm_value h he, Term.at, value_num,
            ZMod.val_natCast_of_lt (Nat.lt_trans small (by decide))] at mem
          exact mem
      · exact absurd ht (by simp)
    · exact absurd ht (by simp)
  · exact absurd ht (by simp)

theorem busTerms_value (h : Values c r p m v s) (bits : ∀ g ∈ r.gates, Bit s g.gate)
    {l kind skip j : Nat} {direction : Bool → Bool} {g a : Term}
    (ht : busTerms c r r.known l kind skip j direction = some (g, a)) {n : Nat}
    (facts : ∀ x ∈ c.lookups, direction x.sent = true → x.shared = false → x.kind = kind →
      x.mult.value p m v ≠ 0 → ∀ a ∈ x.values.drop skip, (a.value p m v).val ≤ n) :
    g.at s = 0 ∨ g.at s = 1 ∧ (a.at s).val ≤ n := by
  unfold busTerms at ht
  split at ht
  · rename_i x hx
    split at ht
    · rename_i g' a' h1 h2 h3 hm ha
      obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.mp ht
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨bit, eq⟩ := multiplicity_value h bits hm
      rcases bit with bit | bit
      · exact Or.inl bit
      · refine Or.inr ⟨bit, ?_⟩
        rw [affineTerm_value h hy]
        exact facts x (List.mem_of_getElem? hx) h1 h2 (Nat.eq_of_beq_eq_true h3)
          (by rw [← eq, bit]; exact one_ne_zero) a' (List.mem_of_getElem? ha)
    · exact absurd ht (by simp)
  · exact absurd ht (by simp)

/-- A gated value is zero or the value. -/
theorem gated_le {g x : F} {n k : Nat} (h : g = 0 ∨ g = 1 ∧ x.val ≤ k) (hn : k ≤ n) :
    (x * g).val ≤ n := by
  rcases h with rfl | ⟨rfl, h⟩
  · rw [mul_zero, ZMod.val_zero]; exact Nat.zero_le _
  · rw [mul_one]; exact Nat.le_trans h hn

end
end Ziren.Agreement
