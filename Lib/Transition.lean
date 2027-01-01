/-! A finite table with structured state observations and action arguments.
A rejected attempt preserves its state, records its arguments and flips parity.
A temporal stutter preserves the entire previous frame. -/
namespace Lib.Transition

structure Payload where
  name : String
  fields : List (String × Nat)
  deriving DecidableEq, Repr

def Payload.label (x : Payload) : String :=
  x.fields.foldl (fun acc p => acc ++ "_" ++ p.1 ++ "_" ++ toString p.2) x.name

structure Row where
  src : Nat
  action : Nat
  ok : Bool
  dst : Nat
  deriving DecidableEq, Repr

structure Table where
  states : List Payload
  actions : List Payload
  initial : Nat
  rows : List Row

def index (width s a : Nat) := s * width + a

/-- Check the sorted, dense representation once, including the rollback law. -/
def Valid (t : Table) : Bool :=
  decide (t.initial < t.states.length) && !t.actions.isEmpty &&
    decide (t.rows.length = t.states.length * t.actions.length) &&
    t.rows.zipIdx.all fun (r, i) => decide (
      index t.actions.length r.src r.action = i ∧
      r.src < t.states.length ∧ r.action < t.actions.length ∧ r.dst < t.states.length ∧
      (r.ok = false → r.dst = r.src))

structure Frame where
  source : Nat
  action : Nat
  state : Nat
  ok : Bool
  tick : Bool
  arguments : Payload
  observation : Payload
  deriving DecidableEq, Repr

def initialFrame (t : Table) : Frame :=
  ⟨t.initial, t.actions.length, t.initial, true, false, ⟨"initial", []⟩,
    t.states.getD t.initial ⟨"", []⟩⟩

/-- Inputs distinguish a temporal stutter from every real attempt. -/
abbrev Input := Option Nat

def Table.write (t : Table) (pre : Frame) (r : Row) : Frame :=
  ⟨r.src, r.action, r.dst, r.ok, !pre.tick, t.actions.getD r.action ⟨"", []⟩,
    t.states.getD r.dst ⟨"", []⟩⟩

/-- Relational source semantics, independent of row order. -/
def Source (t : Table) (pre : Frame) (input : Input) (post : Frame) : Prop :=
  match input with
  | none => post = pre
  | some a => ∃ r ∈ t.rows, r.src = pre.state ∧ r.action = a ∧ post = t.write pre r

def Legal (t : Table) (pre : Frame) (input : Input) : Prop :=
  pre.state < t.states.length ∧ ∀ a, input = some a → a < t.actions.length

variable {t : Table} {r : Row} {pre post : Frame} {s a : Nat} {input : Input}

theorem index_lt {w h : Nat} (hs : s < h) (ha : a < w) : index w s a < h * w := by
  have bound := Nat.mul_le_mul_right w hs
  rw [Nat.succ_mul] at bound
  unfold index
  omega

theorem index_injective {w u b : Nat} (ha : a < w) (hb : b < w)
    (eq : index w s a = index w u b) : s = u ∧ a = b := by
  have same : s = u := by
    rcases Nat.lt_trichotomy s u with lt | eq | gt
    · have := index_lt lt ha
      unfold index at *
      omega
    · exact eq
    · have := index_lt gt hb
      unfold index at *
      omega
  subst u
  exact ⟨rfl, Nat.add_left_cancel eq⟩

theorem row_valid (v : Valid t = true) {i : Nat} (h : t.rows[i]? = some r) :
    index t.actions.length r.src r.action = i ∧
    r.src < t.states.length ∧ r.action < t.actions.length ∧ r.dst < t.states.length ∧
    (r.ok = false → r.dst = r.src) := by
  have all := (Bool.and_eq_true _ _).mp v |>.2
  exact of_decide_eq_true (List.all_eq_true.mp all (r, i) (List.mem_zipIdx_iff_getElem?.mpr h))

theorem indexed (v : Valid t = true) (mem : r ∈ t.rows) :
    t.rows[index t.actions.length r.src r.action]? = some r := by
  obtain ⟨i, h⟩ := List.mem_iff_getElem?.mp mem
  rw [(row_valid v h).1]
  exact h

theorem unique (v : Valid t = true) {q : Row} (hr : r ∈ t.rows) (hq : q ∈ t.rows)
    (src : r.src = q.src) (action : r.action = q.action) : r = q := by
  have h := indexed v hr
  rw [src, action, indexed v hq] at h
  exact (Option.some.inj h).symm

theorem total (v : Valid t = true) (hs : s < t.states.length) (ha : a < t.actions.length) :
    ∃ r ∈ t.rows, r.src = s ∧ r.action = a := by
  have len := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp v).1).2
  have bound : index t.actions.length s a < t.rows.length := len.symm ▸ index_lt hs ha
  have h := List.getElem?_eq_getElem bound
  obtain ⟨eq, _, inside, _⟩ := row_valid v h
  exact ⟨_, List.getElem_mem bound, index_injective inside ha eq⟩

theorem rollback (v : Valid t = true) (step : Source t pre (some a) post)
    (rejected : post.ok = false) :
    post.state = pre.state ∧ post.observation = t.states.getD pre.state ⟨"", []⟩ := by
  obtain ⟨r, mem, src, _, rfl⟩ := step
  have same := (row_valid v (indexed v mem)).2.2.2.2 rejected
  simp [Table.write, same, src]

theorem observations (step : Source t pre (some a) post) :
    post.source = pre.state ∧ post.action = a ∧ post.tick = !pre.tick ∧
    post.arguments = t.actions.getD a ⟨"", []⟩ ∧
    post.observation = t.states.getD post.state ⟨"", []⟩ := by
  obtain ⟨r, _, src, key, rfl⟩ := step
  simp [Table.write, src, key]

/-! Ordered constructor matches. The first matching arm returns the result. -/
abbrev Arm := (Nat × Nat) × (Bool × Nat)

def leanArms (t : Table) : List Arm :=
  t.rows.map fun r => ((r.src, r.action), (r.ok, r.dst))

def matchArms (arms : List Arm) (s a : Nat) : Option (Bool × Nat) :=
  (arms.find? (fun arm => decide (arm.1 = (s, a)))).map Prod.snd

theorem matched (v : Valid t = true) (h : r ∈ t.rows) :
    matchArms (leanArms t) r.src r.action = some (r.ok, r.dst) := by
  unfold matchArms leanArms
  rw [List.find?_map]
  generalize eq : List.find? _ _ = found
  cases found with
  | none =>
    have bad := List.find?_eq_none.mp eq r h
    exact False.elim (bad (by simp))
  | some q =>
    have key : (q.src, q.action) = (r.src, r.action) := by
      have hit := List.find?_some eq
      simpa using hit
    have same := unique v (List.mem_of_find?_eq_some eq) h
      (congrArg Prod.fst key) (congrArg Prod.snd key)
    subst q
    rfl

def tableMatch (t : Table) (pre : Frame) : Input → Option Frame
  | none => some pre
  | some a => (matchArms (leanArms t) pre.state a).map fun (ok, dst) =>
      ⟨pre.state, a, dst, ok, !pre.tick, t.actions.getD a ⟨"", []⟩,
        t.states.getD dst ⟨"", []⟩⟩

/-! TLA+ tuples are one-based. Guard and target are separate lookup tables. -/
structure Tuples where
  guards : List Bool
  targets : List Nat
  args : List Payload
  obs : List Payload

def tuples (t : Table) : Tuples := ⟨t.rows.map Row.ok, t.rows.map Row.dst, t.actions, t.states⟩

def atOne {α : Type} (xs : List α) (i : Nat) : Option α :=
  match i with
  | 0 => none
  | j + 1 => xs[j]?

def tlaStep (p : Tuples) (pre : Frame) : Input → Option Frame
  | none => some pre
  | some a => do
    let i := pre.state * p.args.length + a + 1
    let ok ← atOne p.guards i
    let target ← atOne p.targets i
    let dst := if ok then target else pre.state
    let args ← atOne p.args (a + 1)
    let obs ← atOne p.obs (dst + 1)
    return ⟨pre.state, a, dst, ok, !pre.tick, args, obs⟩

theorem tuple_hit (v : Valid t = true) (h : r ∈ t.rows) (before : Frame)
    (src : r.src = before.state) :
    tlaStep (tuples t) before (some r.action) = some (t.write before r) := by
  obtain ⟨_, _, ha, hd, rollback⟩ := row_valid v (indexed v h)
  have next : (if r.ok then r.dst else r.src) = r.dst := by
    cases ok : r.ok
    · exact (rollback ok).symm
    · rfl
  have position := indexed v h
  unfold index at position
  simp [tlaStep, tuples, atOne, ← src, List.getElem?_map, position, next,
    List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hd, Table.write, List.getD]

theorem match_hit (v : Valid t = true) (h : r ∈ t.rows) (before : Frame)
    (src : r.src = before.state) :
    tableMatch t before (some r.action) = some (t.write before r) := by
  simp [tableMatch, ← src, matched v h, Table.write]

/-- The two deterministic target machines implement precisely the source
relation on legal state and action indices. -/
theorem compiled (v : Valid t = true) (legal : Legal t pre input) (out : Frame) :
    (tableMatch t pre input = some out ↔ Source t pre input out) ∧
    (tlaStep (tuples t) pre input = some out ↔ Source t pre input out) := by
  cases input with
  | none => simp [Source, tableMatch, tlaStep, eq_comm]
  | some a =>
    obtain ⟨r, mem, src, rfl⟩ := total v legal.1 (legal.2 a rfl)
    rw [tuple_hit v mem pre src, match_hit v mem pre src]
    suffices some (t.write pre r) = some out ↔ Source t pre (some r.action) out from ⟨this, this⟩
    constructor
    · intro h
      exact ⟨r, mem, src, rfl, (Option.some.inj h).symm⟩
    · rintro ⟨q, hq, hsrc, ha, rfl⟩
      rw [unique v hq mem (hsrc.trans src.symm) ha]

/-! The restricted SMT relation is a disjunction of equality clauses.
The stutter branch copies all fields, including the last action and status. -/
structure Clause where
  source : Nat
  action : Nat
  accepted : Bool
  target : Nat
  arguments : Payload
  observation : Payload
  deriving DecidableEq, Repr

def clauses (t : Table) : List Clause :=
  t.rows.map fun r => ⟨r.src, r.action, r.ok, r.dst,
    t.actions.getD r.action ⟨"", []⟩, t.states.getD r.dst ⟨"", []⟩⟩

def Clause.holds (c : Clause) (before : Frame) (event : Input) (after : Frame) : Prop :=
  c.source = before.state ∧ event = some c.action ∧
  after.source = c.source ∧ after.action = c.action ∧ after.state = c.target ∧
  after.ok = c.accepted ∧ after.tick = !before.tick ∧ after.arguments = c.arguments ∧
  after.observation = c.observation

def relation (cs : List Clause) (before : Frame) (event : Input) (after : Frame) : Prop :=
  (event = none ∧ after = before) ∨ ∃ c ∈ cs, c.holds before event after

theorem smt_correct :
    relation (clauses t) pre input post ↔ Source t pre input post := by
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨c, hc, src, rfl, p1, p2, p3, p4, p5, p6, p7⟩)
    · rfl
    · obtain ⟨r, mem, rfl⟩ := List.mem_map.mp hc
      refine ⟨r, mem, src, rfl, ?_⟩
      cases post
      simp only [Table.write] at *
      congr
  · cases input with
    | none => exact fun same => .inl ⟨rfl, same⟩
    | some a =>
      rintro ⟨r, mem, src, rfl, rfl⟩
      exact .inr ⟨_, List.mem_map_of_mem mem, src, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A temporal stutter leaves every field untouched. -/
theorem stutter :
    Source t pre none post ↔ post = pre := Iff.rfl

theorem flip (step : Source t pre input post) :
    (post.tick != pre.tick) = input.isSome := by
  cases input with
  | none => simp [show post = pre from step]
  | some a => simp [(observations step).2.2.1]

/-- Read back the number of attempts from consecutive parity observations. -/
def changes (tick : Bool) : List Frame → Nat
  | [] => 0
  | x :: xs => (x.tick != tick).toNat + changes x.tick xs

def Trace (step : Frame → Input → Frame → Prop) (before : Frame) :
    List (Input × Frame) → Prop
  | [] => True
  | (evt, after) :: rest => step before evt after ∧ Trace step after rest

theorem attempts {xs : List (Input × Frame)} (h : Trace (Source t) pre xs) :
    changes pre.tick (xs.map Prod.snd) = xs.countP (fun p => p.1.isSome) := by
  induction xs generalizing pre with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨evt, after⟩ := p
    obtain ⟨head, tail⟩ := h
    simp [changes, flip head, ih tail, List.countP_cons]
    cases evt <;> simp [Nat.add_comm]

/-- The same finite executions, including all recorded observations, for
every legal sequence of attempted calls and temporal stutters. -/
theorem trace_correct (v : Valid t = true) {xs : List (Input × Frame)}
    (legal : Trace (fun s e _ => Legal t s e) pre xs) :
    (Trace (fun s e u => tableMatch t s e = some u) pre xs ↔ Trace (Source t) pre xs) ∧
    (Trace (fun s e u => tlaStep (tuples t) s e = some u) pre xs ↔ Trace (Source t) pre xs) ∧
    (Trace (relation (clauses t)) pre xs ↔ Trace (Source t) pre xs) := by
  induction xs generalizing pre with
  | nil => simp [Trace]
  | cons p rest ih =>
    obtain ⟨evt, after⟩ := p
    obtain ⟨head, tail⟩ := legal
    obtain ⟨leanEq, tlaEq⟩ := compiled v head after
    obtain ⟨li, ti, si⟩ := ih tail
    simp only [Trace, leanEq, tlaEq, smt_correct, li, ti, si, iff_self, and_self]

/-- Valid state indices propagate from the opening through arbitrary source
steps. Thus legal indices need no independent evidence at each prefix. -/
theorem source_bounds (v : Valid t = true) (before : pre.state < t.states.length)
    (step : Source t pre input post) :
    Legal t pre input ∧ post.state < t.states.length := by
  cases input with
  | none => exact ⟨⟨before, by simp⟩, (show post = pre from step).symm ▸ before⟩
  | some a =>
    obtain ⟨r, mem, _, rfl, rfl⟩ := step
    obtain ⟨_, _, ha, ht, _⟩ := row_valid v (indexed v mem)
    exact ⟨⟨before, by simpa using ha⟩, ht⟩

theorem legal_trace (v : Valid t = true) (before : pre.state < t.states.length)
    {xs : List (Input × Frame)} (run : Trace (Source t) pre xs) :
    Trace (fun s e _ => Legal t s e) pre xs := by
  induction xs generalizing pre with
  | nil => trivial
  | cons p xs ih =>
    obtain ⟨evt, after⟩ := p
    obtain ⟨head, tail⟩ := run
    obtain ⟨ok, bound⟩ := source_bounds v before head
    exact ⟨ok, ih bound tail⟩

theorem initial_valid (v : Valid t = true) : (initialFrame t).state < t.states.length :=
  of_decide_eq_true ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp v).1).1).1

end Lib.Transition
