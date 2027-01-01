import Composition.BitVM.Machine.Proofs

/-! Ordered guard outcomes for the projected Gateway programs. Every executed
operation consumes one row. A write has no tests. -/
namespace Composition.BitVM.Regions
open Machine

structure Region where
  trace : List (List Bool)
  committed : Bool
  deriving DecidableEq, Repr

def done : Region := ⟨[], true⟩
def stop (tests : List Bool) : Region := ⟨[tests], false⟩
def push (tests : List Bool) (r : Region) : Region := ⟨tests :: r.trace, r.committed⟩

/-- An ordered disjunction stops at the first matching status. -/
def statusTests (x : WithdrawStatus) : List WithdrawStatus → List Bool
  | [] => []
  | st :: rest => if x = st then [true] else false :: statusTests x rest

def statusChoices : List WithdrawStatus → List (List Bool × Bool)
  | [] => [([], false)]
  | _ :: rest => ([true], true) ::
      (statusChoices rest).map (fun p => (false :: p.1, p.2))

theorem status_member (x : WithdrawStatus) (xs : List WithdrawStatus) :
    (statusTests x xs, decide (x ∈ xs)) ∈ statusChoices xs := by
  induction xs with
  | nil => simp [statusTests, statusChoices]
  | cons st xs ih =>
    by_cases h : x = st
    · simp [h, statusTests, statusChoices]
    · simp [h, statusTests, statusChoices, ih]

def isWrite : Op → Bool
  | .peginIs .. | .withdrawIn .. | .instanceParsed | .graphUnposted
  | .graphOnPegin | .graphBound .. | .txidIs .. | .verified => false
  | .setPegin .. | .setWithdraw .. | .setPeginTxid | .setGraph | .setInstance
  | .setWithdrawTxid | .mint | .escrow | .refund | .burn => true

/-- Syntactic choices are independent of whether a pre-state is reachable. -/
def choices : Op → List (List Bool × Bool)
  | .withdrawIn xs => statusChoices xs
  | .graphBound _ => [([false], false), ([true, false], false), ([true, true], true)]
  | op => if isWrite op then [([], true)] else [([false], false), ([true], true)]

def regions : List Op → List Region
  | [] => [done]
  | op :: rest => (choices op).flatMap fun p =>
      if p.2 then (regions rest).map (push p.1) else [stop p.1]

theorem no_duplicates (e : Entry) : (regions (program e)).Nodup := by
  cases e <;> decide

variable {ι γ α : Type} [DecidableEq ι] [DecidableEq γ] [DecidableEq α]
variable (W : World ι α) [DecidablePred W.accepted] (a : Args ι γ α)

def tests (s : State ι γ α) (op : Op) : List Bool :=
  match op with
  | .withdrawIn xs => statusTests (s.withdraw a.graph).status xs
  | .graphBound own =>
    if (s.graph a.graph).field .peginTxid = W.zero then [false]
    else [true, decide ((Op.graphBound own).allow W a s)]
  | op => if isWrite op then [] else [decide (op.allow W a s)]

omit [DecidableEq γ] in
theorem tests_member (s : State ι γ α) (op : Op) :
    (tests W a s op, decide (op.allow W a s)) ∈ choices op := by
  cases op
  case withdrawIn xs => exact status_member _ _
  case graphBound own =>
    by_cases h : (s.graph a.graph).field .peginTxid = W.zero
    · simp [tests, h, choices, Op.allow]
    · simp [tests, h, choices] <;> grind
  all_goals simp [tests, choices, isWrite, Op.allow] <;> first | rfl | grind

def classify : List Op → State ι γ α → Region
  | [], _ => done
  | op :: ops, s =>
    if op.allow W a s then push (tests W a s op) (classify ops (op.apply W a s))
    else stop (tests W a s op)

/-- An operation is tested against the state produced by its successful prefix.
A failed guard has no suffix, including any writes after that guard. -/
def Follows : List Op → State ι γ α → Region → Prop
  | [], _, r => r = done
  | op :: ops, s, r =>
    (¬ op.allow W a s ∧ r = stop (tests W a s op)) ∨
    (op.allow W a s ∧ ∃ t, Follows ops (op.apply W a s) t ∧ r = push (tests W a s op) t)

theorem follows_iff (ops : List Op) (s : State ι γ α) (r : Region) :
    Follows W a ops s r ↔ r = classify W a ops s := by
  induction ops generalizing s r with
  | nil => simp [Follows, classify]
  | cons op ops ih =>
    by_cases h : op.allow W a s <;> simp [Follows, classify, ih, h]

theorem coverage (ops : List Op) (s : State ι γ α) :
    classify W a ops s ∈ regions ops := by
  induction ops generalizing s with
  | nil => simp [classify, regions]
  | cons op ops ih =>
    rw [regions, List.mem_flatMap]
    refine ⟨_, tests_member W a s op, ?_⟩
    by_cases h : op.allow W a s
    · simp only [ite_true, classify, h]
      exact List.mem_map_of_mem (ih _)
    · simp [h, classify]

theorem exclusive {ops : List Op} {s : State ι γ α} {r t : Region}
    (hr : Follows W a ops s r) (ht : Follows W a ops s t) : r = t :=
  ((follows_iff W a _ _ _).mp hr).trans ((follows_iff W a _ _ _).mp ht).symm

/-- Exactly one catalogued region contains each input. -/
theorem partition (ops : List Op) (s : State ι γ α) :
    ∃ r, r ∈ regions ops ∧ Follows W a ops s r ∧
      ∀ t, Follows W a ops s t → t = r :=
  ⟨_, coverage W a ops s, (follows_iff W a _ _ _).mpr rfl,
    fun _ => (follows_iff W a _ _ _).mp⟩

theorem commits (ops : List Op) (s : State ι γ α) :
    (classify W a ops s).committed = true ↔ allowed W a ops s := by
  induction ops generalizing s with
  | nil => simp [allowed, classify, done]
  | cons op ops ih =>
    by_cases h : op.allow W a s <;> simp [classify, h, allowed, ih, push, stop]

def effects (ops : List Op) (r : Region) : List Op :=
  if r.committed then ops.filter isWrite else []

omit [DecidableEq α] [DecidablePred W.accepted] in
theorem filtered (ops : List Op) (s : State ι γ α) :
    after W a (ops.filter isWrite) s = after W a ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    simp only [after] at *
    cases op <;> simp only [List.filter_cons, isWrite, ite_true, Bool.false_eq_true, ite_false,
      List.foldl_cons, ih] <;> rfl

theorem outcome (ops : List Op) (s : State ι γ α) (r : Region)
    (h : Follows W a ops s r) :
    (∀ out, Machine.exec W a out ops s ↔
      r.committed = true ∧ out = after W a (effects ops r) s) ∧
    (r.committed = false → after W a (effects ops r) s = s) := by
  rw [(follows_iff W a _ _ _).mp h]
  constructor
  · intro out
    rw [exec_iff, ← commits]
    cases flag : (classify W a ops s).committed <;> simp [effects, flag, filtered]
  · intro flag
    simp [effects, flag, after]

/-- A cancellation preserves the nonzero peg-in identifier written during
initialization. Neither action can be followed by overwriting that graph. -/
def Bound (s : State ι γ α) : Prop :=
  ∀ g, ((s.withdraw g).status = .initialized ∨ (s.withdraw g).status = .canceled) →
    Published W s g ∧ (s.graph g).field .peginTxid = (s.withdraw g).txid

omit [DecidableEq α] [DecidablePred W.accepted] in
theorem reachable_bound (s : State ι γ α) (h : Reachable W s) : Bound W s := by
  induction h with
  | start => simp [Bound, initial]
  | step prev step ih =>
    unfold Bound Published at *
    cases step with
    | entry e args ok =>
      cases e <;> simp only [Machine.exec, program, Op.allow, Op.apply, State.site, State.setPegin,
        State.setWithdraw, State.emit, put_same, put_put, true_and] at ok
      all_goals
        first
        | obtain rfl := ok
        | obtain ⟨_, rfl⟩ := ok
        | obtain ⟨_, _, rfl⟩ := ok
        | obtain ⟨_, _, _, rfl⟩ := ok
        | obtain ⟨_, _, _, _, rfl⟩ := ok
        try simp only [put_apply]
        grind
    | happy _ _ _ _ _ ok =>
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := (Happy.success_iff _ _ _).mp ok
      simp only [State.settle, State.setWithdraw, State.setPegin, State.emit, put_apply, ite_true]
      grind
    | unhappy _ _ _ _ _ ok =>
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := (success_iff _ _ _).mp ok
      simp only [State.settle, State.setWithdraw, State.setPegin, State.emit, put_apply, ite_true]
      grind
    | disproved _ _ _ ok =>
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := Disprove.success_iff.mp ok
      simp only [State.disprove, State.setWithdraw, State.emit, put_apply, ite_true]
      grind

/-- Candidate exclusions. The theorem below must establish each one for all
reachable states. No bounded search result enters this predicate. -/
def excluded : Entry → Region → Bool
  | .initWithdraw, r => decide (r = ⟨[[false, true], [true], [false]], false⟩)
  | .proceedWithdraw, r =>
      decide (r = ⟨[[true], [false]], false⟩ ∨ r = ⟨[[true], [true, false]], false⟩)
  | _, _ => false

theorem reachable_region (e : Entry) (s : State ι γ α) (h : Reachable W s) :
    excluded e (classify W a (program e) s) = false := by
  have hb := reachable_bound W s h a.graph
  unfold Published at hb
  cases e <;> try rfl
  all_goals
    simp only [excluded, program, classify, tests, statusTests, Op.apply, isWrite,
      Op.allow, List.mem_cons, List.not_mem_nil, or_false, push, done, stop]
    grind

end Composition.BitVM.Regions
