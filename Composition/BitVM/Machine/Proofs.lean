import Composition.BitVM.Disprove.Proofs
import Composition.BitVM.Machine.Extraction

/-! Reachable Gateway states. The three settling entries reuse the extracted
routes of their own claims. The other entries run the extracted programs. -/
open BitVM.Graph

namespace Composition.BitVM.Machine

variable {ι γ α : Type} [DecidableEq ι] [DecidableEq γ]

/-- The Take call that the Gateway builds from storage for graph `g`. -/
def State.take (W : World ι α) (s : State ι γ α) (g : γ) (raw : Body) (auth paid : Prop) :
    Invocation α where
  posted := (s.graph g).field
  withdrawPeg := (s.withdraw g).txid
  zero := W.zero
  raw := raw
  authorized := auth
  processing := (s.withdraw g).status = .processing
  verified := W.accepted
  rewardPaid := paid

/-- Arguments and external results of one `finishWithdrawDisproved` call. -/
structure Dispute where
  kind : Disprove.Kind
  index : Nat
  start : Raw
  finish : Raw
  authorized : Prop
  slashed : Prop
  challengerPaid : Prop
  disproverPaid : Prop

def State.dispute (W : World ι α) (s : State ι γ α) (g : γ) (d : Dispute) : Disprove.Call α where
  posted := s.graph g
  kind := d.kind
  index := d.index
  start := d.start
  finish := d.finish
  authorized := d.authorized
  closed := (s.withdraw g).status = .disproved
  verified := W.accepted
  slashed := d.slashed
  challengerPaid := d.challengerPaid
  disproverPaid := d.disproverPaid

/-- Status writes of `_finalizeWithdraw`, whose peg-in is that of the withdrawal. -/
def State.settle (s : State ι γ α) (g : γ) (path : Field) (out : Writes) : State ι γ α :=
  let w := s.withdraw g
  ((s.setPegin w.inst ⟨if out.claimed then .claimed else (s.pegin w.inst).status,
      (s.pegin w.inst).txid⟩).setWithdraw g
    ⟨if out.completed then .complete else w.status, w.txid, w.inst⟩).emit (.settled w.inst g path)

def State.disprove (s : State ι γ α) (g : γ) (kind : Disprove.Kind) (out : Bool) : State ι γ α :=
  let w := s.withdraw g
  (s.setWithdraw g ⟨if out then .disproved else w.status, w.txid, w.inst⟩).emit (.disproved g kind)

def initial (W : World ι α) : State ι γ α where
  pegin _ := ⟨.none, W.zero⟩
  graph _ := ⟨fun _ => W.zero, fun _ => []⟩
  withdraw _ := ⟨.none, W.zero, W.unused⟩
  log := []

/-- One successful call of any state-changing entry with arbitrary arguments. -/
inductive Step (W : World ι α) (s : State ι γ α) : State ι γ α → Prop where
  | entry (e : Entry) (a : Args ι γ α) {s' : State ι γ α} (ok : exec W a s' (program e) s) : Step W s s'
  | happy (g : γ) (raw : Body) (auth paid : Prop) (out : Writes)
      (ok : Happy.Success W.digest (s.take W g raw auth paid) out) :
      Step W s (s.settle g Happy.expected out)
  | unhappy (g : γ) (raw : Body) (auth paid : Prop) (out : Writes)
      (ok : Success W.digest (s.take W g raw auth paid) out) : Step W s (s.settle g expected out)
  | disproved (g : γ) (d : Dispute) (out : Bool)
      (ok : Disprove.Success W.digest W.parse (s.dispute W g d) out) :
      Step W s (s.disprove g d.kind out)

/-- States after an arbitrary sequence of calls. Reverted calls change nothing. -/
inductive Reachable (W : World ι α) : State ι γ α → Prop where
  | start : Reachable W (initial W)
  | step {s s' : State ι γ α} (prev : Reachable W s) (next : Step W s s') : Reachable W s'

def Event.settles (i : ι) : Event ι γ → Bool
  | .settled j _ _ => j = i
  | _ => false

def Event.burns (i : ι) : Event ι γ → Bool
  | .burned j _ => j = i
  | _ => false

/-- A final outcome of the withdrawal of graph `g`. -/
def Event.closes (g : γ) : Event ι γ → Bool
  | .settled _ h _ | .disproved h _ => h = g
  | _ => false

def Withdrawal.active (w : Withdrawal ι α) : Prop :=
  w.status = .initialized ∨ w.status = .processing

/-- Storage facts that hold without any assumption on Bitcoin. -/
structure Inv (W : World ι α) (s : State ι γ α) : Prop where
  locked : ∀ g, (s.withdraw g).active → (s.pegin (s.withdraw g).inst).status = .locked
  sole : ∀ g h, (s.withdraw g).active → (s.withdraw h).active →
    (s.withdraw g).inst = (s.withdraw h).inst → g = h
  posted : ∀ g, (s.withdraw g).active → (s.graph g).field .peginTxid ≠ W.zero ∧
    (s.graph g).field .peginTxid = (s.pegin (s.withdraw g).inst).txid
  burnt : ∀ i, s.log.countP (Event.burns i) ≤ 1 ∧
    (0 < s.log.countP (Event.burns i) →
      ((s.pegin i).status = .locked ∨ (s.pegin i).status = .claimed) ∧
      ∀ g, (s.withdraw g).inst = i → (s.withdraw g).status ≠ .initialized)
  paid : ∀ i, s.log.countP (Event.settles i) ≤ s.log.countP (Event.burns i) ∧
    (0 < s.log.countP (Event.settles i) → (s.pegin i).status = .claimed)
  proceeding : ∀ g, (s.withdraw g).status = .processing →
    0 < s.log.countP (Event.burns (s.withdraw g).inst)

variable {W : World ι α} {s s' : State ι γ α} {ledger : List (Spend α)}

omit [DecidableEq γ] in
theorem initial_inv : Inv W (initial W : State ι γ α) := by
  constructor <;> simp [initial, Withdrawal.active]

section
omit [DecidableEq ι] [DecidableEq γ]
variable {κ β : Type} [DecidableEq κ]

@[simp] theorem put_same (f : κ → β) (k : κ) (b : β) : put f k b k = b := by simp [put]

@[simp] theorem put_put (f : κ → β) (k : κ) (b c : β) : put (put f k b) k c = put f k c := by
  funext x; simp only [put]; split <;> rfl

theorem put_apply (f : κ → β) (k : κ) (b : β) (x : κ) :
    put f k b x = if x = k then b else f x := rfl

end

/-- Every successful run of a program preserves the invariant. -/
theorem entry_inv (inv : Inv W s) (e : Entry) (a : Args ι γ α)
    (ok : exec W a s' (program e) s) : Inv W s' := by
  cases e <;>
    simp only [exec, program, Op.allow, Op.apply, State.site, State.setPegin, State.setWithdraw,
      State.emit, put_same, put_put, List.mem_cons, List.not_mem_nil, or_false, true_and,
      ne_eq] at ok
  case unlockOperatorStake => exact ok ▸ inv
  case answerPeginRequest => exact ok.2 ▸ inv
  all_goals
    obtain ⟨locked, sole, posted, burnt, paid, proceeding⟩ := inv
    simp only [Withdrawal.active] at locked sole posted
  case postPeginRequest =>
    obtain ⟨h1, rfl⟩ := ok
    constructor <;> simp only [Withdrawal.active, put_apply] <;> grind
  case postPeginData =>
    obtain ⟨h1, _, _, rfl⟩ := ok
    constructor <;> simp only [Withdrawal.active, put_apply, List.countP_cons, Event.burns,
      Event.settles] <;> grind
  case postGraphData =>
    obtain ⟨h1, _, rfl⟩ := ok
    constructor <;> simp only [Withdrawal.active, put_apply] <;> grind
  case initWithdraw =>
    obtain ⟨h1, h2, h3, rfl⟩ := ok
    constructor <;> simp only [Withdrawal.active, put_apply, List.countP_cons, Event.burns,
      Event.settles] <;> grind
  case committeeCancelWithdraw =>
    obtain ⟨h1, rfl⟩ := ok
    constructor <;> simp only [Withdrawal.active, put_apply, List.countP_cons, Event.burns,
      Event.settles] <;> grind
  case proceedWithdraw =>
    obtain ⟨h1, h2, _, _, rfl⟩ := ok
    constructor <;> simp only [Withdrawal.active, put_apply, List.countP_cons, Event.burns,
      Event.settles] <;> grind

theorem settle_inv (inv : Inv W s) (g : γ) (path : Field)
    (now : (s.withdraw g).status = .processing) : Inv W (s.settle g path ⟨true, true⟩) := by
  obtain ⟨locked, sole, posted, burnt, paid, proceeding⟩ := inv
  simp only [Withdrawal.active] at locked sole posted
  constructor <;> simp only [State.settle, State.setPegin, State.setWithdraw, State.emit,
    Withdrawal.active, put_apply, List.countP_cons, Event.burns, Event.settles, ite_true] <;> grind

theorem disprove_inv (inv : Inv W s) (g : γ) (kind : Disprove.Kind) :
    Inv W (s.disprove g kind true) := by
  obtain ⟨locked, sole, posted, burnt, paid, proceeding⟩ := inv
  simp only [Withdrawal.active] at locked sole posted
  constructor <;> simp only [State.disprove, State.setWithdraw, State.emit,
    Withdrawal.active, put_apply, List.countP_cons, Event.burns, Event.settles, ite_true] <;> grind


theorem reachable_inv (h : Reachable W s) : Inv W s := by
  induction h with
  | start => exact initial_inv
  | step _ next ih =>
    cases next with
    | entry e a ok => exact entry_inv ih e a ok
    | happy g raw auth paid out ok =>
      obtain ⟨_, now, _, _, _, _, _, rfl⟩ := (Happy.success_iff _ _ _).mp ok
      exact settle_inv ih g _ now
    | unhappy g raw auth paid out ok =>
      obtain ⟨_, now, _, _, _, _, _, rfl⟩ := (success_iff _ _ _).mp ok
      exact settle_inv ih g _ now
    | disproved g d out ok =>
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := Disprove.success_iff.mp ok
      exact disprove_inv ih g d.kind

def Published (W : World ι α) (s : State ι γ α) (g : γ) : Prop :=
  (s.graph g).field .peginTxid ≠ W.zero

/-- Facts recorded by the log. A `settled` event keeps the evidence of its call,
since posted data and peg-in identifiers do not change afterwards. -/
structure Trail (W : World ι α) (s : State ι γ α) : Prop where
  taken : ∀ i g path, .settled i g path ∈ s.log →
    ((s.withdraw g).status = .complete ∨ (s.withdraw g).status = .disproved) ∧
    (s.withdraw g).inst = i ∧ Published W s g ∧
    (s.graph g).field .peginTxid = (s.pegin i).txid ∧ (s.pegin i).status = .claimed ∧
    (path = .take1Txid ∨ path = .take2Txid) ∧ W.accepted ((s.graph g).field path)
  open_ : ∀ g, (s.withdraw g).status ≠ .complete → (s.withdraw g).status ≠ .disproved →
    s.log.countP (Event.closes g) = 0
  complete : ∀ g, (s.withdraw g).status = .complete →
    s.log.countP (Event.closes g) = 1 ∧ ∃ i path, .settled i g path ∈ s.log
  parsed : ∀ i, (s.pegin i).txid ≠ W.zero →
    ∃ r : Raw, W.digest r.consensus = (s.pegin i).txid ∧ W.owner r = some i

omit [DecidableEq ι] in
theorem initial_trail : Trail W (initial W : State ι γ α) := by
  constructor <;> simp [initial]

theorem entry_trail (inv : Inv W s) (trail : Trail W s) (e : Entry) (a : Args ι γ α)
    (ok : exec W a s' (program e) s) : Trail W s' := by
  cases e <;>
    simp only [exec, program, Op.allow, Op.apply, State.site, State.setPegin, State.setWithdraw,
      State.emit, put_same, put_put, List.mem_cons, List.not_mem_nil, or_false, true_and,
      ne_eq] at ok
  case unlockOperatorStake => exact ok ▸ trail
  case answerPeginRequest => exact ok.2 ▸ trail
  all_goals
    obtain ⟨locked, sole, posted, burnt, paid, proceeding⟩ := inv
    obtain ⟨taken, unfinished, complete, parsed⟩ := trail
    simp only [Withdrawal.active, Published] at locked sole posted taken
  case postPeginRequest =>
    obtain ⟨h1, rfl⟩ := ok
    constructor <;> simp only [Published, put_apply] <;> grind
  case postPeginData =>
    obtain ⟨h1, h2, _, rfl⟩ := ok
    simp only [World.txid, raw_packed]
    constructor <;> simp only [Published, put_apply, List.countP_cons, Event.closes,
      List.mem_cons, reduceCtorEq, false_or] <;> grind
  case postGraphData =>
    obtain ⟨h1, _, rfl⟩ := ok
    constructor <;> simp only [Published, put_apply] <;> grind
  case initWithdraw =>
    obtain ⟨h1, h2, h3, rfl⟩ := ok
    constructor <;> simp only [Published, put_apply, List.countP_cons, Event.closes,
      List.mem_cons, reduceCtorEq, false_or] <;> grind
  case committeeCancelWithdraw =>
    obtain ⟨h1, rfl⟩ := ok
    constructor <;> simp only [Published, put_apply, List.countP_cons, Event.closes,
      List.mem_cons, reduceCtorEq, false_or] <;> grind
  case proceedWithdraw =>
    obtain ⟨h1, h2, _, _, rfl⟩ := ok
    constructor <;> simp only [Published, put_apply, List.countP_cons, Event.closes,
      List.mem_cons, reduceCtorEq, false_or] <;> grind

theorem settle_trail (inv : Inv W s) (trail : Trail W s) (g : γ) (path : Field)
    (known : path = .take1Txid ∨ path = .take2Txid)
    (now : (s.withdraw g).status = .processing)
    (checked : W.accepted ((s.graph g).field path)) : Trail W (s.settle g path ⟨true, true⟩) := by
  obtain ⟨locked, sole, posted, burnt, paid, proceeding⟩ := inv
  obtain ⟨taken, unfinished, complete, parsed⟩ := trail
  simp only [Withdrawal.active, Published] at locked sole posted taken
  constructor <;> simp only [State.settle, State.setPegin, State.setWithdraw, State.emit,
    Published, put_apply, List.countP_cons, Event.closes, ite_true, List.mem_cons,
    Event.settled.injEq] <;> grind

omit [DecidableEq ι] in
theorem disprove_trail (trail : Trail W s) (g : γ) (kind : Disprove.Kind) :
    Trail W (s.disprove g kind true) := by
  obtain ⟨taken, unfinished, complete, parsed⟩ := trail
  simp only [Published] at taken
  constructor <;> simp only [State.disprove, State.setWithdraw, State.emit, Published, put_apply,
    List.countP_cons, Event.closes, ite_true, List.mem_cons, reduceCtorEq, false_or] <;> grind

theorem reachable_trail (h : Reachable W s) : Trail W s := by
  induction h with
  | start => exact initial_trail
  | step prev next ih =>
    have inv := reachable_inv prev
    cases next with
    | entry e a ok => exact entry_trail inv ih e a ok
    | happy g raw auth paid out ok =>
      obtain ⟨_, now, _, _, same, checked, _, rfl⟩ := (Happy.success_iff _ _ _).mp ok
      exact settle_trail inv ih g _ (.inl rfl) now (by rw [same] at checked; exact checked)
    | unhappy g raw auth paid out ok =>
      obtain ⟨_, now, _, _, same, checked, _, rfl⟩ := (success_iff _ _ _).mp ok
      exact settle_trail inv ih g _ (.inr rfl) now (by rw [same] at checked; exact checked)
    | disproved g d out ok =>
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := Disprove.success_iff.mp ok
      exact disprove_trail ih g d.kind

/-- Posted graph data never change and Disproved is absorbing. -/
theorem step_stable (next : Step W s s') (g : γ) :
    (Published W s g → s'.graph g = s.graph g) ∧
    ((s.withdraw g).status = .disproved → (s'.withdraw g).status = .disproved) := by
  cases next with
  | entry e a ok =>
    cases e <;>
      simp only [exec, program, Op.allow, Op.apply, State.site, State.setPegin,
        State.setWithdraw, State.emit, put_same, put_put, List.mem_cons, List.not_mem_nil,
        or_false, true_and, ne_eq] at ok
    case unlockOperatorStake => exact ok ▸ ⟨fun _ => rfl, id⟩
    case answerPeginRequest => exact ok.2 ▸ ⟨fun _ => rfl, id⟩
    case postPeginRequest => obtain ⟨_, rfl⟩ := ok; exact ⟨fun _ => rfl, id⟩
    case postPeginData => obtain ⟨_, _, _, rfl⟩ := ok; exact ⟨fun _ => rfl, id⟩
    case postGraphData =>
      obtain ⟨_, _, rfl⟩ := ok
      simp only [Published, put_apply]; grind
    case initWithdraw =>
      obtain ⟨_, _, _, rfl⟩ := ok
      simp only [put_apply]; grind
    case committeeCancelWithdraw =>
      obtain ⟨_, rfl⟩ := ok
      simp only [put_apply]; grind
    case proceedWithdraw =>
      obtain ⟨_, _, _, _, rfl⟩ := ok
      simp only [put_apply]; grind
  | happy h raw auth paid out ok =>
    obtain ⟨_, now, _⟩ := (Happy.success_iff _ _ _).mp ok
    simp only [State.take] at now
    simp only [State.settle, State.setPegin, State.setWithdraw, State.emit, put_apply]; grind
  | unhappy h raw auth paid out ok =>
    obtain ⟨_, now, _⟩ := (success_iff _ _ _).mp ok
    simp only [State.take] at now
    simp only [State.settle, State.setPegin, State.setWithdraw, State.emit, put_apply]; grind
  | disproved h d out ok =>
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := Disprove.success_iff.mp ok
    simp only [State.disprove, State.setWithdraw, State.emit, put_apply]; grind

/-- Every posted graph of the state has a projection on the confirmed ledger. -/
def Graphs (W : World ι α) (s : State ι γ α) (ledger : List (Spend α)) : Prop :=
  ∀ g, Published W s g → ∃ (w v : Nat) (id : Tx w v → α),
    Disprove.OnGraph id (s.graph g) ∧ Covers id ledger

omit [DecidableEq ι] in
/-- A confirmed Take rules out a successful dispute of the same graph. -/
theorem disputed (view : View W.digest W.parse W.accepted ledger)
    {w v : Nat} {id : Tx w v → α} {c : Disprove.Call α} {out : Bool}
    (graph : Disprove.OnGraph id c.posted) (covers : Covers id ledger)
    (same : c.verified = W.accepted) {path : Field} (known : path = .take1Txid ∨ path = .take2Txid)
    (taken : W.accepted (c.posted.field path)) : ¬ Disprove.Success W.digest W.parse c out := by
  intro ok
  obtain ⟨_, _, _, finish, checked, _⟩ := Disprove.success_iff.mp ok
  rw [same] at checked
  have refers := Disprove.finish_refers graph finish
  obtain ⟨s, hs, name⟩ := view.named _ (view.final taken)
  rcases known with rfl | rfl
  · exact Disprove.no_take1 view covers checked refers s hs (name.trans (graph.field _))
  · exact Disprove.no_take2 view covers graph checked refers s hs (name.trans (graph.field _))

theorem entry_closes (e : Entry) (a : Args ι γ α) (ok : exec W a s' (program e) s) (g : γ) :
    s'.log.countP (Event.closes g) = s.log.countP (Event.closes g) := by
  cases e <;>
    simp only [exec, program, Op.allow, Op.apply, State.site, State.setPegin, State.setWithdraw,
      State.emit, put_same, put_put, true_and] at ok <;>
    first
    | (obtain rfl := ok; rfl)
    | (obtain ⟨_, rfl⟩ := ok; rfl)
    | (obtain ⟨_, _, rfl⟩ := ok; rfl)
    | (obtain ⟨_, rfl⟩ := ok; simp [Event.closes])
    | (obtain ⟨_, _, _, rfl⟩ := ok; simp [Event.closes])
    | (obtain ⟨_, _, _, _, rfl⟩ := ok; simp [Event.closes])

/-- The premises of the outcome bound are used only when a dispute follows a
settlement of the same graph. -/
theorem reachable_closes (h : Reachable W s) (view : View W.digest W.parse W.accepted ledger)
    (graphs : Graphs W s ledger) (g : γ) : s.log.countP (Event.closes g) ≤ 1 := by
  induction h with
  | start => simp [initial]
  | @step s s' prev next ih =>
    have before : Graphs W s ledger := fun g pub => by
      have same := (step_stable next g).1 pub
      have := graphs g (by simpa only [Published, same] using pub)
      rwa [same] at this
    have ih := ih before
    have after := reachable_trail (prev.step next)
    have trail := reachable_trail prev
    by_cases c : (s'.withdraw g).status = .complete
    · exact Nat.le_of_eq (after.complete g c).1
    by_cases d : (s'.withdraw g).status = .disproved
    · cases next with
      | entry e a ok => exact entry_closes e a ok g ▸ ih
      | happy h =>
        have ne : h ≠ g := by
          rintro rfl
          obtain ⟨_, _, _, _, _, _, _, rfl⟩ := (Happy.success_iff _ _ _).mp ‹_›
          exact c (by simp [State.settle, State.setPegin, State.setWithdraw, State.emit])
        simpa [State.settle, State.setPegin, State.setWithdraw, State.emit, Event.closes, ne] using ih
      | unhappy h =>
        have ne : h ≠ g := by
          rintro rfl
          obtain ⟨_, _, _, _, _, _, _, rfl⟩ := (success_iff _ _ _).mp ‹_›
          exact c (by simp [State.settle, State.setPegin, State.setWithdraw, State.emit])
        simpa [State.settle, State.setPegin, State.setWithdraw, State.emit, Event.closes, ne] using ih
      | disproved h q out ok =>
        by_cases same : h = g
        · subst same
          have fresh : (s.withdraw h).status ≠ .disproved := (Disprove.success_iff.mp ok).2.1
          have still : (s.withdraw h).status ≠ .complete := by
            intro done
            obtain ⟨_, i, path, mem⟩ := trail.complete h done
            obtain ⟨_, _, pub, _, _, known, taken⟩ := trail.taken i h path mem
            obtain ⟨_, _, id, graph, covers⟩ := before h pub
            exact disputed view (c := s.dispute W h q) graph covers rfl known taken ok
          have none := trail.open_ h still fresh
          simp [State.disprove, State.setWithdraw, State.emit, none, Event.closes]
        · simpa [State.disprove, State.setWithdraw, State.emit, Event.closes, same] using ih
    · exact Nat.le_trans (Nat.le_of_eq (after.open_ g c d)) (Nat.zero_le _)

section Unique
omit [DecidableEq ι] [DecidableEq γ]

theorem two_members {β : Type} {l : List β} {f : β → Bool} {x y : β} (hx : x ∈ l) (hy : y ∈ l)
    (ne : x ≠ y) (fx : f x = true) (fy : f y = true) : 2 ≤ l.countP f := by
  induction l with
  | nil => simp at hx
  | cons z l ih =>
    rw [List.countP_cons]
    rcases List.mem_cons.mp hx with rfl | tx <;> rcases List.mem_cons.mp hy with rfl | ty
    · exact (ne rfl).elim
    · have := List.countP_pos_iff.mpr ⟨y, ty, fy⟩
      simp only [fx, ite_true]; omega
    · have := List.countP_pos_iff.mpr ⟨x, tx, fx⟩
      simp only [fy, ite_true]; omega
    · have := ih tx ty; omega

end Unique

/-! A deterministic evaluator for concrete calls. -/

def allowed (W : World ι α) (a : Args ι γ α) : List Op → State ι γ α → Prop
  | [], _ => True
  | op :: ops, s => op.allow W a s ∧ allowed W a ops (op.apply W a s)

def after (W : World ι α) (a : Args ι γ α) (ops : List Op) (s : State ι γ α) : State ι γ α :=
  ops.foldl (fun s op => op.apply W a s) s

theorem exec_iff (a : Args ι γ α) (ops : List Op) (s : State ι γ α) :
    exec W a s' ops s ↔ allowed W a ops s ∧ s' = after W a ops s := by
  induction ops generalizing s with
  | nil => simp [exec, allowed, after]
  | cons op ops ih => simp [exec, allowed, after, ih, and_assoc]

variable [DecidableEq α] [DecidablePred W.accepted]

instance (a : Args ι γ α) (s : State ι γ α) (op : Op) : Decidable (op.allow W a s) :=
  match op with
  | .peginIs _ _ | .withdrawIn _ | .instanceParsed | .graphUnposted | .graphOnPegin
  | .txidIs _ => by unfold Op.allow; infer_instance
  | .verified => inferInstanceAs (Decidable (W.accepted _))
  | .graphBound .pegin | .graphBound .withdrawal => by unfold Op.allow; infer_instance
  | .setPegin _ _ | .setWithdraw _ | .setPeginTxid | .setGraph | .setInstance
  | .setWithdrawTxid | .mint | .escrow | .refund | .burn => .isTrue trivial

instance decideAllowed (a : Args ι γ α) : (ops : List Op) → (s : State ι γ α) →
    Decidable (allowed W a ops s)
  | [], _ => .isTrue trivial
  | op :: ops, s =>
    have := decideAllowed a ops (op.apply W a s)
    inferInstanceAs (Decidable (_ ∧ _))

end Composition.BitVM.Machine
