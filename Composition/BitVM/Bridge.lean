import Lib.Bridge
import Composition.BitVM.Execution.Proofs
import Projects.BitVMNode.BitvmGc.Timelocks.Maturity

/-! The Gateway log records a burn of pegBTC and a reward to the operator.
Their counts carry no amount information. Final outcomes use a different
key, the withdrawal graph, and require a consistent Bitcoin ledger. -/
open BitVM.Graph BitVM.Timelocks
open Lib.Bridge (Once Backed once_of_backed)

namespace Composition.BitVM.Bridge
open Machine

variable {ι γ α : Type} [DecidableEq ι]
variable {W : World ι α} {s : State ι γ α}

/-- Per peg-in instance, the number of rewards is bounded by the number of burns. -/
structure Rewards (log : List (Event ι γ)) : Prop where
  backed : Backed Event.burns Event.settles log
  burns : Once Event.burns log
  rewards : Once Event.settles log

theorem rewards (inv : Inv W s) : Rewards s.log := by
  have backed : Backed Event.burns Event.settles s.log := fun i => (inv.paid i).1
  have burns : Once Event.burns s.log := fun i => (inv.burnt i).1
  exact ⟨backed, burns, once_of_backed backed burns⟩

/-- Take1 and Take2 cannot both pay for one instance, even on different graphs. -/
theorem same_reward {log : List (Event ι γ)} (bounds : Rewards log)
    {i : ι} {g h : γ} {p q : Field}
    (left : .settled i g p ∈ log) (right : .settled i h q ∈ log) : g = h ∧ p = q := by
  have eq := Lib.Bridge.exclusive bounds.rewards (k := i) left right
    (by simp [Event.settles]) (by simp [Event.settles])
  simpa using eq

/-- For a newest-first log ending in a reward, some strictly earlier event
burned pegBTC for this instance. The earlier graph is left existential. -/
theorem prior_burn {log : List (Event ι γ)} {i : ι} {g : γ} {path : Field}
    (bounds : Rewards (.settled i g path :: log)) : ∃ h, .burned i h ∈ log := by
  obtain ⟨e, member, matching⟩ := Lib.Bridge.prior_authorization (k := i) bounds.backed
    (by simp [Event.settles]) rfl
  cases e <;> simp [Event.burns] at matching
  subst i
  exact ⟨_, member⟩

/-- A record must include the external evidence for the commands in each
transaction, including those attempted before a later subcall reverted. -/
def Observed {σ : Type} (env : Execution.Env σ) (i g operator : Nat) (src : Execution.State σ)
    (io : List Execution.Command × Execution.Observation) (dst : Execution.State σ) : Prop :=
  Execution.Supported env src io.1 ∧
    (Execution.executor env).Observed (Execution.observationView env i g operator) src io dst

theorem observed_history {σ : Type} {env : Execution.Env σ} {i g operator : Nat}
    {src dst : Execution.State σ} {log : List (List Execution.Command × Execution.Observation)}
    (start : Execution.Valid env src)
    (run : Lib.StateMachine.Run (Observed env i g operator) src log dst) :
    Rewards dst.gateway.log ∧ Stake.Lifecycle.Sound dst.stake.storage := by
  have projected : Lib.StateMachine.Run (Execution.Transition env) src (log.map Prod.fst) dst :=
    run.map id Prod.fst fun _ _ _ step => ⟨step.1, step.2.1⟩
  obtain ⟨inv, stake⟩ := Execution.history env src start projected
  exact ⟨rewards inv, stake⟩

variable [DecidableEq γ] {ledger : List (Spend α)}

/-- Escrow, refund and burn are roles of one withdrawal graph. Cancellation
allows that graph to initialize again, so these roles may occur repeatedly. -/
def escrow (g : γ) : Event ι γ → Bool
  | .escrowed _ h => g = h
  | _ => false

def refund (g : γ) : Event ι γ → Bool
  | .refunded _ h => g = h
  | _ => false

def burn (g : γ) : Event ι γ → Bool
  | .burned _ h => g = h
  | _ => false

omit [DecidableEq ι] in
theorem disjoint (g : γ) (e : Event ι γ) : burn g e = true → refund g e = false := by
  cases e <;> simp [burn, refund]

/-- An initialized withdrawal reserves one escrow event. A dispute can
close the graph without releasing escrow, hence the inequality. -/
theorem reserved (reach : Reachable W s) (g : γ) :
    s.log.countP (Lib.Bridge.finalizes burn refund g) +
      (if (s.withdraw g).status = .initialized then 1 else 0) ≤ s.log.countP (escrow g) := by
  induction reach with
  | start => simp [initial]
  | @step s t prev next ih =>
    cases next with
    | entry e a ok =>
      obtain ⟨enabled, rfl⟩ := (Machine.exec_iff a (program e) s).mp ok
      by_cases same : g = a.graph
      · subst g
        cases e <;> simp [program, allowed, Op.allow, after, Op.apply, State.setPegin,
          State.setWithdraw, State.emit, put, Lib.Bridge.finalizes,
          burn, refund, escrow] at enabled ⊢ <;> grind
      · cases e <;> simp [program, after, Op.apply, State.setPegin, State.setWithdraw,
          State.emit, put, same, Lib.Bridge.finalizes, burn, refund, escrow] <;>
          exact ih
    | happy h _ _ _ _ ok | unhappy h _ _ _ _ ok =>
      simp [State.settle, State.emit, State.setPegin, State.setWithdraw, put,
        Lib.Bridge.finalizes, burn, refund, escrow]
      grind
    | disproved h _ _ ok =>
      simp [State.disprove, State.emit, State.setWithdraw, put,
        Lib.Bridge.finalizes, burn, refund, escrow]
      grind

theorem escrow_backed (reach : Reachable W s) :
    Backed escrow (Lib.Bridge.finalizes burn refund) s.log := by
  intro g
  exact Nat.le_trans (Nat.le_add_right _ _) (reserved reach g)

/-- A reward relates an instance and a posted graph with the same peg-in ID. -/
theorem identity (reach : Reachable W s) :
    Lib.Bridge.Preserves (fun i => (s.pegin i).txid) (fun g => (s.graph g).field .peginTxid)
      (fun i g => ∃ path, .settled i g path ∈ s.log) := by
  rintro i g ⟨path, logged⟩
  obtain ⟨_, _, _, peg, _⟩ := (reachable_trail reach).taken i g path logged
  exact peg.symm

/-- A final Take in the log is tied to the unique confirmed spend of the
peg-in's output zero. Neither the destination nor its amount is projected. -/
def Consumes (s : State ι γ α) (ledger : List (Spend α)) : Prop :=
  ∀ i g path, .settled i g path ∈ s.log →
    ∃ t ∈ ledger, t.txid = (s.graph g).field path ∧ ((s.pegin i).txid, 0) ∈ t.inputs ∧
      ∀ u ∈ ledger, ((s.pegin i).txid, 0) ∈ u.inputs → u = t

theorem consumes (reach : Reachable W s) (view : View W.digest W.parse W.accepted ledger)
    (graphs : Graphs W s ledger) : Consumes s ledger := by
  intro i g path logged
  obtain ⟨_, _, published, _, _, route, checked⟩ := (reachable_trail reach).taken i g path logged
  obtain ⟨w, v, id, graph, covers⟩ := graphs g published
  obtain ⟨t, mined, named⟩ := view.named _ (view.final checked)
  have bindPeg : (s.pegin i).txid = id .pegin :=
    (identity reach i g ⟨path, logged⟩).trans (graph.field .peginTxid)
  have uses : ((s.pegin i).txid, 0) ∈ t.inputs := by
    rw [bindPeg]
    apply (covers.owned (role path) t mined (named.trans (graph.field path))).subset
    rcases route with rfl | rfl <;> simp [role, spent, take1_inputs, take2_inputs]
  exact ⟨t, mined, named, uses, fun u hu input => same_spend view.single hu mined input uses⟩

theorem outcomes (reach : Reachable W s) (view : View W.digest W.parse W.accepted ledger)
    (graphs : Graphs W s ledger) : Once Event.closes s.log :=
  reachable_closes reach view graphs

omit [DecidableEq ι] in
theorem no_dispute {log : List (Event ι γ)} (once : Once Event.closes log)
    {i : ι} {g : γ} {path : Field} (paid : .settled i g path ∈ log) (kind : Disprove.Kind) :
    .disproved g kind ∉ log := by
  intro disputed
  have eq := Lib.Bridge.exclusive once (k := g) paid disputed
    (by simp [Event.closes]) (by simp [Event.closes])
  cases eq

/-- Two alternative response budgets, measured at confirmation heights. -/
def Timely (n : Network) (c : TimelockConfig) (asserted initialized mined : Nat) : Prop :=
  ∃ verified,
    (verified ≤ asserted + 1 + action n ∧
      mined ≤ verified + disprove_timelock_blocks n c + action n) ∨
    (∃ committed, committed < initialized + operator_commit_timelock_blocks n c ∧
      verified ≤ committed + reaction n + inclusion n ∧
      mined ≤ verified + disprove_timelock_blocks n c + inclusion n + safety n)

/-- A competing spend can include funding inputs or be outside the graph.
Its height rules out its being the Take2 transaction itself. -/
theorem timely_excludes {w v : Nat} {id : Tx w v → α} {g : γ}
    (reach : Reachable W s) (view : View W.digest W.parse W.accepted ledger)
    (graph : Disprove.OnGraph id (s.graph g)) (covers : Covers id ledger)
    (n : Network) (c : TimelockConfig) (valid : validate_timelock_config n c)
    (height : α → Nat)
    (csv : ∀ t ∈ ledger, t.txid = id .take2 →
      take2Height n c (height (id .operator_assert)) (height (id .watchtower_challenge_init))
        ≤ height t.txid)
    {response : Spend α} (mined : response ∈ ledger)
    (uses : (id .operator_assert, v) ∈ response.inputs)
    (timely : Timely n c (height (id .operator_assert)) (height (id .watchtower_challenge_init))
      (height response.txid)) (i : ι) : .settled i g .take2Txid ∉ s.log := by
  intro logged
  obtain ⟨_, _, _, _, _, _, checked⟩ := (reachable_trail reach).taken i g .take2Txid logged
  obtain ⟨t, confirmed, tx⟩ := view.named _ (view.final checked)
  have named : t.txid = id .take2 := tx.trans (graph.field .take2Txid)
  have shared : (id .operator_assert, v) ∈ t.inputs :=
    (covers.owned .take2 t confirmed named).subset (by simp [spent, take2_inputs])
  have same := same_spend view.single mined confirmed uses shared
  have late := csv t confirmed named
  rw [← same] at late
  apply (Nat.not_lt_of_ge late)
  obtain ⟨verified, early⟩ := timely
  rcases early with ⟨respond, arrive⟩ | ⟨commit, before, respond, arrive⟩
  · exact after_assert n c valid _ _ _ verified _ (Nat.le_refl _) respond arrive
  · exact after_commit n c valid _ _ commit verified _ before respond arrive

end Composition.BitVM.Bridge
