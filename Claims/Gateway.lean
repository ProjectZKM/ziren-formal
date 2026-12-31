import Claims.DisproveSettlement
import Composition.BitVM.Machine.Proofs

/-! Arbitrary sequences of successful Gateway calls. Status and payment bounds
follow from storage alone. A single final outcome also needs the ledger, since the
disprove entry accepts a completed withdrawal. -/
open BitVM.Graph Composition.BitVM Composition.BitVM.Machine

namespace Formal

variable {ι γ α : Type} [DecidableEq ι] [DecidableEq γ]
variable {W : World ι α} {s s' : State ι γ α} {ledger : List (Spend α)}

/-- A peg-in instance is settled at most once over all of its graphs, and only
after its pegBTC was burned. No assumption on Bitcoin is used. -/
theorem gateway_paid_once (reach : Reachable W s) (i : ι) :
    s.log.countP (Event.settles i) ≤ s.log.countP (Event.burns i) ∧
    s.log.countP (Event.burns i) ≤ 1 :=
  ⟨((reachable_inv reach).paid i).1, ((reachable_inv reach).burnt i).1⟩

/-- Two graphs of one instance never hold the peg-in together. A withdrawal in
progress keeps its instance Locked on the posted peg-in. -/
theorem gateway_exclusive_lock (reach : Reachable W s) (g h : γ)
    (first : (s.withdraw g).active) :
    (s.pegin (s.withdraw g).inst).status = .locked ∧
    (s.graph g).field .peginTxid = (s.pegin (s.withdraw g).inst).txid ∧
    ((s.withdraw h).active → (s.withdraw g).inst = (s.withdraw h).inst → g = h) :=
  have inv := reachable_inv reach
  ⟨inv.locked g first, (inv.posted g first).2, inv.sole g h first⟩

/-- Two graphs posted for the same Bitcoin peg-in are never both settled, on
either path. `unique` states that a transaction identifier determines the instance
that `_parsePegin` reads. -/
theorem gateway_shared_pegin (reach : Reachable W s)
    (unique : ∀ r r' i i', W.digest r.consensus = W.digest r'.consensus →
      W.owner r = some i → W.owner r' = some i' → i = i')
    {g h : γ} (ne : g ≠ h)
    (shared : (s.graph g).field .peginTxid = (s.graph h).field .peginTxid)
    {i j : ι} {p q : Field} :
    ¬ (.settled i g p ∈ s.log ∧ .settled j h q ∈ s.log) := by
  rintro ⟨mg, mh⟩
  have trail := reachable_trail reach
  obtain ⟨_, _, pub, eg, _⟩ := trail.taken i g p mg
  obtain ⟨_, _, pub', eh, _⟩ := trail.taken j h q mh
  obtain ⟨r, dr, or⟩ := trail.parsed i (eg ▸ pub)
  obtain ⟨r', dr', or'⟩ := trail.parsed j (eh ▸ pub')
  obtain rfl := unique r r' i j (dr.trans ((eg.symm.trans shared).trans (eh.trans dr'.symm))) or or'
  have two := two_members (f := Event.settles i) mg mh (by simp [ne]) (by simp [Event.settles])
    (by simp [Event.settles])
  have := gateway_paid_once reach i
  omega

/-- Disproved is absorbing and posted graph data are immutable. -/
theorem gateway_stable (next : Step W s s') (g : γ) :
    ((s.withdraw g).status = .disproved → (s'.withdraw g).status = .disproved) ∧
    ((s.graph g).field .peginTxid ≠ W.zero → s'.graph g = s.graph g) :=
  ⟨(step_stable next g).2, (step_stable next g).1⟩

omit [DecidableEq ι] in
/-- A successful disprove call writes only the status of its own withdrawal. The
peg-in keeps its status and every other withdrawal is untouched. -/
theorem gateway_disprove_state {g : γ} {d : Dispute} {out : Bool}
    (ok : Disprove.Success W.digest W.parse (s.dispute W g d) out) :
    let after := s.disprove g d.kind out
    (after.withdraw g).status = .disproved ∧ (after.withdraw g).inst = (s.withdraw g).inst ∧
    (∀ h, h ≠ g → after.withdraw h = s.withdraw h) ∧ after.pegin = s.pegin ∧
    after.graph = s.graph := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := Disprove.success_iff.mp ok
  refine ⟨?_, ?_, fun h ne => ?_, rfl, rfl⟩ <;>
    simp_all [State.disprove, State.setWithdraw, State.emit, put_apply]

/-- Under the ledger premises every withdrawal has at most one final outcome
among Take1, Take2 and Disproved. -/
theorem gateway_one_outcome (reach : Reachable W s)
    (view : View W.digest W.parse W.accepted ledger) (graphs : Graphs W s ledger) (g : γ) :
    s.log.countP (Event.closes g) ≤ 1 :=
  reachable_closes reach view graphs g

/-- At most one Take of all graphs that share a peg-in confirms. The two
projections may have different sizes. -/
theorem shared_pegin_ledger {w v w' v' : Nat} {id : Tx w v → α} {id' : Tx w' v' → α}
    (single : Single ledger) (covers : Covers id ledger) (covers' : Covers id' ledger)
    (shared : id .pegin = id' .pegin) {a b : Spend α} (ha : a ∈ ledger) (hb : b ∈ ledger)
    (ta : a.txid = id .take1 ∨ a.txid = id .take2)
    (tb : b.txid = id' .take1 ∨ b.txid = id' .take2) : a = b := by
  have first : ∀ {w v : Nat} {id : Tx w v → α}, Covers id ledger → ∀ {a : Spend α}, a ∈ ledger →
      a.txid = id .take1 ∨ a.txid = id .take2 → (id .pegin, 0) ∈ a.inputs := by
    intro w v id covers a ha ta
    rcases ta with ta | ta
    · exact (covers.owned _ a ha ta).subset (by simp [spent, inputs])
    · exact (covers.owned _ a ha ta).subset (by simp [spent, inputs])
  exact same_spend single ha hb (first covers ha ta) (shared ▸ first covers' hb tb)

section Witness

/-- Two graphs `false` and `true` of one peg-in with distinct Kickoffs. The first
is canceled and then disproved by a guardian spend. The second settles by Take1. -/
private def name (g : Bool) (t : Tx 1 1) : Nat :=
  match t with
  | .pegin => 1
  | .cur_prekickoff => if g then 20 else 10
  | .next_prekickoff => if g then 21 else 11
  | .kickoff => if g then 22 else 12
  | .quick_challenge => if g then 23 else 13
  | .take1 => if g then 24 else 14
  | .take2 => if g then 25 else 15
  | _ => if g then 26 else 16

private def chain : List (Spend Nat) :=
  [⟨1, []⟩, ⟨10, []⟩, ⟨11, [(10, 2)]⟩, ⟨12, [(10, 1)]⟩, ⟨13, [(12, 3), (11, 0)]⟩,
   ⟨20, []⟩, ⟨22, [(20, 1)]⟩, ⟨24, [(1, 0), (22, 0), (22, 1), (22, 2), (22, 3)]⟩]

/-- One input byte stands for a transaction. -/
private def base (accepted : Nat → Prop) : World Nat Nat where
  digest b := ((b.drop 4).headD 0).toNat
  parse b := match b with
    | [k] => (chain.find? (·.txid == k.toNat)).map (·.inputs)
    | _ => none
  owner r := if ((r.consensus.drop 4).headD 0).toNat = 1 then some 7 else none
  accepted := accepted
  zero := 0
  unused := 0

private def world : World Nat Nat := base (· ∈ chain.map (·.txid))

private instance : DecidablePred world.accepted := fun x =>
  inferInstanceAs (Decidable (x ∈ chain.map (·.txid)))

/-- A light client that accepts every proof. -/
private def trusting : World Nat Nat := base fun _ => True

private instance : DecidablePred trusting.accepted := fun _ => inferInstanceAs (Decidable True)

private def raw (k : UInt8) : Raw := ⟨⟨Vector.replicate 4 0, [k], []⟩, Vector.replicate 4 0⟩

private def data (g : Bool) : Disprove.Data Nat where
  field key := name g (role key)
  table key := (Disprove.row key).map (name g)

private def args (g : Bool) (k : UInt8) : Args Nat Bool Nat := ⟨7, g, data g, raw k⟩

/-- Calls before and after the dispute of the first graph. -/
private def opening : List (Entry × Args Nat Bool Nat) :=
  [(.postPeginRequest, args false 0), (.answerPeginRequest, args false 0),
   (.postPeginData, args false 1), (.postGraphData, args false 0), (.postGraphData, args true 0),
   (.initWithdraw, args false 0), (.committeeCancelWithdraw, args false 0)]

private def closing : List (Entry × Args Nat Bool Nat) :=
  [(.initWithdraw, args true 0), (.proceedWithdraw, args true 22)]

private def play (W : World Nat Nat) (s : State Nat Bool Nat)
    (calls : List (Entry × Args Nat Bool Nat)) : State Nat Bool Nat :=
  calls.foldl (fun s c => after W c.2 (program c.1) s) s

private def Plays (W : World Nat Nat) (s : State Nat Bool Nat) :
    List (Entry × Args Nat Bool Nat) → Prop
  | [] => True
  | c :: calls => allowed W c.2 (program c.1) s ∧ Plays W (after W c.2 (program c.1) s) calls

private instance decidePlays {W : World Nat Nat} [DecidablePred W.accepted] :
    (calls : List (Entry × Args Nat Bool Nat)) → (s : State Nat Bool Nat) →
      Decidable (Plays W s calls)
  | [], _ => .isTrue trivial
  | c :: calls, s =>
    have := decidePlays (W := W) calls (after W c.2 (program c.1) s)
    inferInstanceAs (Decidable (_ ∧ _))

private theorem plays {W : World Nat Nat} {s : State Nat Bool Nat} (reach : Reachable W s)
    (calls : List (Entry × Args Nat Bool Nat)) (ok : Plays W s calls) :
    Reachable W (play W s calls) := by
  induction calls generalizing s with
  | nil => exact reach
  | cons c calls ih =>
    exact ih (reach.step (.entry c.1 c.2 ((exec_iff _ _ _).mpr ⟨ok.1, rfl⟩))) ok.2

private def challenge : Dispute :=
  ⟨.quickChallenge, 0, ⟨⟨Vector.replicate 4 0, [], []⟩, Vector.replicate 4 0⟩, raw 13,
    True, True, True, True⟩

private def disputed : State Nat Bool Nat :=
  (play world (initial world) opening).disprove false .quickChallenge true

private def settled : State Nat Bool Nat :=
  (play world disputed closing).settle true .take1Txid ⟨true, true⟩

private theorem disputed_reachable : Reachable world disputed := by
  refine (plays .start opening (by decide +kernel)).step (.disproved false challenge true ?_)
  refine Disprove.success_iff.mpr ⟨trivial,
    show ((play world (initial world) opening).withdraw false).status ≠ .disproved by decide +kernel,
    .inl ⟨rfl, rfl⟩, ?_,
    show _ ∈ _ by decide +kernel, trivial, trivial, trivial, rfl⟩
  simp only [Disprove.allow, State.dispute, challenge, Disprove.finishTests, List.mem_singleton,
    forall_eq, Disprove.Test.holds]
  exact ⟨[(12, 3), (11, 0)], 12, by decide +kernel, by decide +kernel, rfl⟩

private theorem settled_reachable : Reachable world settled := by
  refine (plays disputed_reachable closing (by decide +kernel)).step
    (.happy true (raw 24).toBody True True ⟨true, true⟩ ?_)
  exact (Happy.success_iff _ _ _).mpr ⟨trivial,
    show ((play world disputed closing).withdraw true).status = .processing by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, show _ ∈ _ by decide +kernel, trivial, rfl⟩

private theorem world_view : Nonempty (View world.digest world.parse world.accepted chain) := by
  refine ⟨{ included := world.accepted, confirmed := world.accepted, finalized := world.accepted,
            spv := fun _ h => h, depth := fun _ h => h, finality := fun _ h => h,
            single := by unfold Single; decide +kernel,
            named := fun x h => by simpa [world, base] using h, parsed := ?_ }⟩
  intro r l parses _
  match shape : r.inputs with
  | [] => simp [shape, world, base] at parses
  | [k] =>
    have same : world.digest r.consensus = k.toNat := by
      simp [world, base, Raw.consensus, shape]
    simp only [shape, world, base, Option.map_eq_some_iff] at parses
    obtain ⟨t, found, rfl⟩ := parses
    have named : t.txid = k.toNat := by simpa using List.find?_some found
    rw [same, ← named]
    exact List.mem_of_find?_eq_some found
  | _ :: _ :: _ => simp [shape, world, base] at parses

private theorem name_covers (g : Bool) : Covers (name g) chain := by
  constructor
  · intro t s hs
    simp only [chain, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases g <;> cases t <;>
      simp [name, spent, inputs]
  · intro t slot s hs uses
    have all : ∀ s ∈ chain, ∀ p ∈ s.inputs, ∃ parent ∈ chain, parent.txid = p.1 := by
      decide +kernel
    exact all s hs _ uses

/-- All premises of the claims above hold together after one graph of a shared
peg-in is disproved and the other one settles. -/
example : ∃ (W : World Nat Nat) (s : State Nat Bool Nat) (ledger : List (Spend Nat)),
    Reachable W s ∧ Nonempty (View W.digest W.parse W.accepted ledger) ∧ Graphs W s ledger ∧
    (∀ r r' i i', W.digest r.consensus = W.digest r'.consensus →
      W.owner r = some i → W.owner r' = some i' → i = i') ∧
    (s.graph false).field .peginTxid = (s.graph true).field .peginTxid ∧
    (s.withdraw false).status = .disproved ∧ (s.withdraw true).status = .complete ∧
    s.log.countP (Event.settles 7) = 1 := by
  refine ⟨world, settled, chain, settled_reachable, world_view, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro g _
    have same : settled.graph g = data g := by cases g <;> rfl
    exact ⟨1, 1, name g, same ▸ ⟨fun _ => rfl, fun _ => rfl, by decide, by cases g <;> decide⟩,
      name_covers g⟩
  · intro r r' i i' _ h h'
    simp only [world, base] at h h'
    split at h <;> split at h' <;> simp_all

private def completed : State Nat Bool Nat :=
  (play trusting (initial trusting) (opening ++
    [(.initWithdraw, args false 0), (.proceedWithdraw, args false 12)])).settle
      false .take1Txid ⟨true, true⟩

/-- Contract storage alone admits two outcomes for one withdrawal. The disprove
entry excludes only the Disproved status, so a light client that accepted both
transactions would let it follow a completed Take1. -/
theorem gateway_needs_ledger : ∃ (W : World Nat Nat) (s : State Nat Bool Nat) (g : Bool),
    Reachable W s ∧ s.log.countP (Event.closes g) = 2 := by
  refine ⟨trusting, completed.disprove false .quickChallenge true, false, ?_, by decide +kernel⟩
  have settled : Reachable trusting completed := by
    refine (plays .start _ (by decide +kernel)).step
      (.happy false (raw 14).toBody True True ⟨true, true⟩ ?_)
    exact (Happy.success_iff _ _ _).mpr ⟨trivial,
      show ((play trusting (initial trusting) _).withdraw false).status = .processing by
        decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, trivial, trivial, rfl⟩
  refine settled.step (.disproved false challenge true ?_)
  refine Disprove.success_iff.mpr ⟨trivial,
    show (completed.withdraw false).status ≠ .disproved by decide +kernel,
    .inl ⟨rfl, rfl⟩, ?_, trivial, trivial, trivial, trivial, rfl⟩
  simp only [Disprove.allow, State.dispute, challenge, Disprove.finishTests, List.mem_singleton,
    forall_eq, Disprove.Test.holds]
  exact ⟨[(12, 3), (11, 0)], 12, by decide +kernel, by decide +kernel, rfl⟩

end Witness

end Formal
