import Composition.BitVM.Disprove.Extraction
import Composition.BitVM.Happy.Proofs

/-! Each accepted dispute type names outpoints of the posted graph. The ledger
premises turn them into exclusion of Take1 and Take2. -/
open BitVM.Graph

namespace Composition.BitVM.Disprove

variable {α : Type} {w v : Nat}
variable (digest : List UInt8 → α) (parse : List UInt8 → Option (List (α × Nat)))

/-- Identifier of a supplied transaction, computed as `_computeTxid` does. -/
def txid (r : Raw) : α := digest (packed.flatMap r.part)

def allow (c : Call α) : Action → Prop
  | .committee => c.authorized
  | .open => ¬ c.closed
  | .start => omissible c.kind = true ∧ c.start.inputs = [] ∨
      (∀ t ∈ startTests, t.holds c (txid digest c.start) (parse c.start.inputs)) ∧
        c.verified (txid digest c.start)
  | .finish => ∀ t ∈ finishTests c.kind, t.holds c (txid digest c.finish) (parse c.finish.inputs)
  | .verified => c.verified (txid digest c.finish)
  | .disproved => True
  | .slash => c.slashed
  | .payChallenger => c.challengerPaid
  | .payDisprover => c.disproverPaid

/-- The flag records the only status write of the entry. -/
def exec (c : Call α) (out : Bool) : List Action → Bool → Prop
  | [], s => out = s
  | op :: ops, s => allow digest parse c op ∧
      exec c out ops (match op with | .disproved => true | _ => s)

def Success (c : Call α) (out : Bool) : Prop := exec digest parse c out route false

/-- The posted scalars and arrays belong to one graph. The last two conditions
can be checked on the posted data. -/
structure OnGraph (id : Tx w v → α) (d : Data α) : Prop where
  field : ∀ key, d.field key = id (role key)
  table : ∀ key, d.table key = (row key).map id
  small : v < 2 ^ 32
  distinct : ∀ i, id (.verifier_asserts i) ≠ id .pegin

/-- The transaction that a successful call of each type must supply. -/
def Refers (id : Tx w v → α) (c : Call α) : Prop :=
  match c.kind with
  | .disprove => ∃ (i : Fin v) (l : List (α × Nat)), c.index = i ∧ parse c.finish.inputs = some l ∧
      l[0]? = some (id (.verifier_asserts i), 0) ∧ l[1]? = some (id .operator_assert, v)
  | .quickChallenge | .challengeIncompleteKickoff =>
      ∃ l, parse c.finish.inputs = some l ∧ l[0]? = some (id .kickoff, 3)
  | .pubinDisprove => digest c.finish.consensus ≠ id .take2 ∧
      ∃ l, parse c.finish.inputs = some l ∧ (id .operator_assert, v) ∈ l
  | .operatorChallengeNack => ∃ i : Fin w, c.index = i ∧
      digest c.finish.consensus = id (.operator_challenge_nacks i)
  | .operatorCommitTimeout => digest c.finish.consensus = id .operator_commit_timeout

/-- A supplied start transaction spends connector A. Only the main Disprove type
requires one. -/
def Started (id : Tx w v → α) (c : Call α) : Prop :=
  c.kind ≠ .disprove ∧ c.start.inputs = [] ∨
  c.verified (digest c.start.consensus) ∧
    ∃ l, parse c.start.inputs = some l ∧ l[0]? = some (id .kickoff, 0)

variable {digest parse} {id : Tx w v → α} {c : Call α} {out : Bool}

theorem success_iff : Success digest parse c out ↔
    c.authorized ∧ ¬ c.closed ∧ allow digest parse c .start ∧ allow digest parse c .finish ∧
    c.verified (digest c.finish.consensus) ∧ c.slashed ∧ c.challengerPaid ∧ c.disproverPaid ∧
    out = true := by
  simp [Success, exec, route, allow, txid, raw_packed]

theorem started (h : OnGraph id c.posted) (ok : allow digest parse c .start) :
    Started digest parse id c := by
  rcases ok with ⟨skip, empty⟩ | ⟨tests, checked⟩
  · refine .inl ⟨fun k => ?_, empty⟩
    rw [k] at skip
    exact absurd skip (by decide)
  · simp only [startTests, List.mem_singleton, forall_eq, Test.holds, Ref.val, Slot.val,
      Option.some.injEq, h.field, role] at tests
    obtain ⟨l, _, parses, rfl, first⟩ := tests
    exact .inr ⟨by simpa [txid, raw_packed] using checked, l, parses, first⟩

theorem finish_refers (h : OnGraph id c.posted) (ok : allow digest parse c .finish) :
    Refers digest parse id c := by
  have size : (c.posted.table .verifierAssertTxids).length % 2 ^ 32 = v := by
    simp [h.table, row, Nat.mod_eq_of_lt h.small]
  unfold allow at ok
  unfold Refers
  split <;> rename_i k <;>
    simp only [k, finishTests, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Test.holds, Ref.val, Slot.val, size, Option.some.injEq, h.field, role,
      txid, raw_packed] at ok
  · obtain ⟨bound, ⟨l, _, parses, rfl, second⟩, l', p, parses', entry, first⟩ := ok
    obtain rfl := Option.some.inj (parses.symm.trans parses')
    have small : c.index < v := by simpa [h.table, row] using bound
    refine ⟨⟨c.index, small⟩, l, rfl, parses, ?_, second⟩
    simp only [h.table, row, List.getElem?_map, List.getElem?_ofFn, small, dite_true,
      Option.map_some, Option.some.injEq] at entry
    rw [first, ← entry]
  · obtain ⟨l, _, parses, rfl, first⟩ := ok
    exact ⟨l, parses, first⟩
  · obtain ⟨l, _, parses, rfl, first⟩ := ok
    exact ⟨l, parses, first⟩
  · obtain ⟨⟨_, rfl, ne⟩, l, _, parses, rfl, mem⟩ := ok
    exact ⟨ne, l, parses, mem⟩
  · obtain ⟨bound, entry⟩ := ok
    have small : c.index < w := by simpa [h.table, row] using bound
    refine ⟨⟨c.index, small⟩, rfl, ?_⟩
    simpa [h.table, row, List.getElem?_ofFn, small] using entry.symm
  · exact ok.symm

variable {verified : α → Prop} {ledger : List (Spend α)}

theorem head_prefix {l : List (α × Nat)} {x : α × Nat} (h : l[0]? = some x) : [x] <+: l := by
  cases l <;> simp_all

theorem at_prefix {xs l : List (α × Nat)} {i : Nat} {x : α × Nat} (h : xs <+: l)
    (hx : xs[i]? = some x) : l[i]? = some x := by
  obtain ⟨_, rfl⟩ := h
  have small : i < xs.length := (List.getElem?_eq_some_iff.mp hx).1
  rw [List.getElem?_append_left small, hx]

/-- The dispute transaction spends an output that Take2 also needs. -/
theorem no_take2 (view : View digest parse verified ledger) (covers : Covers id ledger)
    (graph : OnGraph id c.posted) (checked : verified (digest c.finish.consensus))
    (refers : Refers digest parse id c) : ∀ s ∈ ledger, s.txid ≠ id .take2 := by
  intro s hs named
  have take := covers.owned .take2 s hs named
  simp only [spent, take2_inputs, List.map_cons, List.map_nil] at take
  unfold Refers at refers
  split at refers
  · obtain ⟨i, l, _, parses, first, second⟩ := refers
    have hf := view.parsed _ _ parses (view.final checked)
    have same := same_spend view.single hs hf (take.subset (by simp))
      (show (id .operator_assert, v) ∈ l from List.mem_of_getElem? second)
    subst same
    have := (at_prefix take (i := 0) rfl).symm.trans first
    exact graph.distinct i (congrArg Prod.fst (Option.some.inj this)).symm
  · obtain ⟨l, parses, first⟩ := refers
    have := apart view.single hs (view.parsed _ _ parses (view.final checked)) take
      (head_prefix first) (p := (id .kickoff, 3)) (by simp) (by simp)
    simp at this
  · obtain ⟨l, parses, first⟩ := refers
    have := apart view.single hs (view.parsed _ _ parses (view.final checked)) take
      (head_prefix first) (p := (id .kickoff, 3)) (by simp) (by simp)
    simp at this
  · obtain ⟨ne, l, parses, mem⟩ := refers
    have same := same_spend view.single hs (view.parsed _ _ parses (view.final checked))
      (take.subset (by simp)) (show (id .operator_assert, v) ∈ l from mem)
    exact ne ((congrArg Spend.txid same).symm.trans named)
  · obtain ⟨i, _, is⟩ := refers
    obtain ⟨f, hf, name⟩ := view.named _ (view.final checked)
    have nack := covers.owned (.operator_challenge_nacks i) f hf (name.trans is)
    simp only [spent, watchtower_inputs, List.map_cons, List.map_nil] at nack
    have := apart view.single hs hf take nack (p := (id .watchtower_challenge_init, w * 2 + 1))
      (by simp) (by simp)
    simp at this
  · obtain ⟨f, hf, name⟩ := view.named _ (view.final checked)
    have timeout := covers.owned .operator_commit_timeout f hf (name.trans refers)
    simp only [spent, dispute_inputs, List.map_cons, List.map_nil] at timeout
    have same := same_spend view.single hs hf
      (p := (id .watchtower_challenge_init, w * 2 + 1)) (take.subset (by simp))
      (timeout.subset (by simp))
    subst same
    have third := at_prefix take (i := 2) rfl
    have second := at_prefix timeout (i := 1) rfl
    have unique : s.inputs.Nodup := inputs_nodup view.single hs
    have := (unique.getElem?_inj (List.getElem?_eq_some_iff.mp second).1).mp
      (second.trans third.symm)
    omega

/-- A confirmed output of Assert or the watchtower transaction needs a Kickoff
output that Take1 also spends. -/
theorem no_take1_of_parent (view : View digest parse verified ledger) (covers : Covers id ledger)
    {parent : Tx w v} {slot slot' : Nat} (needs : inputs parent = [(.kickoff, slot' + 1)])
    (common : slot' < 2)
    {f : Spend α} (hf : f ∈ ledger) (uses : (id parent, slot) ∈ f.inputs) :
    ∀ s ∈ ledger, s.txid ≠ id .take1 := by
  intro s hs named
  have take := covers.owned .take1 s hs named
  simp only [spent, take1_inputs, List.map_cons, List.map_nil] at take
  obtain ⟨p, hp, name⟩ := covers.parents parent slot f hf uses
  have owned := covers.owned parent p hp name
  simp only [spent, needs, List.map_cons, List.map_nil] at owned
  have := apart view.single hs hp take owned (p := (id .kickoff, slot' + 1))
    (by obtain rfl | rfl : slot' = 0 ∨ slot' = 1 := by omega
        all_goals simp) (by simp)
  simp at this

theorem no_take1 (view : View digest parse verified ledger) (covers : Covers id ledger)
    (checked : verified (digest c.finish.consensus))
    (refers : Refers digest parse id c) : ∀ s ∈ ledger, s.txid ≠ id .take1 := by
  have direct : ∀ l, parse c.finish.inputs = some l → l[0]? = some (id .kickoff, 3) →
      ∀ s ∈ ledger, s.txid ≠ id .take1 := by
    intro l parses first s hs named
    have take := covers.owned .take1 s hs named
    simp only [spent, take1_inputs, List.map_cons, List.map_nil] at take
    have := apart view.single hs (view.parsed _ _ parses (view.final checked)) take
      (head_prefix first) (p := (id .kickoff, 3)) (by simp) (by simp)
    simp at this
  unfold Refers at refers
  split at refers
  · obtain ⟨_, l, _, parses, _, second⟩ := refers
    exact no_take1_of_parent view covers (dispute_inputs w v).2.2.1 (by decide)
      (view.parsed _ _ parses (view.final checked)) (List.mem_of_getElem? second)
  · obtain ⟨l, parses, first⟩ := refers
    exact direct l parses first
  · obtain ⟨l, parses, first⟩ := refers
    exact direct l parses first
  · obtain ⟨_, l, parses, mem⟩ := refers
    exact no_take1_of_parent view covers (dispute_inputs w v).2.2.1 (by decide)
      (view.parsed _ _ parses (view.final checked)) mem
  · obtain ⟨i, _, is⟩ := refers
    obtain ⟨f, hf, name⟩ := view.named _ (view.final checked)
    exact no_take1_of_parent view covers (dispute_inputs w v).2.1 (by decide) hf
      ((covers.owned (.operator_challenge_nacks i) f hf (name.trans is)).subset
        (a := (id .watchtower_challenge_init, w * 2 + 1)) (by simp [spent, watchtower_inputs]))
  · obtain ⟨f, hf, name⟩ := view.named _ (view.final checked)
    exact no_take1_of_parent view covers (dispute_inputs w v).2.1 (by decide) hf
      ((covers.owned .operator_commit_timeout f hf (name.trans refers)).subset
        (a := (id .watchtower_challenge_init, w * 2 + 1)) (by simp [spent, dispute_inputs]))

end Composition.BitVM.Disprove
