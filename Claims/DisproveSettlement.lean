import Claims.HappySettlement
import Composition.BitVM.Disprove.Proofs

/-! Conditional composition of the dispute transactions with the Gateway's
disprove path. The ledger holds complete transactions, since a broadcaster
chooses part of a dispute transaction. -/
open BitVM.Graph Composition.BitVM

namespace Formal

variable {w v : Nat} {α : Type} {id : Tx w v → α}
variable {digest : List UInt8 → α} {parse : List UInt8 → Option (List (α × Nat))}
variable {verified : α → Prop} {ledger : List (Spend α)} {call : Disprove.Call α} {out : Bool}

/-- What a successful disprove call refers to and writes. `Refers` lists the
outpoint or the identifier for each of the six types, and `Started` the optional
challenge. This claim does not assume Bitcoin inclusion. -/
theorem disprove_boundary (graph : Disprove.OnGraph id call.posted)
    (ok : Disprove.Success digest parse call out) :
    ¬ call.closed ∧ Disprove.Started digest parse id call ∧ Disprove.Refers digest parse id call ∧
    call.verified (digest call.finish.consensus) ∧ out = true := by
  obtain ⟨_, fresh, start, finish, checked, _, _, _, writes⟩ := Disprove.success_iff.mp ok
  exact ⟨fresh, Disprove.started graph start, Disprove.finish_refers graph finish, checked, writes⟩

/-- The outpoints in `Refers` are inputs of the graph's own dispute transactions.
The Gateway does not tell the two guardian types apart and checks no other input
of theirs. -/
theorem disprove_roles (id : Tx w v → α) (i : Fin v) (j : Fin w) :
    spent id (.disproves i) = [(id (.verifier_asserts i), 0), (id .operator_assert, v)] ∧
    (spent id .quick_challenge)[0]? = some (id .kickoff, 3) ∧
    (spent id .challenge_incomplete_kickoff)[0]? = some (id .kickoff, 3) ∧
    spent id .pubin_disprove = [(id .operator_assert, v)] ∧
    spent id (.operator_challenge_nacks j) =
      [(id .watchtower_challenge_init, j.val * 2 + 1), (id .watchtower_challenge_init, w * 2 + 1)] ∧
    spent id .operator_commit_timeout =
      [(id .watchtower_challenge_init, w * 2), (id .watchtower_challenge_init, w * 2 + 1)] := by
  simp [spent, inputs]

/-- A successful disprove call of any type leaves neither Take of the graph on
the confirmed ledger. -/
theorem disprove_excludes (view : View digest parse call.verified ledger)
    (covers : Covers id ledger) (graph : Disprove.OnGraph id call.posted)
    (ok : Disprove.Success digest parse call out) :
    ∀ s ∈ ledger, s.txid ≠ id .take1 ∧ s.txid ≠ id .take2 := by
  obtain ⟨_, _, refers, checked, _⟩ := disprove_boundary graph ok
  exact fun s hs => ⟨Disprove.no_take1 view covers checked refers s hs,
    Disprove.no_take2 view covers graph checked refers s hs⟩

/-- A supplied challenge excludes Take1 without the `parents` premise, because it
spends connector A itself. The main Disprove type always supplies one. The posted
Kickoff and peg-in identifiers must differ. -/
theorem disprove_challenged (view : View digest parse call.verified ledger)
    (owned : ∀ s ∈ ledger, s.txid = id .take1 → spent id .take1 <+: s.inputs)
    (graph : Disprove.OnGraph id call.posted) (ne : id .kickoff ≠ id .pegin)
    (given : call.start.inputs ≠ []) (ok : Disprove.Success digest parse call out) :
    ∀ s ∈ ledger, s.txid ≠ id .take1 := by
  intro s hs named
  obtain ⟨_, start, _⟩ := disprove_boundary graph ok
  rcases start with ⟨_, empty⟩ | ⟨checked, l, parses, first⟩
  · exact given empty
  · have take := owned s hs named
    simp only [spent, BitVM.Graph.take1_inputs, List.map_cons, List.map_nil] at take
    have := apart view.single hs (view.parsed _ _ parses (view.final checked)) take
      (Disprove.head_prefix first) (p := (id .kickoff, 0)) (by simp) (by simp)
    exact ne (congrArg Prod.fst this).symm

/-- With the premises of the existing Take claims on a history that the ledger
records, no Take call of a disproved graph succeeds. The calls may run in
different contract states. -/
theorem disprove_exclusive {happy unhappy : Invocation α} {history : List (Tx w v)}
    {out₁ out₂ : Writes} (view : View digest parse call.verified ledger)
    (covers : Covers id ledger) (graph : Disprove.OnGraph id call.posted)
    (recorded : ∀ t ∈ history, ∃ s ∈ ledger, s.txid = id t)
    (chain₁ : Chain id happy history) (chain₂ : Chain id unhappy history)
    (posted₁ : Posted id happy) (posted₂ : Posted id unhappy)
    (ok : Disprove.Success digest parse call out) :
    ¬ Happy.Success digest happy out₁ ∧ ¬ Success digest unhappy out₂ := by
  have none := disprove_excludes view covers graph ok
  constructor
  · intro taken
    obtain ⟨_, _, _, _, checked, _⟩ := happy_boundary posted₁ taken
    obtain ⟨s, hs, name⟩ := recorded _
      (chain₁.represented _ (chain₁.finality _ (chain₁.depth _ (chain₁.spv _ checked))))
    exact (none s hs).1 name
  · intro taken
    obtain ⟨_, _, _, _, checked, _⟩ := settlement_boundary posted₂ taken
    obtain ⟨s, hs, name⟩ := recorded _
      (chain₂.represented _ (chain₂.finality _ (chain₂.depth _ (chain₂.spv _ checked))))
    exact (none s hs).2 name

/-- `Covers.parents` is needed for the types that spend an output of Assert or of
the watchtower transaction. Single spending alone admits Take1 next to such a
transaction, because the two share no outpoint. -/
theorem disprove_needs_parents (i : Fin w) :
    ∀ t ∈ [(.pubin_disprove : Tx w v), .operator_challenge_nacks i, .operator_commit_timeout],
      SingleSpend (fun t => t) [.take1, t] ∧ ¬ Conflict .take1 t := by
  intro t ht
  refine ⟨?_, fun h => ?_⟩
  · rcases List.mem_cons.mp ht with rfl | ht
    · simp [SingleSpend, spent, inputs]
    · rcases List.mem_cons.mp ht with rfl | ht
      · simp [SingleSpend, spent, inputs]; omega
      · rw [List.mem_singleton.mp ht]; simp [SingleSpend, spent, inputs]
  · have := (take1_conflicts t).mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> exact this

end Formal
