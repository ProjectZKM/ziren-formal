import Std
import Projects.BitVMNode.BitvmGc.Graph.Extraction

/-! Competing spends in the graph projection. The arguments w and v are
the numbers of watchtowers and verifiers. -/
namespace BitVM.Graph

variable {w v : Nat}

theorem take1_inputs (w v : Nat) :
    inputs (.take1 : Tx w v) =
      [(.pegin, 0), (.kickoff, 0), (.kickoff, 1), (.kickoff, 2), (.kickoff, 3)] := by
  rfl

theorem take2_inputs (w v : Nat) :
    inputs (.take2 : Tx w v) =
      [(.pegin, 0), (.operator_assert, v), (.watchtower_challenge_init, w * 2 + 1),
       (.kickoff, 3)] := by
  simp [inputs]

theorem kickoff_inputs (w v : Nat) :
    inputs (.next_prekickoff : Tx w v) = [(.cur_prekickoff, 2)] ∧
    inputs (.kickoff : Tx w v) = [(.cur_prekickoff, 1)] ∧
    inputs (.force_skip_kickoff : Tx w v) = [(.cur_prekickoff, 1), (.next_prekickoff, 0)] ∧
    inputs (.quick_challenge : Tx w v) = [(.kickoff, 3), (.next_prekickoff, 0)] ∧
    inputs (.challenge_incomplete_kickoff : Tx w v) = [(.kickoff, 3), (.next_prekickoff, 2)] := by
  simp [inputs]

theorem dispute_inputs (w v : Nat) :
    inputs (.challenge : Tx w v) = [(.kickoff, 0)] ∧
    inputs (.watchtower_challenge_init : Tx w v) = [(.kickoff, 1)] ∧
    inputs (.operator_assert : Tx w v) = [(.kickoff, 2)] ∧
    inputs (.operator_commit_timeout : Tx w v) =
      [(.watchtower_challenge_init, w * 2), (.watchtower_challenge_init, w * 2 + 1)] ∧
    inputs (.pubin_disprove : Tx w v) = [(.operator_assert, v)] := by
  simp [inputs]

theorem verifier_inputs (w : Nat) (i : Fin v) :
    inputs (.verifier_asserts i : Tx w v) = [(.operator_assert, i.val)] ∧
    inputs (.disproves i : Tx w v) = [(.verifier_asserts i, 0), (.operator_assert, v)] := by
  simp [inputs]

theorem watchtower_inputs (v : Nat) (i : Fin w) :
    inputs (.watchtower_challenge_timeouts i : Tx w v) =
      [(.watchtower_challenge_init, i.val * 2), (.watchtower_challenge_init, i.val * 2 + 1)] ∧
    inputs (.operator_challenge_nacks i : Tx w v) =
      [(.watchtower_challenge_init, i.val * 2 + 1), (.watchtower_challenge_init, w * 2 + 1)] := by
  simp [inputs]

theorem unique_inputs (t : Tx w v) : (inputs t).Nodup := by
  cases t <;> simp [inputs] <;> omega

/-- A direct conflict is a shared symbolic outpoint between distinct roles. -/
def Conflict (a b : Tx w v) : Prop :=
  a ≠ b ∧ ∃ p ∈ inputs a, p ∈ inputs b

def Take1Rival : Tx w v → Prop
  | .take2 | .challenge | .watchtower_challenge_init | .operator_assert
  | .quick_challenge | .challenge_incomplete_kickoff => True
  | _ => False

def Take2Rival : Tx w v → Prop
  | .take1 | .disproves _ | .pubin_disprove | .operator_commit_timeout
  | .operator_challenge_nacks _ | .quick_challenge | .challenge_incomplete_kickoff => True
  | _ => False

theorem take1_conflicts (b : Tx w v) : Conflict .take1 b ↔ Take1Rival b := by
  cases b <;> simp [Conflict, inputs, Take1Rival, or_and_right, exists_or]

theorem take2_conflicts (b : Tx w v) : Conflict .take2 b ↔ Take2Rival b := by
  cases b <;> simp [Conflict, inputs, Take2Rival, or_and_right, exists_or] <;> omega

/-- Every projected input maps to an actual outpoint. No injectivity
assumption is required for exclusion. -/
def spent {α : Type} (id : Tx w v → α) (t : Tx w v) : List (α × Nat) :=
  (inputs t).map fun (parent, slot) => (id parent, slot)

def SingleSpend {α : Type} (id : Tx w v → α) (history : List (Tx w v)) : Prop :=
  (history.flatMap (spent id)).Nodup

variable {α : Type} {id : Tx w v → α} {history : List (Tx w v)}

theorem exclusive {a b : Tx w v} (valid : SingleSpend id history) (h : Conflict a b) :
    a ∈ history → b ∉ history := by
  obtain ⟨ne, p, pa, pb⟩ := h
  have ha : (id p.1, p.2) ∈ spent id a := List.mem_map.mpr ⟨p, pa, rfl⟩
  have hb : (id p.1, p.2) ∈ spent id b := List.mem_map.mpr ⟨p, pb, rfl⟩
  induction history with
  | nil => simp
  | cons t ts ih =>
    rw [SingleSpend, List.flatMap_cons, List.nodup_append] at valid
    obtain ⟨_, tail, disjoint⟩ := valid
    intro aMem bMem
    rcases List.mem_cons.mp aMem with rfl | aTail
    · rcases List.mem_cons.mp bMem with rfl | bTail
      · exact ne rfl
      · exact disjoint _ ha _ (List.mem_flatMap.mpr ⟨_, bTail, hb⟩) rfl
    · rcases List.mem_cons.mp bMem with rfl | bTail
      · exact disjoint _ hb _ (List.mem_flatMap.mpr ⟨_, aTail, ha⟩) rfl
      · exact ih tail aTail bTail

theorem take1_excludes (valid : SingleSpend id history) (taken : .take1 ∈ history)
    (b : Tx w v) (rival : Take1Rival b) : b ∉ history :=
  exclusive valid ((take1_conflicts b).mpr rival) taken

theorem take2_excludes (valid : SingleSpend id history) (taken : .take2 ∈ history)
    (b : Tx w v) (rival : Take2Rival b) : b ∉ history :=
  exclusive valid ((take2_conflicts b).mpr rival) taken

end BitVM.Graph
