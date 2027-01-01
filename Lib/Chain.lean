import Lib.StateMachine
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.List.Perm.Basic

/-! Rows that pass a state along a bus. Every row receives one tuple and sends one. The bus
also carries one tuple that nobody among the rows sent and one that nobody among them
receives. When the multisets of sent and received tuples agree and a clock grows on every row,
the rows have an order in which each receives what the previous one sent. -/
namespace Lib.Chain

variable {α ρ : Type} {receive send : ρ → α}

/-- The rows, in this order, lead from `first` to `last`: each row receives what the previous
one sent. -/
def Linked (receive send : ρ → α) : α → List ρ → α → Prop
  | first, [], last => first = last
  | first, row :: rest, last => receive row = first ∧ Linked receive send (send row) rest last

/-- Balance of the bus and a clock that grows on every row order the rows into one chain from
the tuple sent at the boundary to the tuple received at the boundary. -/
theorem ordered (clock : α → ℕ) (receive send : ρ → α) (rows : List ρ) (first last : α)
    (balanced : (first :: rows.map send).Perm (last :: rows.map receive))
    (grows : ∀ row ∈ rows, clock (receive row) < clock (send row)) :
    ∃ order, order.Perm rows ∧ Linked receive send first order last := by
  classical
  induction h : rows.length generalizing rows first with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp h
    exact ⟨[], List.Perm.refl _, by simpa [Linked] using balanced⟩
  | succ n ih =>
    by_cases mem : first ∈ rows.map receive
    · obtain ⟨row, member, rfl⟩ := List.mem_map.mp mem
      have split := List.perm_cons_erase member
      have sent : (send row :: (rows.erase row).map send).Perm
          (last :: (rows.erase row).map receive) := by
        have left : (receive row :: rows.map send).Perm
            (receive row :: send row :: (rows.erase row).map send) :=
          (split.map send).cons _
        have right : (last :: rows.map receive).Perm
            (receive row :: last :: (rows.erase row).map receive) :=
          ((split.map receive).cons _).trans (List.Perm.swap _ _ _)
        exact (left.symm.trans (balanced.trans right)).cons_inv
      have size : (rows.erase row).length = n := by
        rw [List.length_erase_of_mem member, h]
        rfl
      obtain ⟨order, perm, linked⟩ := ih (rows.erase row) (send row) sent
        (fun r hr => grows r (List.mem_of_mem_erase hr)) size
      exact ⟨row :: order, (perm.cons row).trans split.symm, rfl, linked⟩
    · exfalso
      have head : first = last := by
        rcases List.mem_cons.mp (balanced.subset List.mem_cons_self) with eq | other
        · exact eq
        · exact absurd other mem
      subst head
      have same := (balanced.cons_inv.map clock).sum_eq
      rw [List.map_map, List.map_map] at same
      have nonempty : rows ≠ [] := by
        intro empty
        rw [empty] at h
        cases h
      have less := List.sum_lt_sum_of_ne_nil nonempty (fun r : ρ => clock (receive r))
        (fun r : ρ => clock (send r)) grows
      exact absurd same (Nat.ne_of_gt less)

/-- A property that every row passes from the tuple it receives to the tuple it sends holds
along a chain that starts with it. -/
theorem Linked.invariant {holds : α → Prop} {rows : List ρ} {first last : α}
    (linked : Linked receive send first rows last)
    (passes : ∀ row ∈ rows, holds (receive row) → holds (send row))
    (start : holds first) : holds last ∧ ∀ row ∈ rows, holds (receive row) := by
  induction rows generalizing first with
  | nil =>
    obtain rfl : first = last := linked
    exact ⟨start, by simp⟩
  | cons row rest ih =>
    obtain ⟨rfl, tail⟩ := linked
    obtain ⟨final, each⟩ := ih tail (fun r hr => passes r (List.mem_cons_of_mem _ hr))
      (passes row List.mem_cons_self start)
    refine ⟨final, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact start
    · exact each r hr

/-- Rows that each perform a step between states represented by their two tuples perform a run
along a chain, one step for each row in the order of the chain. -/
theorem Linked.run {σ : Type} {represents : σ → α → Prop} {step : σ → ρ → σ → Prop}
    {rows : List ρ} {first last : α} (linked : Linked receive send first rows last)
    (steps : ∀ row ∈ rows, ∀ s, represents s (receive row) →
      ∃ t, step s row t ∧ represents t (send row))
    (s : σ) (start : represents s first) :
    ∃ t, Lib.StateMachine.Run step s rows t ∧ represents t last := by
  induction rows generalizing first s with
  | nil =>
    obtain rfl : first = last := linked
    exact ⟨s, .nil s, start⟩
  | cons row rest ih =>
    obtain ⟨rfl, tail⟩ := linked
    obtain ⟨u, stepped, next⟩ := steps row List.mem_cons_self s start
    obtain ⟨t, run, final⟩ := ih tail (fun r hr => steps r (List.mem_cons_of_mem _ hr)) u next
    exact ⟨t, .cons stepped run, final⟩

/-- The rows of a balanced bus with a growing clock are a run from any state represented by the
tuple sent at the boundary to a state represented by the tuple received there. The run has one
step for each row. -/
theorem run (clock : α → ℕ) (receive send : ρ → α) {σ : Type} (represents : σ → α → Prop)
    (step : σ → ρ → σ → Prop) (rows : List ρ) (first last : α)
    (balanced : (first :: rows.map send).Perm (last :: rows.map receive))
    (grows : ∀ row ∈ rows, clock (receive row) < clock (send row))
    (steps : ∀ row ∈ rows, ∀ s, represents s (receive row) →
      ∃ t, step s row t ∧ represents t (send row)) :
    ∃ order, order.Perm rows ∧ Linked receive send first order last ∧
      ∀ s, represents s first → ∃ t, Lib.StateMachine.Run step s order t ∧ represents t last := by
  obtain ⟨order, perm, linked⟩ := ordered clock receive send rows first last balanced grows
  exact ⟨order, perm, linked,
    linked.run (fun row hr => steps row (perm.subset hr))⟩

end Lib.Chain
