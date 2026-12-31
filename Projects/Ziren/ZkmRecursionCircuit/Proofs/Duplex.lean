module

public import Projects.Ziren.ZkmRecursionCircuit.Model.Duplex

open Spec.Ziren zkm_recursion_circuit.challenger
namespace Proofs.Ziren.ZkmRecursionCircuit

variable {F : Type} [Field F] (π : Permute F)

/-- The circuit stores outputs in pop order. -/
@[expose] public def stack (s : Duplex F) : Duplex F := { s with ready := s.ready.reverse }

private theorem prepare_eq (s : Duplex F) (h : s.pending.length ≤ 8) :
    prepare (stack s) = absorb s := by
  funext i
  by_cases empty : s.pending = []
  · simp [stack, prepare, absorb, empty]
  have pos := List.length_pos_iff.mpr empty
  have ne : s.pending.isEmpty = false := by simp [empty]
  simp only [stack, prepare, absorb, ne, Bool.false_eq_true, ↓reduceIte, pos, true_and, add_zero]
  by_cases read : i.val < s.pending.length
  · simp [read, show i.val < 8 by omega]
  · simp [read]

private theorem flush_eq (s : Duplex F) (h : s.pending.length ≤ 8) :
    duplexing π (stack s) = stack (refresh π s) := by
  unfold duplexing
  rw [prepare_eq s h]
  simp [stack, refresh]

private theorem step_eq (s : Duplex F) (req : Request F) (h : s.pending.length < 8) :
    circuitStep π (stack s) req =
      (stack (hostStep π s req).1, (hostStep π s req).2) := by
  cases req with
  | observe x =>
    let t : Duplex F := ⟨s.lanes, s.pending ++ [x], []⟩
    have hz : t.pending.length ≤ 8 := by simp [t]; omega
    by_cases full : t.pending.length = 8
    · change ((if t.pending.length = 8 then duplexing π (stack t) else stack t), none) =
        (stack (if t.pending.length = 8 then refresh π t else t), none)
      simp [full, flush_eq π t hz]
    · simp [t] at full
      simp [circuitStep, hostStep, stack, full]
  | sample =>
    have he : (stack s).pending.isEmpty = s.pending.isEmpty := rfl
    have hr : (stack s).ready.isEmpty = s.ready.isEmpty := by simp [stack]
    simp only [circuitStep, hostStep, he, hr, flush_eq π s h.le]
    split <;> simp [stack]

private theorem room (s : Duplex F) (req : Request F) (h : s.pending.length < 8) :
    (hostStep π s req).1.pending.length < 8 := by
  cases req <;> simp only [hostStep] <;> split <;> simp [refresh] at * <;> omega

public theorem duplex_eq (s : Duplex F) (reqs : List (Request F)) (h : s.pending.length < 8) :
    runDuplex (circuitStep π) (stack s) reqs =
      (stack (runDuplex (hostStep π) s reqs).1, (runDuplex (hostStep π) s reqs).2) := by
  induction reqs generalizing s with
  | nil => rfl
  | cons req reqs ih =>
    simp only [runDuplex, step_eq π s req h, ih _ (room π s req h)]

/-- A duplex that starts below capacity stays below capacity. -/
public theorem run_room (s : Duplex F) (reqs : List (Request F)) (h : s.pending.length < 8) :
    (runDuplex (hostStep π) s reqs).1.pending.length < 8 := by
  induction reqs generalizing s with
  | nil => exact h
  | cons req reqs ih => exact ih _ (room π s req h)

private theorem can_sample (s : Duplex F) : (hostStep π s .sample).2 ≠ none := by
  simp only [hostStep]
  split
  · simp [refresh]
  · next h => simp at h; simp [h.2]

public theorem output_count (s : Duplex F) (reqs : List (Request F)) :
    (runDuplex (hostStep π) s reqs).2.length =
      (reqs.filter fun req => match req with | .sample => true | _ => false).length := by
  induction reqs generalizing s with
  | nil => rfl
  | cons req reqs ih =>
    simp only [runDuplex, List.length_append, ih]
    cases req with
    | observe x => simp [hostStep]
    | sample =>
      obtain ⟨x, eq⟩ := Option.ne_none_iff_exists'.mp (can_sample π s)
      simp [eq, Nat.add_comm]

end Proofs.Ziren.ZkmRecursionCircuit
