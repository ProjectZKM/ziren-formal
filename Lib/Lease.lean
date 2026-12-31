import Lib.StateMachine

/-! A release requires evidence for the same reservation identity. -/
namespace Lib.Lease
open StateMachine

variable {S E K : Type} {step : S → E → S → Prop} {s t : S} {events : List E}

/-- Once held, a reservation can disappear only after a confirming event.
The condition applies to every adjacent pair, including restart and replay. -/
theorem release_witness (held : S → K → Prop) (confirms : E → K → Prop)
    (release : ∀ a e b k, step a e b → held a k → ¬held b k → confirms e k)
    (run : Run step s events t) (k : K) (start : held s k) (finish : ¬held t k) :
    ∃ e ∈ events, confirms e k := by
  induction run with
  | nil => exact (finish start).elim
  | @cons a e b tail t move _ ih =>
    by_cases h : held b k
    · obtain ⟨e', mem, ok⟩ := ih h finish
      exact ⟨e', List.mem_cons_of_mem e mem, ok⟩
    · exact ⟨e, by simp, release a e b k move start h⟩

end Lib.Lease
