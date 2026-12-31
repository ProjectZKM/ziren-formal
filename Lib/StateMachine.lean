/-! Finite traces of a labelled transition relation. -/
namespace Lib.StateMachine

variable {S E : Type} {step : S → E → S → Prop} {s t : S} {events : List E}

inductive Run (step : S → E → S → Prop) : S → List E → S → Prop where
  | nil (s : S) : Run step s [] s
  | cons {s : S} {e : E} {u : S} {tail : List E} {t : S} : step s e u → Run step u tail t → Run step s (e :: tail) t

theorem Run.append (first : Run step s events t) {u suffix}
    (second : Run step t suffix u) : Run step s (events ++ suffix) u := by
  induction first with
  | nil => exact second
  | cons h _ ih => exact .cons h (ih second)

theorem Run.invariant (run : Run step s events t) {P : S → Prop}
    (initial : P s) (closed : ∀ a e b, P a → step a e b → P b) : P t := by
  induction run with
  | nil => exact initial
  | cons h _ ih => exact ih (closed _ _ _ initial h)

/-- Simulation also transports traces across changes of representation. -/
theorem Run.map (run : Run step s events t) {T F : Type} {next : T → F → T → Prop}
    (state : S → T) (event : E → F)
    (sim : ∀ a e b, step a e b → next (state a) (event e) (state b)) :
    Run next (state s) (events.map event) (state t) := by
  induction run with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (sim _ _ _ h) ih

end Lib.StateMachine
