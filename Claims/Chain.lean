import Lib.Chain

namespace Formal

theorem bus_order {α ρ : Type} (clock : α → ℕ) (receive send : ρ → α) (rows : List ρ)
    (first last : α) (balanced : (first :: rows.map send).Perm (last :: rows.map receive))
    (grows : ∀ row ∈ rows, clock (receive row) < clock (send row)) :
    ∃ order, order.Perm rows ∧ Lib.Chain.Linked receive send first order last :=
  Lib.Chain.ordered clock receive send rows first last balanced grows

theorem bus_run {α ρ σ : Type} (clock : α → ℕ) (receive send : ρ → α)
    (represents : σ → α → Prop) (step : σ → ρ → σ → Prop) (rows : List ρ) (first last : α)
    (balanced : (first :: rows.map send).Perm (last :: rows.map receive))
    (grows : ∀ row ∈ rows, clock (receive row) < clock (send row))
    (steps : ∀ row ∈ rows, ∀ s, represents s (receive row) →
      ∃ t, step s row t ∧ represents t (send row)) :
    ∃ order, order.Perm rows ∧ Lib.Chain.Linked receive send first order last ∧
      ∀ s, represents s first →
        ∃ t, Lib.StateMachine.Run step s order t ∧ represents t last :=
  Lib.Chain.run clock receive send represents step rows first last balanced grows steps

end Formal
