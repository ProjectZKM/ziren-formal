import Lib.Memory

/-! Interpret a read using only the initial cells and values **produced** by earlier
operations. The state interpretation can depend on both the address and the read time. -/

namespace Lib.Memory
variable {A V T : Type} [LinearOrder T]

def Describes (xs : List (Access A V T)) (init : List (Cell A V T))
    (a : A) (t : T) (P : V → Prop) : Prop :=
  ((∀ w ∈ xs, w.addr = a → t ≤ w.time) → ∀ c ∈ init, c.addr = a → P c.val) ∧
  (∀ y ∈ xs, y.addr = a → y.time < t →
    (∀ w ∈ xs, w.addr = a → w.time < t → w.time ≤ y.time) → P y.val)

def Supplies (xs : List (Access A V T)) (init : List (Cell A V T)) : Prop :=
  ∀ x ∈ xs, ∀ P : V → Prop, Describes xs init x.addr x.time P → P x.prev

/-- Provenance, including the timestamp of the consumed cell. -/
def Origin (xs : List (Access A (List A) T)) (init : List (Cell A (List A) T))
    (stamp : A → A → T) (m : List A) (P : A → List A → Prop) : Prop :=
  ∃ x ∈ xs, ∃ sh clk, m = sh :: clk :: x.addr :: x.prev ∧
    stamp sh clk = x.prevTime ∧ Describes xs init x.addr x.time (P x.addr)

theorem read_tuple {xs : List (Access A (List A) T)} {init} {stamp : A → A → T}
    {m : List A} {P : A → List A → Prop} (history : Supplies xs init)
    (src : Origin xs init stamp m P) {sh clk a : A} {v : List A}
    (eq : m = sh :: clk :: a :: v) : P a v := by
  obtain ⟨x, hx, _, _, tuple, _, desc⟩ := src
  rw [tuple] at eq
  simp only [List.cons.injEq] at eq
  obtain ⟨-, -, rfl, rfl⟩ := eq
  exact history x hx _ desc

end Lib.Memory
