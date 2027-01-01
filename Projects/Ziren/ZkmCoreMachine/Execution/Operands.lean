import Projects.Ziren.ZkmCoreMachine.Step.Memory
import Lib.ReadView

namespace ZirenDet.Step
open Lib.Memory
open ZirenDet.Bridge.Alu (Encodes)
variable {xs : List (Access F (List F) ℕ)} {init : List (Cell F (List F) ℕ)}
  {s : Isa.State} {m : F × List F}

def busTime (sh clk : F) : ℕ := sh.val * 2130706433 + clk.val

theorem register_reads (history : Supplies xs init)
    (src : m.1 = 1 → Origin xs init busTime m.2 (fun a v =>
      ∀ n : ℕ, n < 34 → a = (n : F) → Encodes v (register s n))) :
    Holds s m := by
  intro active sh t a v eq
  exact read_tuple history (src active) eq

theorem word_reads (history : Supplies xs init)
    (src : m.1 = 1 → Origin xs init busTime m.2 (fun a v =>
      ∀ A : Isa.W, A.toNat % 4 = 0 → 35 < A.toNat → A.toNat < 2130706432 →
        a = (A.toNat : F) → Encodes v (s.mem.readWord A))) :
    Stores s m := by
  intro active sh t a v eq
  exact stores_of_last (s := s) (sh := sh) (t := t) (a := a)
    (prior := v) rfl (read_tuple history (src active) eq) rfl sh t a v rfl

#print axioms ZirenDet.Step.register_reads
#print axioms ZirenDet.Step.word_reads
end ZirenDet.Step
