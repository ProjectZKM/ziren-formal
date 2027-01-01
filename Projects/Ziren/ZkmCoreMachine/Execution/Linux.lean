import Projects.Ziren.ZkmCoreMachine.Receivers.Linux
import Lib.ReadView

namespace ZirenDet.Receivers
open Lib.Memory
open ZirenDet.Bridge.Alu (Encodes)

theorem linux_reads {xs : List (Access F (List F) ℕ)} {init : List (Cell F (List F) ℕ)}
    {r : ℕ → Isa.W} {w : LinuxRow} (history : Supplies xs init)
    (src : ∀ m ∈ active (linuxSends w),
      Origin xs init (fun sh clk => sh.val * 2130706433 + clk.val) m.2 (fun a v =>
        ∀ n ∈ [6, 7, 34, 35], a = ((n : ℕ) : F) → Encodes v (r n))) :
    Registers r w := by
  intro m hm sh t a v eq
  exact read_tuple history (src m hm) eq

#print axioms ZirenDet.Receivers.linux_reads
end ZirenDet.Receivers
