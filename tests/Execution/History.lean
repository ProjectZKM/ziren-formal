import Claims.Memory
import Lib.ReadView

open Lib.Memory
namespace Formal

theorem supplies_reads {A V T : Type} [LinearOrder T]
    {xs : List (Access A V T)} {init final} (h : Consistent xs init final) :
    Supplies xs init := by
  intro x hx P desc
  rcases h.read x hx with ⟨_, first⟩ | ⟨y, hy, eq, earlier, latest⟩
  · exact desc.1 first _ (memory_initial h hx first) rfl
  · have addr : y.addr = x.addr := congrArg Cell.addr eq
    rw [(memory_read h hx hy addr earlier latest).1]
    exact desc.2 y hy addr earlier latest

#print axioms Formal.supplies_reads
#print axioms Lib.Memory.read_tuple
end Formal
