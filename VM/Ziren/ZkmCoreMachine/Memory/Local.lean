import ZirenDet.Chips.MemoryAIR

namespace ZirenDet.Bridge.Memory

open Chips.MemoryLocal.MemoryLocal

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- Both directions of the memory bridge preserve all four gated seven-element tuples. -/
theorem local_bus (w : W) (hw : constraints w) :
    out_global_send w =
      in_mem_final_0 w ++ in_mem_final_1 w ++ in_mem_final_2 w ++ in_mem_final_3 w ∧
    in_global_recv w =
      out_mem_initial_0 w ++ out_mem_initial_1 w ++ out_mem_initial_2 w ++ out_mem_initial_3 w := by
  simp only [constraints, constraints_0, constraints_1, constraints_2, constraints_3,
    sub_eq_zero] at hw
  simp only [out_global_send, in_global_recv, in_mem_final_0, in_mem_final_1, in_mem_final_2,
    in_mem_final_3, out_mem_initial_0, out_mem_initial_1, out_mem_initial_2, out_mem_initial_3,
    List.cons_append, List.nil_append, List.cons.injEq]
  grind only

end ZirenDet.Bridge.Memory
