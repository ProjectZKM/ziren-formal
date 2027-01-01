import Projects.Ziren.ZkmCoreMachine.Memory.Bus
import Lib.ReadView

namespace ZirenDet.Bridge.Memory
open Lib.Memory

theorem sent_origin {xs : List Touch} {init : List Entry} {x : Touch}
    {P : F → List F → Prop} (hx : x ∈ xs)
    (view : Describes (xs.map access) (init.map cell) x.addr (stamp x.shard x.clk) (P x.addr)) :
    Origin (xs.map access) (init.map cell) stamp x.sent P :=
  ⟨access x, List.mem_map_of_mem hx, x.prevShard, x.prevClk, rfl, rfl, view⟩

#print axioms ZirenDet.Bridge.Memory.sent_origin

theorem supplies_reads {xs : List Touch} {init final : List Entry} (h : Checked xs init final) :
    Supplies (xs.map access) (init.map cell) := by
  intro a ha P desc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  rcases (consistent h).read _ (List.mem_map_of_mem hx) with
    ⟨_, first⟩ | ⟨b, hb, eq, before, latest⟩
  · have found := first_read h hx (fun w hw addr lt =>
      (not_lt.mpr (first (access w) (List.mem_map_of_mem hw) addr))
        ((later_iff _ _ _ _).mp lt))
    exact desc.1 first _ (List.mem_map_of_mem (f := cell) found) rfl
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    have addr : y.addr = x.addr := congrArg Cell.addr eq
    have same := last_write h hx hy addr ((later_iff _ _ _ _).mpr before)
      (fun w hw e lt gt => (not_lt.mpr (latest (access w) (List.mem_map_of_mem hw) e
        ((later_iff _ _ _ _).mp lt))) ((later_iff _ _ _ _).mp gt))
    change P x.prior
    rw [same.2.2]
    exact desc.2 (access y) (List.mem_map_of_mem hy) addr before latest

#print axioms ZirenDet.Bridge.Memory.supplies_reads
end ZirenDet.Bridge.Memory
