import Agreement.AddSub
import Projects.Ziren.ZkmCoreMachine.AddSub.AddSub

/-! The result of an ADD row, from the constraints and lookups that the verifiers evaluate. -/
namespace Ziren.Agreement.AddSub.AddSub_is_add
open ZirenDet
open ZirenDet.Bridge.AddSub (toWord)

/-- A row of AddSub with `is_add` set and a destination other than register zero satisfies the
exported chip only if the written word is the wrapping sum of the two words it reads. -/
theorem add_row {p m v : Nat → F} (h : Row InByteTable chip p m v)
    (h_is_add : m 4 = 1) (h_is_sub : m 5 = 0) (h_op_a_0 : m 12 = 0) :
    toWord [m 17, m 18, m 19, m 20] =
      Isa.alu ZirenDet.Isa.Opc.ADD (toWord [m 22, m 23, m 24, m 25])
        (toWord [m 27, m 28, m 29, m 30]) := by
  have column : ∀ i < 32, relation.values p m v i = m i := fun i hi => Relation.column checked hi
  have result := ZirenDet.Bridge.AddSub.add_computes_alu (witness p m v)
    (link h h_is_add h_is_sub) ((column 12 (by decide)).trans h_op_a_0)
  simp only [ZirenDet.Chips.AddSub.AddSub_is_add.out_mem_write_2_val,
    ZirenDet.Chips.AddSub.AddSub_is_add.in_mem_read_0_val,
    ZirenDet.Chips.AddSub.AddSub_is_add.in_mem_read_1_val, witness, row] at result
  simpa only [column 17 (by decide), column 18 (by decide), column 19 (by decide),
    column 20 (by decide), column 22 (by decide), column 23 (by decide), column 24 (by decide),
    column 25 (by decide), column 27 (by decide), column 28 (by decide), column 29 (by decide),
    column 30 (by decide)] using result

end Ziren.Agreement.AddSub.AddSub_is_add

#print axioms Ziren.Agreement.AddSub.AddSub_is_add.add_row
