-- Generated from pinned Ziren Rust syntax by Alu/check.py.
import ZirenDet.Chips.AluAIR

namespace ZirenDet.Bridge.Alu

def bitwiseOpcode (w : Chips.Bitwise.top.W) : F :=
  ((((w.v4 * 17) + (w.v5 * 16)) + (w.v6 * 15)) + (w.v3 * 18))

def ltOpcode (w : Chips.Lt.top.W) : F :=
  ((w.v2 * 13) + (w.v3 * 14))

/-- Byte sends of a real comparison row. -/
def ltSends (b_masked op_b_3 c_masked op_c_3 sltu b_comp_byte c_comp_byte : Nat) : List Ziren.Lookup.Message :=
  [⟨0, b_masked, 0, op_b_3, 127⟩, ⟨0, c_masked, 0, op_c_3, 127⟩, ⟨6, sltu, 0, b_comp_byte, c_comp_byte⟩]

def sllOpcode (is_real : F) : F := (is_real * 9)

/-- Range sends of a real shift row. -/
def sllSends (bit_shift_result bit_shift_result_carry : Vector Nat 4) : List Ziren.Lookup.Message :=
  Ziren.Lookup.wordMessages bit_shift_result ++ Ziren.Lookup.wordMessages bit_shift_result_carry

/-- Weights of `Word::reduce`, first limb first. -/
def weights : List Nat := [1, 256, 65536, 16777216]

end ZirenDet.Bridge.Alu
