import Aeneas

/-! Byte-order specifications over fixed-width words. -/
open Aeneas Aeneas.Std
namespace Spec
noncomputable section

abbrev Bytes := Std.Array Std.U8 32#usize
abbrev Key := Std.Array Std.U32 8#usize

def rangeBytes (startHeight endHeight startTime endTime : Std.U64) : List Std.U8 :=
  (Std.core.num.U64.to_be_bytes startHeight).val ++
  (Std.core.num.U64.to_be_bytes endHeight).val ++
  (Std.core.num.U64.to_be_bytes startTime).val ++
  (Std.core.num.U64.to_be_bytes endTime).val

def chunk (k : Key) (i : Std.Usize) : Std.Array Std.U8 4#usize :=
  Std.core.num.U32.to_be_bytes (k.val[i.val]!)

def keyBytes (k : Key) : List Std.U8 :=
  (chunk k 0#usize).val ++
  (chunk k 1#usize).val ++
  (chunk k 2#usize).val ++
  (chunk k 3#usize).val ++
  (chunk k 4#usize).val ++
  (chunk k 5#usize).val ++
  (chunk k 6#usize).val ++
  (chunk k 7#usize).val

end
end Spec
