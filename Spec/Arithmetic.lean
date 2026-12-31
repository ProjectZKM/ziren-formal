import Plonky3Lean.Spec.KoalaBear

/-! Arithmetic on field elements, independent of the tape instruction encoding. -/
namespace Spec

inductive FieldOp where
  | Add | Sub | Mul

noncomputable def fieldOp (op : FieldOp) (x y : KoalaBear.Field) : KoalaBear.Field :=
  match op with
  | .Add => x + y
  | .Sub => x - y
  | .Mul => x * y

end Spec
