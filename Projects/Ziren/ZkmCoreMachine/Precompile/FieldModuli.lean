import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-! The moduli of the base fields of the field tower chips. -/

namespace ZirenDet.Bridge.Precompile

/-- The BN254 base field modulus. -/
def bn254P : ℕ :=
  21888242871839275222246405745257275088696311157297823662689037894645226208583

/-- The BLS12-381 base field modulus. -/
def bls12381P : ℕ :=
  4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787

end ZirenDet.Bridge.Precompile
