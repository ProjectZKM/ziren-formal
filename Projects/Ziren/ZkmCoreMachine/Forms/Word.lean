import ZirenDet.Spec.Field

/-! Word columns of the readable forms. -/

namespace ZirenDet.Forms

/-- The four limbs of a word column, least significant first. -/
abbrev limbs (word : Fin 4 → F) : List F := [word 0, word 1, word 2, word 3]

end ZirenDet.Forms
