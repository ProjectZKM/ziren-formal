module

public import Projects.Ziren.ZkmRecursionCircuit.Model.Opening
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Binding
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Inner
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Stack
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Shard

open Spec.Ziren Spec.Ziren.Jagged zkm_recursion_circuit.jagged zkm_recursion_circuit.shard
namespace Proofs.Ziren.ZkmRecursionCircuit

private theorem msb_eq : decodeEnd = msb := by
  funext xs
  rw [end_eq, msb]
  generalize xs.reverse = bs
  induction bs with
  | nil => rfl
  | cons x xs ih => rw [binary, List.foldr_cons, ih]

public theorem heights_iff (n : Nat) (r : Layout) (small : 2^n + 1 < KoalaBear.fieldSize) :
    heightChecks n r ↔ Heights n r := by
  rw [heightChecks, Heights, padding_cube n _ small]
  simp only [height_iff n _ (by omega)]

private theorem prefix_guard_iff (low : List Base) :
    (∀ x ∈ low.take 24, x * (low.drop 24).reverse.prod = 0) ↔
      ((∀ x ∈ low.take 24, x = 0) ∨ ∃ y ∈ low.drop 24, y = 0) := by
  have key : (low.drop 24).reverse.prod = 0 ↔ ∃ y ∈ low.drop 24, y = 0 := by
    rw [List.prod_reverse, List.prod_eq_zero_iff]
    exact ⟨fun h => ⟨0, h, rfl⟩, fun ⟨y, hy, e⟩ => e ▸ hy⟩
  constructor
  · intro h
    by_cases z : (low.drop 24).reverse.prod = 0
    · exact Or.inr (key.mp z)
    · exact Or.inl fun x hx => (mul_eq_zero.mp (h x hx)).resolve_right z
  · rintro (h | h) x hx
    · rw [h x hx, zero_mul]
    · rw [key.mpr h, mul_zero]

private theorem row_iff (c : Bool) (b : List Base) : bitRow c b ↔ PrefixRow c b := by
  unfold bitRow PrefixRow
  by_cases hl : b.length ≤ 30
  · simp only [hl, ↓reduceIte, digit_cases]
  · simp only [hl, ↓reduceIte, digit_cases, prefix_guard_iff]

/-- The lifted prefix-sum rows: Boolean entries and the 31-bit guard. -/
public theorem rows_iff (chip : Bool) (bs : List (List Base)) :
    bitChecks chip bs ↔ PrefixRows chip bs := by
  unfold bitChecks PrefixRows
  simp only [row_iff]

variable {E : Type} [Field E] (cfg : Config E)
  (groups : List E → List (List E)) (ordered : ∀ xs, (groups xs).flatten = xs)
  (ω : E) (root : IsPrimitiveRoot ω 16)

include ordered root

public theorem opening_iff (o : Opening E) (row : List E) (h : Domain cfg.chip row o) :
    checkOpening cfg groups ω o row ↔ ChecksOpening cfg ω o row := by
  obtain ⟨small, ⟨n, dim, len⟩, reg⟩ := h
  have areas := area_iff o.stack.height 0 o.rounds (msb (o.bits.getLastD []))
  rw [Nat.cast_zero] at areas
  unfold checkOpening ChecksOpening
  rw [binding_iff, stack_eq, rows_iff,
    inner_iff cfg.cast groups ordered cfg.chip ω root dim _ _ _ _ len reg]
  simp only [msb_eq, heights_iff row.length _ small, height_iff row.length _ (by omega), areas]

public theorem shard_opening (rest : Remaining E) (c : OrdinaryChild E) (words : List Base)
    (h : Supported cfg.chip c) :
    checkShard ω (withOpenings rest (checkOpening cfg groups ω)) c words ↔
      Shard.Accepted ω (withOpenings rest (ChecksOpening cfg ω)) c words := by
  rw [shard_eq ω root]
  simp only [Shard.Accepted, withOpenings, opening_iff cfg groups ordered ω root _ _ h]

public theorem opening_children (rest : Remaining E) (n : Fin 249) (k : Digest Base)
    (auth : Admission Base) (cs : List (OrdinaryChild E)) (h : ∀ c ∈ cs, Supported cfg.chip c) :
    Children cfg.hash cfg.compress (checkShard ω (withOpenings rest (checkOpening cfg groups ω)))
      n true k auth cs ↔
    Children cfg.hash cfg.compress (Shard.Accepted ω (withOpenings rest (ChecksOpening cfg ω)))
      n true k auth cs := by
  unfold Children
  exact and_congr_right fun _ => forall_congr' fun c => forall_congr' fun hc =>
    shard_opening cfg groups ordered ω root rest c _ (h c hc)

end Proofs.Ziren.ZkmRecursionCircuit
