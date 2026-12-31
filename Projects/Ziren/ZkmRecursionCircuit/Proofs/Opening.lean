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
  rw [binding_iff, stack_eq, inner_iff cfg.cast groups ordered cfg.chip ω root dim _ _ _ _ len reg]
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
