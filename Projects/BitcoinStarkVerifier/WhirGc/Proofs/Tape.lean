import Projects.BitcoinStarkVerifier.WhirGc.Generated.Tape
import Projects.BitcoinStarkVerifier.WhirGc.Proofs

/-! Soundness of the extracted operand checks and propagation of the
canonicality flag along a live KoalaBear fragment. -/
open Aeneas Aeneas.Std CoreModels
open Plonky3Lean.Spec.KoalaBear
open whir_gc.binary_tape
open BitcoinTape Spec
open Proofs.BitcoinStarkVerifier.WhirGc (operation tape_correct)

namespace Proofs.BitcoinStarkVerifier.WhirGc.Tape

/-- Required checks for each source of wires. -/
private def obligations (hi lo : Guard) : Shape → List Guard
  | .literal | .prior => []
  | .full => [hi, lo]
  | .narrow => [lo]

private theorem layout (op : KbOp) (x y : Shape) :
    dispatch op x y =
      ⟨obligations .highL .lowL x ++ obligations .highR .lowR y, op, true⟩ := by
  cases op <;> cases x <;> cases y <;> rfl

private theorem fits {n : Nat} (h : n < KoalaBear.fieldSize) : n < 2^31 :=
  lt_trans h (by decide)

private theorem operand (test : Guard → Prop) (c : Cell) (hi lo : Guard)
    (vh : test hi ↔ c.value.val < 2^31)
    (vl : test lo ↔ c.value.val % 2^31 < KoalaBear.fieldSize)
    (hc : c.Valid) :
    (∀ check ∈ obligations hi lo c.shape, test check) ↔ c.value.val < KoalaBear.fieldSize := by
  rcases c with ⟨shape, v⟩
  cases shape <;> simp only [Cell.Valid] at hc <;>
    simp only [obligations, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true, vh, vl, hc, iff_self]
  · constructor
    · rintro ⟨h, h'⟩
      rwa [Nat.mod_eq_of_lt h] at h'
    · intro h
      exact ⟨fits h, by rwa [Nat.mod_eq_of_lt (fits h)]⟩
  · rw [Nat.mod_eq_of_lt hc]

theorem guards_iff (op : KbOp) (x y : Cell) (hx : x.Valid) (hy : y.Valid) :
    (dispatch op x.shape y.shape).Accepts x y ↔
      x.value.val < KoalaBear.fieldSize ∧ y.value.val < KoalaBear.fieldSize := by
  rw [layout]
  simp only [Rule.Accepts, List.forall_mem_append]
  exact and_congr (operand _ x .highL .lowL Iff.rfl Iff.rfl hx)
    (operand _ y .highR .lowR Iff.rfl Iff.rfl hy)

def Valid (s : List Cell) : Prop := ∀ c ∈ s, c.Valid

private theorem read_valid {s : List Cell} {o : Operand} {c : Cell}
    (hs : Valid s) (hr : Reads s o c) : c.Valid := by
  cases hr with
  | literal h => exact h
  | var h => exact hs _ (List.mem_of_getElem? h)

def Sound (e : Event) : Prop :=
  e.x.value.val < KoalaBear.fieldSize ∧ e.y.value.val < KoalaBear.fieldSize ∧
  e.out.shape = .prior ∧ e.out.value.val < KoalaBear.fieldSize ∧
  e.op.apply e.x.value e.y.value = .ok e.out.value ∧
  (e.out.value.val : KoalaBear.Field) =
    fieldOp (operation e.op) e.x.value.val e.y.value.val

private theorem step_sound {g : Gates} {s : List Cell} {e : Event}
    (hg : Implements g) (hs : Valid s) (h : Step dispatch g s e) : Sound e := by
  obtain ⟨hx, hy, checks, flag, out⟩ := h
  obtain ⟨a, b⟩ := (guards_iff e.op e.x e.y (read_valid hs hx) (read_valid hs hy)).mp checks
  obtain ⟨z, hz, bound, correct⟩ := Plonky3Lean.Lib.spec_imp_exists
    (tape_correct e.op e.x.value e.y.value a b)
  rw [layout] at flag out
  simp only [Nat.mod_eq_of_lt (fits a), Nat.mod_eq_of_lt (fits b), hg _ _ _ z a b hz] at out
  exact ⟨a, b, flag, by rwa [out], by rwa [out], by rwa [out]⟩

theorem run_sound {g : Gates} {s t : List Cell} {es : List Event}
    (hg : Implements g) (hs : Valid s) (h : Run dispatch g s es t) :
    Valid t ∧ t = s ++ es.map Event.out ∧ ∀ e ∈ es, Sound e := by
  induction h with
  | nil => exact ⟨hs, by simp, by simp⟩
  | @cons s e es t head _ ih =>
    have he := step_sound hg hs head
    have valid : e.out.Valid := by
      rw [Cell.Valid, he.2.2.1]
      exact he.2.2.2.1
    have hs' : Valid (s ++ [e.out]) := by
      intro c hc
      rcases List.mem_append.mp hc with hu | hu
      · exact hs c hu
      · exact List.mem_singleton.mp hu ▸ valid
    obtain ⟨ht, eq, sound⟩ := ih hs'
    exact ⟨ht, by simp [eq], by rw [List.forall_mem_cons]; exact ⟨he, sound⟩⟩

end Proofs.BitcoinStarkVerifier.WhirGc.Tape
