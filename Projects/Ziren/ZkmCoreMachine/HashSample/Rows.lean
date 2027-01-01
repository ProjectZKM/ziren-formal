import Projects.Ziren.ZkmCoreMachine.Hash.Order
import Projects.Ziren.ZkmCoreMachine.Hash.SpongeCall
import Projects.Ziren.ZkmCoreMachine.HashSample.Generated

/-! Rows that the pinned executor and chips generate for one program, and decisions of the
premises of the call theorems on them. -/
namespace Ziren.Hash
open Spec.Ziren.Core
open Lib.Memory

/-- The row whose column `i` is digit `i` in base `2 ^ 32`. -/
def digits (n : Nat) : Row := fun i => ((n >>> (32 * i) % 2 ^ 32 : Nat) : Base)

def sampleRows : Chip → List Nat
  | .shaExtend => Sample.shaExtend
  | .shaExtendControl => Sample.shaExtendControl
  | .shaCompress => Sample.shaCompress
  | .shaCompressControl => Sample.shaCompressControl
  | .keccakSponge => Sample.keccakSponge
  | .keccakSpongeControl => Sample.keccakSpongeControl

def sample : Shard := ⟨0, fun c => (sampleRows c).map digits⟩

/-- A decision of `ByteRow`. -/
def byteRow (l : List Base) : Bool :=
  match l with
  | [op, a1, _, b, c] =>
    let x := b.val; let y := c.val
    (decide (x < 256) && decide (y < 256) && match op.val with
      | 0 => decide (l = message 0 (x &&& y) 0 x y)
      | 2 => decide (l = message 2 (x ^^^ y) 0 x y)
      | 4 => decide (l = message 4 0 0 x y)
      | 5 => decide (l = message 5 (x / 2 ^ (y % 8)) (x % 2 ^ (y % 8)) x y)
      | 6 => decide (l = message 6 (if x < y then 1 else 0) 0 x y)
      | _ => false) ||
    decide (a1.val < 65536 ∧ l = message 8 (a1.val / 256 * 256 + a1.val % 256) 0 0 0) ||
    decide (x ≤ 10 ∧ a1.val < 2 ^ x ∧ l = message 10 a1.val 0 x 0)
  | _ => false

theorem byteRow_sound {l : List Base} (h : byteRow l = true) : ByteRow l := by
  unfold byteRow at h
  split at h
  · rename_i op a1 a2 b c
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (⟨⟨hb, hc⟩, h⟩ | ⟨ha, h⟩) | ⟨hx, ha, h⟩
    · refine Or.inl ⟨b.val, c.val, hb, hc, ?_⟩
      split at h
      · exact Or.inl (of_decide_eq_true h)
      · exact Or.inr (Or.inr (Or.inl (of_decide_eq_true h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (of_decide_eq_true h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (of_decide_eq_true h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (of_decide_eq_true h)))))))
      · exact absurd h (by simp)
    · exact Or.inl ⟨a1.val / 256, a1.val % 256, by omega, by omega,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))⟩
    · exact Or.inr ⟨b.val, a1.val, hx, ha, h⟩
  · exact absurd h (by simp)

/-- The constraints and the byte lookups of one row. -/
def rowValid (c : Chip) (m : Row) : Bool :=
  (c.constraints 0 m).all (fun x => decide (x = 0)) &&
    (c.sends m).all fun l => !decide (l.bus = .byte) || decide (l.mult = 0) || byteRow l.values

def tableValid (c : Chip) : Bool := (sampleRows c).all fun n => rowValid c (digits n)

end Ziren.Hash
