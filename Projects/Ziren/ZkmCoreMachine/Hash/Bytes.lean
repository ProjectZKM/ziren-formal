import Lib.Sha256
import Projects.Ziren.ZkmCoreMachine.Poseidon2.Spec
import Projects.Ziren.ZkmRecursionCore.Spec.Machine

/-! The byte table and the word operations of the hash chips.

`ByteRow` is a reviewed hand model of the rows of the pinned
[byte table](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/core/machine/src/bytes/mod.rs#L45-L107)
and range table. The [check](check.py) pins the source text. -/
namespace Ziren.Hash
open Spec.Ziren.Core
open BitVM.Circuits.Sha256 (rotr)

/-- The base field of the machine. -/
abbrev Base := Spec.Ziren.Machine.Base

/-- A Byte message of five small integers. -/
def message (op a1 a2 b c : Nat) : List Base := [(op : Base), (a1 : Base), (a2 : Base), (b : Base), (c : Base)]

/-- A message that the byte table or the range table receives. -/
def ByteRow (l : List Base) : Prop :=
  (∃ b c : Nat, b < 256 ∧ c < 256 ∧
    (l = message 0 (b &&& c) 0 b c ∨ l = message 1 (b ||| c) 0 b c ∨
      l = message 2 (b ^^^ c) 0 b c ∨ l = message 3 (b * 2 ^ (c % 8) % 256) 0 b c ∨
      l = message 4 0 0 b c ∨ l = message 5 (b / 2 ^ (c % 8)) (b % 2 ^ (c % 8)) b c ∨
      l = message 6 (if b < c then 1 else 0) 0 b c ∨ l = message 7 (b / 128) 0 b 0 ∨
      l = message 8 (b * 256 + c) 0 0 0 ∨ l = message 9 (255 - (b ||| c)) 0 b c)) ∨
  ∃ n v : Nat, n ≤ 10 ∧ v < 2 ^ n ∧ l = message 10 v 0 n 0

theorem val_cast {n : Nat} (h : n < 2130706433) : ((n : Base)).val = n := ZMod.val_natCast_of_lt h

theorem cast_val (x : Base) : ((x.val : Nat) : Base) = x := ZMod.natCast_zmod_val x

/-- An equation of small integers that holds in the field holds. -/
theorem cast_eq {x y : Nat} (hx : x < 2130706433) (hy : y < 2130706433) (h : (x : Base) = y) : x = y := by
  rw [← val_cast hx, ← val_cast hy, h]

set_option hygiene false in
/-- The rows of the table whose opcode is that of the message `h`. -/
macro "byte_cases" : tactic => `(tactic| (
  rcases h with ⟨b, c, hb, hc, h | h | h | h | h | h | h | h | h | h⟩ | ⟨n, v, hn, hv, h⟩ <;>
    simp only [message, List.cons.injEq, and_true] at h <;>
    first
    | exact absurd h.1 (by decide)
    | skip))

theorem byte_and {v a b : Base} (h : ByteRow [0, v, 0, a, b]) :
    a.val < 256 ∧ b.val < 256 ∧ v.val = a.val &&& b.val := by
  byte_cases
  obtain ⟨-, rfl, -, rfl, rfl⟩ := h
  have : b &&& c ≤ b := Nat.and_le_left
  rw [val_cast (by omega), val_cast (by omega), val_cast (by omega)]
  exact ⟨hb, hc, rfl⟩

theorem byte_xor {v a b : Base} (h : ByteRow [2, v, 0, a, b]) :
    a.val < 256 ∧ b.val < 256 ∧ v.val = a.val ^^^ b.val := by
  byte_cases
  obtain ⟨-, rfl, -, rfl, rfl⟩ := h
  have : b ^^^ c < 2 ^ 8 := Nat.xor_lt_two_pow hb hc
  rw [val_cast (by omega), val_cast (by omega), val_cast (by omega)]
  exact ⟨hb, hc, rfl⟩

theorem byte_pair {a b : Base} (h : ByteRow [4, 0, 0, a, b]) : a.val < 256 ∧ b.val < 256 := by
  byte_cases
  obtain ⟨-, -, -, rfl, rfl⟩ := h
  rw [val_cast (by omega), val_cast (by omega)]
  exact ⟨hb, hc⟩

theorem byte_shift {s r a : Base} {k : Nat} (small : k < 8) (h : ByteRow [5, s, r, a, k]) :
    a.val < 256 ∧ s.val = a.val / 2 ^ k ∧ r.val = a.val % 2 ^ k := by
  byte_cases
  obtain ⟨-, rfl, rfl, rfl, e⟩ := h
  have e := cast_eq (by omega) (by omega) e
  have : b / 2 ^ (c % 8) ≤ b := Nat.div_le_self _ _
  have : b % 2 ^ (c % 8) ≤ b := Nat.mod_le _ _
  rw [val_cast (by omega), val_cast (by omega), val_cast (by omega), e, Nat.mod_eq_of_lt (e ▸ small)]
  exact ⟨hb, rfl, rfl⟩

theorem byte_less {a b : Base} (h : ByteRow [6, 1, 0, a, b]) : a.val < b.val := by
  byte_cases
  obtain ⟨-, e, -, rfl, rfl⟩ := h
  rw [val_cast (by omega), val_cast (by omega)]
  by_contra no
  simp only [no, ite_false] at e
  exact absurd e (by decide)

theorem byte_half {a : Base} (h : ByteRow [8, a, 0, 0, 0]) : a.val < 65536 := by
  byte_cases
  obtain ⟨-, rfl, -⟩ := h
  rw [val_cast (by omega)]
  omega

theorem byte_range {a : Base} {w : Nat} (small : w ≤ 10) (h : ByteRow [10, a, 0, w, 0]) :
    a.val < 2 ^ w := by
  byte_cases
  obtain ⟨-, rfl, -, e, -⟩ := h
  have e := cast_eq (by omega) (by omega) e
  have : 2 ^ n ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) hn
  rw [val_cast (by omega), e]
  exact hv

end Ziren.Hash
