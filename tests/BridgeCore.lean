import Lib.Bridge

open Lib.Bridge

namespace BridgeTests

inductive Kind where
  | authorize | deliver | refund
  deriving DecidableEq

abbrev Event := Nat × Kind
def isKind (kind : Kind) (key : Nat) (event : Event) : Bool :=
  event.1 == key && event.2 == kind

def done := finalizes (isKind .deliver) (isKind .refund)

example : ¬ Once done [(7, .deliver), (7, .deliver)] :=
  fun single => (by decide : ¬ ([(7, .deliver), (7, .deliver)].countP (done 7) ≤ 1)) (single 7)

example : ¬ Once done [(7, .refund), (7, .deliver)] :=
  fun single => (by decide : ¬ ([(7, .refund), (7, .deliver)].countP (done 7) ≤ 1)) (single 7)

example : ¬ Backed (isKind .authorize) done [(7, .deliver), (8, .authorize)] := by
  intro backed
  have h := backed 7
  contradiction

-- Final counts can agree even when the oldest entry was an unauthorized payout.
example : Backed (isKind .authorize) done [(7, .authorize), (7, .deliver)] ∧
    ¬ Backed (isKind .authorize) done [(7, .deliver)] := by
  constructor
  · intro k
    by_cases h : k = 7 <;> simp [done, finalizes, isKind, h, Ne.symm]
  · exact fun h => (by decide : ¬ ([(7, .deliver)].countP (done 7) ≤
      [(7, .deliver)].countP (isKind .authorize 7))) (h 7)

example : volume done (fun k => k * 3) [(8, .refund), (7, .deliver)] [7, 8] = 45 := by decide

example : ¬ Preserves (fun x : Nat => x) id (fun x y => y = x + 1) :=
  fun same => (by decide : (7 : Nat) ≠ 8) (same 7 8 rfl)

end BridgeTests

#print axioms Lib.Bridge.compose
#print axioms Lib.Bridge.once_of_backed
#print axioms Lib.Bridge.exclusive
#print axioms Lib.Bridge.volume_le
#print axioms Lib.Bridge.incompatible
#print axioms Lib.Bridge.split_count
#print axioms Lib.Bridge.delivered_and_refunded_le
#print axioms Lib.Bridge.prior_authorization
#print axioms Lib.Bridge.observed_once
