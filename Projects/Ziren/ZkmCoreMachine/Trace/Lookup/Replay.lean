import Projects.Ziren.ZkmCoreMachine.Lookup.Proofs

/-! Replay active Byte-bus groups using the extracted table definitions.
The capture adapter supplies one program/shard/message group at a time. -/
namespace Ziren.Trace.Lookup
open Ziren.Lookup

def op : Nat → Option ByteOp
  | 0 => some .AND
  | 1 => some .OR
  | 2 => some .XOR
  | 3 => some .SLL
  | 4 => some .U8Range
  | 5 => some .ShrCarry
  | 6 => some .LTU
  | 7 => some .MSB
  | 8 => some .U16Range
  | 9 => some .NOR
  | _ => none

def occurs (m : Message) (table row : Nat) : Bool :=
  match op m.tag with
  | some k =>
    table == 0 && row < 65536 &&
      m == byte (.ofNat 8 (row / 256)) (.ofNat 8 (row % 256)) k
  | none =>
    table == 1 && m == rangeRow m.a1 m.b && m.b ≤ maxBits && m.a1 < 2^m.b &&
      (row == slot m.a1 m.b || (row == 0 && m.a1 == 0 && m.b == 0))

/-- Find one representative for membership. MSB ignores the lower byte.
Range has two locations for the tuple with width and value both zero. -/
def member (m : Message) : Bool :=
  if m.tag == 10 then m.b ≤ maxBits && occurs m 1 (slot m.a1 m.b)
  else occurs m 0 (if m.tag == 8 then m.a1 else 256 * m.b + m.c)

def counts (sent received : Nat) : Bool :=
  sent > 0 && sent < 2130706433 && sent == received

theorem occurs_sound {m : Message} {table row : Nat} (ok : occurs m table row = true) :
    InTable m := by
  unfold occurs at ok
  split at ok
  · simp only [Bool.and_eq_true, beq_iff_eq] at ok
    exact Or.inl ⟨_, _, _, ok.2⟩
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    exact Or.inr ⟨_, _, ok.1.1.2, ok.1.2, ok.1.1.1.2⟩

theorem accepted {m : Message} {table row sent received : Nat}
    (ok : (occurs m table row && counts sent received) = true) :
    InTable m ∧ 0 < sent ∧ sent = received ∧ received < 2130706433 := by
  obtain ⟨present, balance⟩ := Bool.and_eq_true_iff.mp ok
  simp only [counts, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at balance
  obtain ⟨⟨pos, bound⟩, eq⟩ := balance
  exact ⟨occurs_sound present, pos, eq, eq ▸ bound⟩

def evaluate : List Nat → Option (List Bool)
  | [tag, a, hi, b, c, table, row, sent, received] =>
    let m := Message.mk tag a hi b c
    let located := occurs m table row
    let balanced := counts sent received
    some [member m, located, balanced, located && balanced]
  | _ => none

end Ziren.Trace.Lookup

def main (args : List String) : IO Unit := do
  let [source, target] := args | throw <| IO.userError "expected row and output paths"
  let lines ← IO.FS.lines source
  if lines.isEmpty then throw <| IO.userError "empty lookup batch"
  let out ← IO.FS.Handle.mk target .write
  for line in lines do
    let some fields := (line.splitOn " ").mapM String.toNat?
      | throw <| IO.userError "invalid lookup field"
    if fields.any (· ≥ 2130706433) then throw <| IO.userError "noncanonical lookup field"
    let some result := Ziren.Trace.Lookup.evaluate fields
      | throw <| IO.userError "invalid lookup width"
    out.putStrLn (String.intercalate " " (result.map fun bit => if bit then "1" else "0"))
