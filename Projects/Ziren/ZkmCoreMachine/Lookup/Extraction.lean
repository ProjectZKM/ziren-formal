-- Generated from pinned Ziren Rust syntax by Lookup/check.py.
import Projects.Ziren.ZkmCoreMachine.Lookup.Domain

namespace Ziren.Lookup

def shrCarry (b c : BitVec 8) : BitVec 8 × BitVec 8 :=
  (if ((c &&& 7) ≠ 0) then ((b >>> (c &&& 7)), ((b <<< (8 - (c &&& 7))) >>> (8 - (c &&& 7)))) else (b, 0))

def byteIndex (b c : BitVec 8) : Nat := ((b.toNat <<< 8) + c.toNat)

inductive ByteOp where
  | AND | OR | XOR | SLL | U8Range | ShrCarry | LTU | MSB | U16Range | NOR

def byte (b c : BitVec 8) : ByteOp → Message
  | .AND => ⟨0, (b &&& c).toNat, 0, b.toNat, c.toNat⟩
  | .OR => ⟨1, (b ||| c).toNat, 0, b.toNat, c.toNat⟩
  | .XOR => ⟨2, (b ^^^ c).toNat, 0, b.toNat, c.toNat⟩
  | .SLL => ⟨3, (b <<< (c &&& 7)).toNat, 0, b.toNat, c.toNat⟩
  | .U8Range => ⟨4, 0, 0, b.toNat, c.toNat⟩
  | .ShrCarry => ⟨5, (shrCarry b c).1.toNat, (shrCarry b c).2.toNat, b.toNat, c.toNat⟩
  | .LTU => ⟨6, (if (b < c) then 1 else 0), 0, b.toNat, c.toNat⟩
  | .MSB => ⟨7, (if ((b &&& 128) ≠ 0) then 1 else 0), 0, b.toNat, 0⟩
  | .U16Range => ⟨8, ((b.toNat <<< 8) + c.toNat), 0, 0, 0⟩
  | .NOR => ⟨9, (~~~(b ||| c)).toNat, 0, b.toNat, c.toNat⟩

def maxBits : Nat := 10
def rangeHeight : Nat := 1 <<< (maxBits + 1)
def slot (a bits : Nat) : Nat := ((1 <<< bits) + a)
def rangeRow (a bits : Nat) : Message := ⟨10, a, 0, bits, 0⟩

def timestampBits : Nat := 26
def clockMessages (lo hi : Nat) : List Message :=
  [⟨8, lo, 0, 0, 0⟩, ⟨10, hi, 0, (timestampBits - 16), 0⟩]
def delayMessage (delta : Nat) : Message := ⟨8, delta, 0, 0, 0⟩
def regSend (r : Register) : List Nat :=
  [r.shard] ++ [r.previous] ++ [r.address] ++ r.prior.toList
def regReceive (r : Register) : List Nat :=
  [r.shard] ++ [r.clock] ++ [r.address] ++ r.value.toList

def wordMessages (w : Vector Nat 4) : List Message :=
  [⟨4, 0, 0, (w.get 0), (w.get 1)⟩, ⟨4, 0, 0, (w.get 2), (w.get 3)⟩]

inductive Selector where
  | is_xor | is_or | is_and | is_nor

def bitwise (a b c : Nat) : Selector → Message
  | .is_xor => ⟨2, a, 0, b, c⟩
  | .is_or => ⟨1, a, 0, b, c⟩
  | .is_and => ⟨0, a, 0, b, c⟩
  | .is_nor => ⟨9, a, 0, b, c⟩

end Ziren.Lookup
