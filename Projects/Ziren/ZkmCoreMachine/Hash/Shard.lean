import Projects.Ziren.ZkmCoreMachine.Hash.Word
import Projects.Ziren.ZkmCoreMachine.Hash.Generated.ShaExtend
import Projects.Ziren.ZkmCoreMachine.Hash.Generated.ShaExtendControl
import Projects.Ziren.ZkmCoreMachine.Hash.Generated.ShaCompress
import Projects.Ziren.ZkmCoreMachine.Hash.Generated.ShaCompressControl
import Projects.Ziren.ZkmCoreMachine.Hash.Generated.KeccakSponge
import Projects.Ziren.ZkmCoreMachine.Hash.Generated.KeccakSpongeControl

/-! The tables of the six hash chips in one shard and the PrecompileChain bus between
them. These chips are the only users of that bus, which the extraction checks. -/
namespace Ziren.Hash
open Spec.Ziren.Core

/-- The main columns of one row. -/
abbrev Row := Nat → Base

inductive Chip where
  | shaExtend | shaExtendControl | shaCompress | shaCompressControl
  | keccakSponge | keccakSpongeControl
  deriving DecidableEq

def Chip.all : List Chip := [.shaExtend, .shaExtendControl, .shaCompress, .shaCompressControl,
  .keccakSponge, .keccakSpongeControl]

/-- The extracted constraints of a row, given the public values. -/
def Chip.constraints (c : Chip) (v : Nat → Base) (m : Row) : List Base :=
  match c with
  | .shaExtend => ShaExtend.constraints 0 m v
  | .shaExtendControl => ShaExtendControl.constraints 0 m v
  | .shaCompress => ShaCompress.constraints 0 m v
  | .shaCompressControl => ShaCompressControl.constraints 0 m v
  | .keccakSponge => KeccakSponge.constraints 0 m v
  | .keccakSpongeControl => KeccakSpongeControl.constraints 0 m v

def Chip.sends (c : Chip) (m : Row) : List (Lookup Base) :=
  match c with
  | .shaExtend => ShaExtend.sends 0 m
  | .shaExtendControl => ShaExtendControl.sends 0 m
  | .shaCompress => ShaCompress.sends 0 m
  | .shaCompressControl => ShaCompressControl.sends 0 m
  | .keccakSponge => KeccakSponge.sends 0 m
  | .keccakSpongeControl => KeccakSpongeControl.sends 0 m

def Chip.receives (c : Chip) (m : Row) : List (Lookup Base) :=
  match c with
  | .shaExtend => ShaExtend.receives 0 m
  | .shaExtendControl => ShaExtendControl.receives 0 m
  | .shaCompress => ShaCompress.receives 0 m
  | .shaCompressControl => ShaCompressControl.receives 0 m
  | .keccakSponge => KeccakSponge.receives 0 m
  | .keccakSpongeControl => KeccakSpongeControl.receives 0 m

/-- The values of a message, continued with zeros, as the fingerprint of the lookup
argument reads them. -/
def _root_.Spec.Ziren.Core.Lookup.key (l : Lookup Base) : Nat → Base := fun i => l.values.getD i 0

/-- The tables of the hash chips in one shard. -/
structure Shard where
  publics : Nat → Base
  rows : Chip → List Row

def Shard.size (s : Shard) : Nat := (Chip.all.map fun c => (s.rows c).length).sum

/-- Every row satisfies its constraints, every active byte lookup is a row of the byte
table, and the tables are short compared with the characteristic. -/
structure Shard.Valid (s : Shard) : Prop where
  zero : ∀ c, ∀ m ∈ s.rows c, ∀ x ∈ c.constraints s.publics m, x = 0
  bytes : ∀ c, ∀ m ∈ s.rows c, ∀ l ∈ c.sends m, l.bus = .byte → l.mult ≠ 0 → ByteRow l.values
  small : 36 * s.size < 2130706433

/-- The PrecompileChain lookups of all rows, as sent or as received. -/
def Shard.chain (s : Shard) (side : Chip → Row → List (Lookup Base)) : List (Lookup Base) :=
  Chip.all.flatMap fun c => (s.rows c).flatMap fun m =>
    (side c m).filter fun l => decide (l.bus = .precompileChain)

open Classical in
/-- The total multiplicity of a message. -/
noncomputable def total (ls : List (Lookup Base)) (k : Nat → Base) : Base :=
  (ls.map fun l => if l.key = k then l.mult else 0).sum

/-- The balance of the PrecompileChain bus: every message is sent and received with the
same total multiplicity. -/
def Shard.Balanced (s : Shard) : Prop :=
  ∀ k, total (s.chain Chip.sends) k = total (s.chain Chip.receives) k

theorem mem_all (c : Chip) : c ∈ Chip.all := by cases c <;> decide

/-- The multiplicities on the chain are zero or one. -/
theorem flag_of {x : Base} (h : x * (x - 1) = 0) : x = 0 ∨ x = 1 := by
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

end Ziren.Hash
