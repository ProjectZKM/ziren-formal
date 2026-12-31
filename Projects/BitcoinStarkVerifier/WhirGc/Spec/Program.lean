import Projects.BitcoinStarkVerifier.WhirGc.Generated
import Projects.BitcoinStarkVerifier.WhirGc.Spec.Blake3
import Projects.BitcoinStarkVerifier.WhirGc.Spec.Tower
import Plonky3Lean.Spec.KoalaBear

/-! The operations of the tape and their meaning. An operation takes the values
of its operands and either fails or defines new values. This is the `run`
function of Ziren's recorder, extended by the operations of tape versions 1
and 3. -/
open whir_gc.binary_tape
open Plonky3Lean.Spec.KoalaBear

namespace BitcoinTape

/-- A tape value, in the basis of the binary tower. -/
abbrev Elt := BitVec 128

inductive Opd where
  | var (v : Nat)
  | const (c : Elt)
  deriving DecidableEq

inductive TOp where
  | input (n : Nat)
  | add (x y : Opd)
  | mul (x y : Opd)
  | inv (x : Opd)
  | assertEq (x y : Opd)
  | assertNonZero (x : Opd)
  | toBytes (x : Opd)
  | fromBytes (xs : List Opd)
  | byteBits (x : Opd)
  | blake3 (xs : List Opd)
  | transpose (rows : List Opd)
  | select (s x y : Opd)
  | blake3Slots (slots : List Opd) (len : Nat)
  | merkleNode (bit cur0 cur1 sib0 sib1 : Opd)
  | square (x : Opd)
  | kb (op : KbOp) (x y : Opd)

namespace TOp

/-- The number of variables an operation defines. -/
def defines : TOp → Nat
  | .input _ | .add .. | .mul .. | .square _ | .inv _ | .fromBytes _ | .select .. | .kb .. => 1
  | .assertEq .. | .assertNonZero _ => 0
  | .blake3Slots .. | .merkleNode .. => 2
  | .toBytes _ => 16
  | .byteBits _ => 8
  | .blake3 _ => 32
  | .transpose _ => 128

def operands : TOp → List Opd
  | .input _ => []
  | .add x y | .mul x y | .assertEq x y | .kb _ x y => [x, y]
  | .inv x | .assertNonZero x | .toBytes x | .byteBits x | .square x => [x]
  | .fromBytes xs | .blake3 xs | .transpose xs | .blake3Slots xs _ => xs
  | .merkleNode s a b c d => [s, a, b, c, d]
  | .select s x y => [s, x, y]

end TOp

/-! ### Values -/

/-- The field element of a tape value. -/
def Elt.field (x : Elt) : Tower.GF128 := Tower.element 7 (bitsOf x)

/-- The bits of a field element. -/
noncomputable def Tower.bits : (k : Nat) → (level k).K → List Bool
  | 0, x => [@decide ((show ZMod 2 from x) = 1) (Classical.propDecidable _)]
  | k+1, x => bits k (show (level k).Next from x).re ++ bits k (show (level k).Next from x).im

noncomputable def Elt.ofField (x : Tower.GF128) : Elt := ofBits 128 (Tower.bits 7 x)

/-- The product, square and inverse in GF(2^128). -/
noncomputable def Elt.mul (x y : Elt) : Elt := .ofField (x.field * y.field)
noncomputable def Elt.inv (x : Elt) : Elt := .ofField x.field⁻¹

/-- KoalaBear arithmetic on canonical representatives. -/
def kbValue (op : KbOp) (x y : Nat) : Nat :=
  let p := KoalaBear.fieldSize
  match op with
  | .Add => (x + y) % p
  | .Sub => (x + p - y) % p
  | .Mul => x * y % p

/-- The sixteen little-endian bytes of a value. -/
def Elt.bytes (x : Elt) : List Blake3.Byte :=
  (List.range 16).map fun i => (x >>> (8*i)).setWidth 8

/-- A value with these little-endian bytes. -/
def packBytes (bs : List Blake3.Byte) : Elt := ofBits 128 (bs.flatMap bitsOf)

/-- The low and the high half of a digest. -/
def digestHalves (msg : List Blake3.Byte) : List Elt :=
  let bits := (Blake3.hash msg).flatMap bitsOf
  [ofBits 128 (bits.take 128), ofBits 128 (bits.drop 128)]

/-- The digest as 32 values that hold one byte each. -/
def digestBytes (msg : List Blake3.Byte) : List Elt :=
  let bits := (Blake3.hash msg).flatMap bitsOf
  (List.range 32).map fun i => ofBits 128 ((bits.drop (8*i)).take 8)

/-- The bit matrix with the given rows, read by column. -/
def columns (rows : List Elt) : List Elt :=
  (List.range 128).map fun v => ofBits 128 (rows.map (·.getLsbD v))

/-! ### Operations -/

/-- Every value holds a byte. -/
def AllBytes (xs : List Elt) : Prop := ∀ x ∈ xs, x.toNat < 256

instance (xs : List Elt) : Decidable (AllBytes xs) :=
  decidable_of_iff ((xs.all fun x => decide (x.toNat < 256)) = true) (by simp [AllBytes])

def AllZero (bs : List Blake3.Byte) : Prop := ∀ b ∈ bs, b = 0

instance (bs : List Blake3.Byte) : Decidable (AllZero bs) :=
  decidable_of_iff ((bs.all fun b => decide (b = 0)) = true) (by simp [AllZero])

/-- Operations with a fixed number of operands. -/
def unary {α : Type} (xs : List Elt) (f : Elt → Option α) : Option α :=
  match xs with
  | [x] => f x
  | _ => none

def binary {α : Type} (xs : List Elt) (f : Elt → Elt → Option α) : Option α :=
  match xs with
  | [x, y] => f x y
  | _ => none

def ternary {α : Type} (xs : List Elt) (f : Elt → Elt → Elt → Option α) : Option α :=
  match xs with
  | [x, y, z] => f x y z
  | _ => none

/-- A selector followed by four values. -/
def quinary {α : Type} (xs : List Elt) (f : Elt → Elt → Elt → Elt → Elt → Option α) : Option α :=
  match xs with
  | [s, a, b, c, d] => f s a b c d
  | _ => none

/-- The values an operation defines, or `none` if its condition fails. -/
noncomputable def TOp.meaning (inputs : Nat → Elt) (op : TOp) (xs : List Elt) : Option (List Elt) :=
  match op with
  | .input n => some [inputs n]
  | .add _ _ => binary xs fun x y => some [x ^^^ y]
  | .mul _ _ => binary xs fun x y => some [x.mul y]
  | .square _ => unary xs fun x => some [x.mul x]
  | .inv _ => unary xs fun x => if x = 0 then none else some [x.inv]
  | .assertEq _ _ => binary xs fun x y => if x = y then some [] else none
  | .assertNonZero _ => unary xs fun x => if x = 0 then none else some []
  | .toBytes _ => unary xs fun x => some (x.bytes.map (·.setWidth 128))
  | .fromBytes _ =>
    if AllBytes xs then some [packBytes (xs.map (·.setWidth 8))] else none
  | .byteBits _ => unary xs fun x =>
    if x.toNat < 256 then some ((List.range 8).map fun i => (x >>> i) &&& 1) else none
  | .blake3 _ =>
    if AllBytes xs then some (digestBytes (xs.map (·.setWidth 8))) else none
  | .transpose _ => some (columns xs)
  | .select _ _ _ => ternary xs fun s x y =>
    if s.toNat < 2 then some [if s = 1 then y else x] else none
  | .blake3Slots _ len =>
    let msg := xs.flatMap Elt.bytes
    if len ≤ msg.length ∧ AllZero (msg.drop len) then some (digestHalves (msg.take len)) else none
  | .merkleNode .. => quinary xs fun s a b c d =>
    if s.toNat < 2 then
      some (digestHalves ((if s = 1 then [c, d, a, b] else [a, b, c, d]).flatMap Elt.bytes))
    else none
  | .kb op _ _ => binary xs fun x y =>
    if x.toNat < KoalaBear.fieldSize ∧ y.toNat < KoalaBear.fieldSize
    then some [BitVec.ofNat 128 (kbValue op x.toNat y.toNat)] else none

/-- The value of an operand. Variables count the values defined so far. -/
def Opd.read (vals : List Elt) : Opd → Elt
  | .var v => vals.getD v 0
  | .const c => c

/-- Run the operations in order from the values defined so far. -/
noncomputable def runFrom (inputs : Nat → Elt) : List TOp → List Elt → Option (List Elt)
  | [], vals => some vals
  | op :: ops, vals =>
    match op.meaning inputs (op.operands.map (·.read vals)) with
    | none => none
    | some out => runFrom inputs ops (vals ++ out)

/-- The tape accepts if every condition holds. -/
def Accepts (tape : List TOp) (inputs : Nat → Elt) : Prop := (runFrom inputs tape []).isSome = true

/-! ### Tapes the translator takes -/

/-- An operand names an earlier variable. -/
def Opd.below (n : Nat) : Opd → Bool
  | .var v => v < n
  | .const _ => true

/-- Limits that the translator asserts or presupposes. A literal KoalaBear
operand is canonical, and a word is not assembled from too many parts. -/
def TOp.fits : TOp → Bool
  | .fromBytes xs => xs.length ≤ 16
  | .transpose rows => rows.length ≤ 128
  | .blake3Slots slots len => len ≤ 16 * slots.length
  | .kb _ x y => [x, y].all fun
    | .const c => c.toNat < KoalaBear.fieldSize
    | .var _ => true
  | _ => true

def wellFormedFrom (n : Nat) : List TOp → Bool
  | [] => true
  | op :: ops => op.fits && op.operands.all (·.below n) && wellFormedFrom (n + op.defines) ops

/-- The first operation starts with no variables. -/
def WellFormed (tape : List TOp) : Prop := wellFormedFrom 0 tape = true

instance (tape : List TOp) : Decidable (WellFormed tape) := inferInstanceAs (Decidable (_ = true))

end BitcoinTape
