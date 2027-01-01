module

public import Composition.Ziren.Lookups
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.ChipHeight
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.NativeTape
public import Projects.Ziren.ZkmRecursionCore.Proofs.Folders

/-! Claims that the recursive verifier performs steps of the native verifier. -/
open Spec.Ziren Spec.Ziren.Shard Spec.Ziren.Jagged Spec.Ziren.Machine zkm_recursion_core
open Composition.Ziren Composition.Ziren.Constraints Proofs.Ziren.ZkmRecursionCircuit.Tape
open zkm_recursion_circuit.shard zkm_pcs.shard_level

namespace Formal

section Folding
variable {K : Type} [Field K]

/-- On an opened row, the operations of the recursive constraint folder compute the
native folding of the chip's constraints, for each of the nine recursion chips. -/
public theorem folded_air (c : ChipName) (a : K) (p m v : Nat → K) :
    folded.air c a p m v = nativeAir c a p m v :=
  Proofs.Ziren.ZkmRecursionCore.Folded.air_eq c a p m v

/-- On the zero row, the operations of the recursive constraint folder compute the
native folding of the chip's constraints. -/
public theorem folded_padding (φ : KoalaBear.Field →+* K) (c : ChipName) (a : K) (v : Nat → K) :
    folded.padding c a v = nativePadding c a v :=
  Proofs.Ziren.ZkmRecursionCore.Folded.padding_eq φ c a v

/-- For a chip given by tables that pass the kernel check, the operations of the recursive
folder compute the native folding of the chip's constraints on an opened row and on the
zero row. -/
public theorem folder_conforms {d : Folder} (h : d.Checked) (φ : KoalaBear.Field →+* K) (α : K)
    (p m v : Nat → K) :
    d.air α p m v = d.nativeAir α p m v ∧ d.padding α v = d.nativePadding α v :=
  Proofs.Ziren.ZkmRecursionCore.Folder.sound h φ α p m v

/-- The tables of every chip of the wrap machine, its hash chip of degree nine included,
pass the kernel check. -/
public theorem wrap_folders : ∀ x ∈ folders.wrap, x.2.Checked :=
  Proofs.Ziren.ZkmRecursionCore.Folders.wrap_checked

end Folding

section Lookups
variable {K : Type} [Field K]
open fraction

/-- For a lookup of an extracted shape, the operations of the recursive verifier compute the
native multiplicity and the native denominator from the lookup challenge and the seeds. -/
public theorem lookup_fraction (x : fraction.Lookup K) (hs : x.shape ∈ lookups.shapes.map Prod.fst)
    (α : K) (seeds : List K) (hd : seeds.length < lookups.tables.length)
    (fits : x.values.length < 2 ^ seeds.length) : x.recursive α seeds = x.native α seeds :=
  Proofs.Ziren.ZkmRecursionCore.Fraction.recursive_eq x hs α seeds hd fits

/-- The lookups of a recursion chip are the sent and then the received accesses of its rows,
with their multiplicity and with the memory kind, the address and the block as message. -/
public theorem chip_lookups (c : ChipName) (p m : Nat → K) :
    (lookups.chipLookups c).map (fun x => (x.send, (x.map (Col.read p m)).numerator,
        (List.range 8).map (x.map (Col.read p m)).slots)) =
      (sendsOver c p m).map (fun a => (true, a.mult, (List.range 8).map (message a))) ++
        (receivesOver c p m).map fun a => (false, a.mult, (List.range 8).map (message a)) :=
  Proofs.Ziren.ZkmRecursionCore.Fraction.chip_accesses c p m

end Lookups

section Zerocheck
variable {E : Type} [Field E] (cast : KoalaBear.Field →+* E)

/-- An accepted child whose chip evaluations are the outputs of the recursive folder
satisfies the zerocheck equations on the native folding of the machine constraints,
with the folding challenge of its transcript and its own public values. -/
public theorem native_zerocheck (ω : E) (rest : Interfaces KoalaBear.Field E (Opening E))
    (names : OrdinaryChild E → List ChipName) (x : OrdinaryChild E → Tape.Extra E)
    (c : OrdinaryChild E) (words : List KoalaBear.Field)
    (folded : rest.constraints c → Folded cast names x c) (h : Accepted ω rest c words) :
    Zero.Ordinary ω c.proof.height (Zero.capacity (nativeChips cast (names c) (x c) c))
      c.proof.row (nativeChips cast (names c) (x c) c) c.proof.zero :=
  Composition.Ziren.Constraints.native_zerocheck cast ω rest names x c words folded h

include cast in
/-- Chips given by checked tables, whose evaluations are those the recursive folder emits,
satisfy the zerocheck equations on the native folding of their constraints. -/
public theorem emitted_zerocheck (ω : E) (height : Nat) (row : List E) (α : E) (v : Nat → E)
    (ds : List Folder) (cs : List (Zero.Chip E)) (proof : Zero.Proof E)
    (checked : ∀ d ∈ ds, d.Checked) (emitted : List.Forall₂ (Emitted α v) ds cs)
    (h : Zero.Ordinary ω height (Zero.capacity cs) row cs proof) :
    Zero.Ordinary ω height (Zero.capacity (List.zipWith (nativeOf α v) ds cs)) row
      (List.zipWith (nativeOf α v) ds cs) proof :=
  Composition.Ziren.Constraints.emitted_zerocheck cast ω height row α v ds cs proof checked emitted h

/-- An accepted child whose lookup fractions are the values the recursive verifier emits for
the lookups of its chips satisfies the LogUp equations on the native fractions, with the
lookup challenge and the seeds of its transcript. -/
public theorem native_logup (ω : E) (rest : Interfaces KoalaBear.Field E (Opening E))
    (names : OrdinaryChild E → List ChipName) (x : OrdinaryChild E → Tape.Extra E)
    (c : OrdinaryChild E) (words : List KoalaBear.Field)
    (evaluated : rest.constraints c → Lookups.Evaluated names x c) (h : Accepted ω rest c words) :
    Logup.Ordinary c.proof.interactionBits c.proof.height c.proof.output c.proof.globalSum
      c.proof.layers c.proof.row
      ((Lookups.nativeLeaves (names c) (x c) c).flatMap Opened.lookups) :=
  Composition.Ziren.Lookups.native_logup ω rest names x c words evaluated h

/-- The degree bits of a chip that the recursive verifier accepts are the bits of exactly one
height that the native verifier accepts for the same openings. The recursive verifier
can rebuild them, and it observes this height, whatever bits it is given for it. -/
public theorem chip_height (n : Nat) (small : 2 ^ (n + 1) ≤ 2130706433) (degree : List E)
    (length : degree.length = n + 1) (bits : ∀ d ∈ degree, d = 0 ∨ d = 1)
    (cube : degree.headD 0 = 1 → ∀ d ∈ degree.tail, d = 0) :
    ∃ h, ChipHeight.Native n degree h ∧ (∀ h', ChipHeight.Native n degree h' → h' = h) ∧
      ChipHeight.Rebuilt cast degree (ChipHeight.heightBits KoalaBear.Field (n + 1) h) ∧
      ∀ rebuilt, ChipHeight.Rebuilt cast degree rebuilt →
        rebuilt = ChipHeight.heightBits KoalaBear.Field (n + 1) h ∧
          Tape.height rebuilt = (h : KoalaBear.Field) :=
  Proofs.Ziren.ZkmRecursionCircuit.ChipHeight.observed_height cast n small degree length bits cube

end Zerocheck

/-- The extracted orders of challenger calls of the native and of the recursive verifier
give the same steps for every child, from the key to the samples before WHIR. -/
public theorem native_transcript {E : Type} (n : Fin 249) (x : Tape.Extra E) (c : OrdinaryChild E) :
    nativeProgram nativeCaller nativeOrder n x c = program tapeOrder n x c :=
  Proofs.Ziren.ZkmRecursionCircuit.Tape.native_transcript n x c

/-- The extracted order of challenger calls of the native verifier, from the key to
the samples before WHIR, is the specified transcript of a child. -/
public theorem native_order {E : Type} (n : Fin 249) (x : Tape.Extra E) (c : OrdinaryChild E) :
    nativeProgram nativeCaller nativeOrder n x c = Spec.Ziren.Tape.child n x c :=
  Proofs.Ziren.ZkmRecursionCircuit.Tape.native_order n x c

end Formal
