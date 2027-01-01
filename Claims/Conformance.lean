module

public import Composition.Ziren.Constraints
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.NativeTape

/-! Claims that the recursive verifier performs steps of the native verifier. -/
open Spec.Ziren Spec.Ziren.Shard Spec.Ziren.Jagged Spec.Ziren.Machine zkm_recursion_core
open Composition.Ziren.Constraints Proofs.Ziren.ZkmRecursionCircuit.Tape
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

end Folding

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
