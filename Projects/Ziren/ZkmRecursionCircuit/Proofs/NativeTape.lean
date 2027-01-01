module

public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Tape
public import Projects.Ziren.ZkmRecursionCircuit.Generated.NativeTape

@[expose] public section
namespace Proofs.Ziren.ZkmRecursionCircuit.Tape
open Spec.Ziren Spec.Ziren.Jagged Spec.Ziren.Tape zkm_recursion_circuit.shard zkm_pcs.shard_level

variable {E : Type}

/-- The native and the recursive shard verifier call the challenger in the same order. -/
theorem native_eq : nativeOrder = tapeOrder := rfl

def keyOps (k : Tape.Caller) (c : OrdinaryChild E) : List (Step E) :=
  k.key.flatMap fun
    | .commitment => (List.ofFn c.commitment).map .word
    | .pc => [.word c.pc]
    | .zero => [.word 0]

/-- The native caller observes the key and the leading public values of a shard
    in the extracted order. The shard verifier then runs its phases. The steps
    of a phase are read as those of the recursive verifier. -/
def nativeProgram (k : Tape.Caller) (o : Order) (n : Fin 249) (x : Extra E) (c : OrdinaryChild E) :
    List (Step E) :=
  k.steps.flatMap fun
    | .key => keyOps k c
    | .publics => ((List.ofFn c.row).take n.val).map .word
    | .shard => o.shard.flatMap fun
      | .prologue => prologueOps o x c
      | .logup => logupOps o x c.proof
      | .zerocheck => zeroOps o x c.proof
      | .opening => openingOps o c.proof.pcs

theorem native_program (o : Order) (n : Fin 249) (x : Extra E) (c : OrdinaryChild E) :
    nativeProgram nativeCaller o n x c = program o n x c := by
  simp only [nativeProgram, nativeCaller, keyOps, program, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_append, List.append_assoc, List.map_cons,
    List.cons_append, List.nil_append]
  congr 4

/-- Both verifiers send the same steps through the challenger of a child. -/
theorem native_transcript (n : Fin 249) (x : Extra E) (c : OrdinaryChild E) :
    nativeProgram nativeCaller nativeOrder n x c = program tapeOrder n x c := by
  rw [native_program, native_eq]

theorem native_order (n : Fin 249) (x : Extra E) (c : OrdinaryChild E) :
    nativeProgram nativeCaller nativeOrder n x c = Tape.child n x c := by
  rw [native_transcript]
  exact order_eq n x c

end Proofs.Ziren.ZkmRecursionCircuit.Tape
