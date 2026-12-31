-- Reviewed model. See Projects/Ziren/ZkmRecursionCircuit/modules.toml for the source check.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Transcript
public import Projects.Ziren.ZkmRecursionCircuit.Model.Duplex
public import Projects.Ziren.ZkmRecursionCircuit.Model.Bounds
public import Mathlib.Algebra.Algebra.Basic

@[expose] public section

namespace zkm_recursion_circuit.challenger
open Spec.Ziren Spec.Ziren.Whir Spec.Ziren.Jagged zkm_recursion_circuit.machine

/-- A 31-bit decomposition whose low 24 bits vanish when the top seven are all one. -/
def canonical (x : Base) (bs : List Base) : Prop :=
  digits 31 x bs ∧ ∀ b ∈ bs.take 24, b * (bs.drop 24).reverse.prod = 0

variable {E : Type} [Field E] [Algebra Base E]

/-- Accumulate five coefficients against the constant basis elements. -/
def combine (basis : Fin 5 → E) (fs : Fin 5 → Base) : E :=
  (List.finRange 5).foldl (fun acc i => acc + algebraMap Base E (fs i) * basis i) 0

variable (π : Permute Base) (basis : Fin 5 → E)

/-- The helper called for each event. Hinted words are existential. -/
def perform (s t : Duplex Base) : Event E → Prop
  | .absorb x => ∃ fs, combine basis fs = x ∧
      t = (runDuplex (circuitStep π) s ((List.ofFn fs).map .observe)).1
  | .root d => t = (runDuplex (circuitStep π) s ((List.ofFn d).map .observe)).1
  | .draw x => ∃ ys : Fin 5 → Base,
      runDuplex (circuitStep π) s (List.replicate 5 .sample) = (t, List.ofFn ys) ∧ combine basis ys = x
  | .discard => t = (runDuplex (circuitStep π) s (List.replicate 5 .sample)).1
  | .work w =>
    if w.bits = 0 then t = s else
      w.bits ≤ 31 ∧ ∃ y bs, runDuplex (circuitStep π) s [.observe w.witness, .sample] = (t, [y]) ∧
        canonical y bs ∧ ∀ b ∈ bs.take w.bits, b = 0
  | .bits out => out.length ≤ 31 ∧ ∃ y bs, runDuplex (circuitStep π) s [.sample] = (t, [y]) ∧
      canonical y bs ∧ bs.take out.length = out.map fun b => if b then 1 else 0

def performAll : Duplex Base → Duplex Base → List (Event E) → Prop
  | s, t, [] => t = s
  | s, t, e :: es => ∃ m, perform π basis s m e ∧ performAll m t es

end zkm_recursion_circuit.challenger
