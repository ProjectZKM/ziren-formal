-- Reviewed model. See Projects/Ziren/ZkmRecursionCircuit/modules.toml for the source check.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Table
public import Projects.Ziren.ZkmRecursionCircuit.Model.Logup

@[expose] public section

namespace zkm_recursion_circuit.logup
open Spec.Ziren.Logup

variable {E : Type} [Field E]

def expand (ws : List E) (x : E) : List E :=
  ws.map (fun w => w - w * x) ++ ws.map (fun w => w * x)

def weights (p : List E) : List E := p.foldl expand [1]

def evaluate (vs p : List E) : E :=
  (vs.zip (weights p)).foldl (fun a (v, w) => a + v * w) 0

def sums (cols : Nat) (flags : List Bool) (es : List (Entry E)) : E × E :=
  es.foldl (fun (a, b) ((n, d), i) =>
    if flags[i % cols]?.getD false then (a, b + n / d) else (a + n / d, b)) (0, 0)

def checkTable (k : Nat) (t : Table E) (g : E) : Prop :=
  let cols := t.nums.length / 2
  let totals := sums cols t.flags t.entries
  t.flags.length ≤ cols ∧ (t.globalChallenge = true ∨ true ∉ t.flags) ∧
  (∀ pair ∈ t.nums.zip t.dens, pair.2 ≠ 0) ∧ totals.1 = -t.digest ∧
  t.point.length = k + 1 ∧ t.nums.length = 2 ^ t.point.length ∧
  t.dens.length = 2 ^ t.point.length ∧ totals.2 = g

def runTable (k : Nat) (t : Table E) (g : E) (rs : List (Layer E)) (out : State E) : Prop :=
  checkTable k t g ∧ verifyLayers k
    ⟨evaluate t.nums t.point, evaluate t.dens t.point, t.point⟩ rs out

end zkm_recursion_circuit.logup
