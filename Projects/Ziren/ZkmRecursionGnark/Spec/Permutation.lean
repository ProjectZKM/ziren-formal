module

public import Projects.Ziren.ZkmRecursionGnark.Spec.Extension

@[expose] public section

/-! The two permutations of the outer circuit: hand models of `poseidon2.go`, `utils.go` and
`poseidon2_koalabear.go` in `crates/recursion/gnark-ffi/go/zkm/poseidon2`.

The permutation of width 3 works on native values and adds no hint, so it is a function. The one
of width 16 works on variables of the emulated field and is a relation between its inputs and its
outputs. -/
namespace zkm_recursion_gnark

namespace native
variable {r : Nat}

/-- `matrixPermuteMut`: the matrix with two on the diagonal and one elsewhere. -/
def mix (s : Fin 3 → ZMod r) : Fin 3 → ZMod r := fun i => s i + (s 0 + s 1 + s 2)

/-- `diffusionPermuteMut`, with the diagonal 1, 1, 2 over the all-ones matrix. -/
def diffuse (s : Fin 3 → ZMod r) : Fin 3 → ZMod r :=
  fun i => s i * (![1, 1, 2] : Fin 3 → ZMod r) i + (s 0 + s 1 + s 2)

/-- `sboxP`: the fifth power. -/
def quint (x : ZMod r) : ZMod r := x * x * (x * x) * x

def constant (rc : List (List Nat)) (k : Nat) (i : Nat) : ZMod r := ((rc.getD k []).getD i 0 : Nat)

def outerRound (rc : List (List Nat)) (s : Fin 3 → ZMod r) (k : Nat) : Fin 3 → ZMod r :=
  mix fun i => quint (s i + constant rc k i)

def innerRound (rc : List (List Nat)) (s : Fin 3 → ZMod r) (k : Nat) : Fin 3 → ZMod r :=
  diffuse (Function.update s 0 (quint (s 0 + constant rc k 0)))

/-- `PermuteMut` for eight external and 56 internal rounds with the constants `rc`. -/
def permute (rc : List (List Nat)) (s : Fin 3 → ZMod r) : Fin 3 → ZMod r :=
  let s := (List.range 4).foldl (outerRound rc) (mix s)
  let s := (List.range' 4 56).foldl (innerRound rc) s
  (List.range' 60 4).foldl (outerRound rc) s

/-- The permutation on a list of three values. -/
def permuteList (rc : List (List Nat)) (l : List (ZMod r)) : List (ZMod r) :=
  List.ofFn (permute rc fun i => l.getD i 0)

end native

namespace chip
variable {r : Nat}

/-- `NewFConst`. -/
def const (n : Nat) : Variable r := ⟨(n : ZMod r), n⟩

abbrev State (r : Nat) := Fin 16 → Variable r

/-- `mdsLightPermutation4x4`. -/
def Mix4 (s o : Fin 4 → Variable r) : Prop :=
  ∃ t01 t23 t0123 t01123 t01233 d0 d2,
    AddF (s 0) (s 1) t01 ∧ AddF (s 2) (s 3) t23 ∧ AddF t01 t23 t0123 ∧
    AddF t0123 (s 1) t01123 ∧ AddF t0123 (s 3) t01233 ∧
    MulFConst (s 0) 2 d0 ∧ AddF t01233 d0 (o 3) ∧ MulFConst (s 2) 2 d2 ∧ AddF t01123 d2 (o 1) ∧
    AddF t01123 t01 (o 0) ∧ AddF t01233 t23 (o 2)

/-- Lane `j` of group `b`. -/
def lane (b j : Fin 4) : Fin 16 := ⟨4 * b.val + j.val, by omega⟩

/-- `externalLinearLayer`. -/
def External (s o : State r) : Prop :=
  ∃ (m : State r) (u v w : Fin 4 → Variable r),
    (∀ b, Mix4 (fun j => s (lane b j)) fun j => m (lane b j)) ∧
    (∀ j, AddF (m (lane 0 j)) (m (lane 1 j)) (u j)) ∧ (∀ j, AddF (u j) (m (lane 2 j)) (v j)) ∧
    (∀ j, AddF (v j) (m (lane 3 j)) (w j)) ∧ ∀ b j, AddF (m (lane b j)) (w j) (o (lane b j))

/-- `sboxP`: the cube of the reduced value, reduced. -/
def Cube (x o : Variable r) : Prop :=
  ∃ a b, AddF x (const 0) a ∧ ReduceSlow a b ∧
    ReduceSlow ⟨b.value * b.value * b.value, modulus ^ 3⟩ o

/-- `addRc`, `sbox` and the external layer. -/
def ExternalRound (rc : Fin 16 → Nat) (s o : State r) : Prop :=
  ∃ a c : State r, (∀ i, AddF (s i) (const (rc i)) (a i)) ∧ (∀ i, Cube (a i) (c i)) ∧ External c o

/-- `matmulInternal`: the running sum from zero, then the products with the diagonal. -/
def Internal (diagonal : Fin 16 → Nat) (s o : State r) : Prop :=
  ∃ sums : Fin 17 → Variable r, sums 0 = const 0 ∧
    (∀ i : Fin 16, AddF (sums i.castSucc) (s i) (sums i.succ)) ∧
    ∀ i, ∃ p, MulF (s i) (const (diagonal i)) p ∧ AddF p (sums (Fin.last 16)) (o i)

def InternalRound (diagonal : Fin 16 → Nat) (rc : Nat) (s o : State r) : Prop :=
  ∃ a c, AddF (s 0) (const rc) a ∧ Cube a c ∧ Internal diagonal (Function.update s 0 c) o

/-- Relations one after the other. -/
def Chain {α : Type} : List (α → α → Prop) → α → α → Prop
  | [], s, o => o = s
  | f :: fs, s, o => ∃ t, f s t ∧ Chain fs t o

/-- Round constant `i` of round `k`. -/
def entry (rc : List (List Nat)) (k i : Nat) : Nat := (rc.getD k []).getD i 0

/-- `PermuteMut` of `poseidon2_koalabear.go` with eight external and 20 internal rounds. -/
def Permute (rc : List (List Nat)) (diagonal : List Nat) : State r → State r → Prop :=
  Chain ([External] ++ (List.range 4).map (fun k => ExternalRound fun i => entry rc k i) ++
    (List.range 20).map (fun k => InternalRound (fun i => diagonal.getD i 0) (entry rc (k + 4) 0)) ++
    (List.range 4).map fun k => ExternalRound fun i => entry rc (k + 24) i)

end chip
end zkm_recursion_gnark
