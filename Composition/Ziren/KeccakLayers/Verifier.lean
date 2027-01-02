import Composition.Ziren.Soundness.Gkr
import Projects.Ziren.ZkmCoreMachine.Hash.Layers

/-! # The layered Keccak verifier

A reviewed hand model of `verify_with` in
[`crates/pcs/src/keccak_layers/mod.rs`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/pcs/src/keccak_layers/mod.rs#L470-L520)
at Ziren 0d7c47dc, as a verifier that reads one challenge per step (`Protocol` in
`Rounds.lean`). The layer maps are `Ziren.Hash.Layers.layerOut`.

* Step 0 rejects a zero `high_scale(ζ) = Π_{18 ≤ k < N} (1 - ζ_k)` (L486-L489), samples
  `γ` and forms the weights and claim of `first_layer_weights` (L490-L491). The point is the
  first 18 coordinates of `ζ` (L492).
* For each of the twelve layers in `layers()` order (L493), 18 steps read a round message
  `p` of `message_len` coefficients (`chunks` of the well-formed sub-proof, L495), require
  `p[0] + horner(p, 1)` to be the claim (L496-L498), sample `α` and continue with
  `horner(p, α)` (L502-L504).
* One more step reads the layer's values, requires
  `scale · eq(point, α) · Σ_o w_o out_o(values)` to be the claim (L506-L509), samples `γ`
  and continues with the weights `γ^i`, the claim `Σ_i γ^i v_i`, scale one and the point
  `α` (L513-L517). After the last layer the verifier returns the point and the values
  (L519). The last `γ` is sampled and not used, as in Rust.

The shape checks of L483-L485 and of `check_keccak_layers_shape` are folded into the
message lengths. Observing the messages and values (L499-L501, L510-L512) is Fiat–Shamir
and not modelled: each challenge is a fresh uniform element and the prover sees only the
earlier ones. The in-circuit verifier
[`crates/recursion/circuit/src/keccak_layers.rs`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/keccak_layers.rs#L75-L132)
has the same steps in the same order. -/
namespace Composition.Ziren.KeccakLayers
open Composition.Ziren.Soundness Ziren.Hash.Layers Finset

variable {F : Type} [Field F]

/-- `horner(p, x)`: `p.iter().rev().fold(0, |acc, c| acc * x + c)`. -/
def horner (p : List F) (x : F) : F := p.foldr (fun c acc => acc * x + c) 0

theorem horner_eq (p : List F) (x : F) : horner p x = (listPoly p).eval x := by
  induction p with
  | nil => simp [horner, listPoly]
  | cons c p ih =>
    simp only [horner, List.foldr_cons] at ih ⊢
    rw [ih]; simp [listPoly]; ring

theorem headD_eq (p : List F) : p.headD 0 = (listPoly p).eval 0 := by
  cases p <;> simp [listPoly]

/-- `high_scale(ζ)` for a point of `N` coordinates. -/
def highScale (N : ℕ) (ζ : ℕ → F) : F := ∏ k ∈ Ico 18 N, (1 - ζ k)

/-- `Σ_{o < n} w_o f_o`, the fold of `weighted_output` and of the claims. -/
def wsum (n : ℕ) (w f : ℕ → F) : F := ∑ o ∈ range n, w o * f o

/-- The verifier's state: before the first `γ`, in round `j` of layer `k` with scale `s`,
point `p`, weights `w`, claim `c` and the challenges `a` so far, or done with the point and
the values of the last layer. -/
inductive KSt (F : Type)
  | start
  | sc (k : ℕ) (s : F) (p w : ℕ → F) (c : F) (j : ℕ) (a : ℕ → F)
  | done (p v : ℕ → F)

/-- A prover message: a round message, or the values at the end of a layer. -/
structure KMsg (F : Type) where
  coeffs : List F
  values : ℕ → F

open scoped Classical in
/-- One step of the verifier for the LogUp point `ζ` of `N` coordinates and the output
limbs `out` there. -/
noncomputable def kStep (N : ℕ) (ζ out : ℕ → F) : ℕ → KSt F → KMsg F → F → Option (KSt F)
  | _, .start, _, x =>
    if highScale N ζ = 0 then none
    else some (.sc 0 (highScale N ζ) ζ (firstWeight x) (∑ j ∈ range 100, x ^ j * out j) 0 ζ)
  | _, .sc k s p w c j a, m, x =>
    if j < 18 then
      if m.coeffs.length = (layers k).messageLen ∧ m.coeffs.headD 0 + horner m.coeffs 1 = c then
        some (.sc k s p w (horner m.coeffs x) (j + 1) (Function.update a j x))
      else none
    else if s * eqF 18 p a * wsum (layers k).numOutputs w (layerOut (layers k) m.values) = c then
      if k + 1 < 12 then
        some (.sc (k + 1) 1 a (powWeight x) (wsum (layers k).numInputs (powWeight x) m.values) 0 a)
      else some (.done a m.values)
    else none
  | _, .done _ _, _, _ => none

/-- The step at which the verifier is in a state. -/
def kIndex : KSt F → ℕ
  | .start => 0
  | .sc k _ _ _ _ j _ => 1 + 19 * k + j
  | .done _ _ => 229

def kInv (s : ℕ) : KSt F → Prop
  | .start => s = 0
  | .sc k _ _ _ _ j _ => s = 1 + 19 * k + j ∧ k < 12 ∧ j ≤ 18
  | .done _ _ => s = 229

/-! ## The truth -/

/-- The outputs of layer `k` on row `y` from the committed columns `C y` (state bits and
flags from column 0), and their extensions at a point. -/
def tab (C : (ℕ → Bool) → ℕ → F) (k : ℕ) (y : ℕ → Bool) : ℕ → F := above (12 - k) (C y)

def hat (C : (ℕ → Bool) → ℕ → F) (k i : ℕ) (z : ℕ → F) : F := cubeExt 18 (fun y => tab C k y i) z

/-- The summand of the sum-check of layer `k`. -/
def G (C : (ℕ → Bool) → ℕ → F) (k : ℕ) (s : F) (p w : ℕ → F) (z : ℕ → F) : F :=
  s * eqF 18 p z * wsum (layers k).numOutputs w (layerOut (layers k) fun i => hat C (k + 1) i z)

/-- Limb `j` of the outputs `v` of the first layer. -/
def limb (v : ℕ → F) (j : ℕ) : F := ∑ b ∈ range 16, 2 ^ b * v (16 * j + b)

/-- A false claim. At the start: some output limb at `ζ` is not the limb of the outputs of
the first layer there. -/
def kWrong (C : (ℕ → Bool) → ℕ → F) (N : ℕ) (ζ out : ℕ → F) : KSt F → Prop
  | .start => ∃ j < 100, out j ≠ highScale N ζ * cubeExt 18 (fun y => limb (tab C 0 y) j) ζ
  | .sc k s p w c j a => c ≠ psum 18 (G C k s p w) j a
  | .done p v => ∃ i < 1606, v i ≠ hat C 12 i p

noncomputable def kProto (C : (ℕ → Bool) → ℕ → F) (N : ℕ) (ζ out : ℕ → F) :
    Protocol F (KSt F) (KMsg F) where
  step := kStep N ζ out
  wrong := kWrong C N ζ out
  inv := kInv

/-- Acceptance with bound claims: the verifier is done and its values are the extensions of
the committed state bits and flags at its point. That the values are those extensions is
what the zerocheck slot binds (`Binding.lean`). -/
def kAccept (C : (ℕ → Bool) → ℕ → F) : KSt F → Prop
  | .done p v => ∀ i < 1606, v i = hat C 12 i p
  | _ => False

end Composition.Ziren.KeccakLayers
