import Mathlib.Tactic

/-! # The layer maps of the Keccak sumchecks

A reviewed hand model of the layer maps that the layered sumchecks of the shard use for the
rounds of Keccak-f. It is not extracted. All references are to
[`crates/pcs/src/keccak_layers/mod.rs`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/pcs/src/keccak_layers/mod.rs)
at Ziren 0d7c47dc. `check.py` compares the digests of the pinned line ranges (`LAYERS`).

* `RC` and `R`: the round constants and rotation offsets, L85-L119.
* `bit`, `parity`, `rcBit`: L121-L137.
* `piRhoSource`: the map `pi_rho_source`, L139-L154. Rust fills an array; the model gives the
  closed form, and `piRho_rust` checks it against every write of the Rust loop.
* `Layer`, `layers`, `Layer.degree`, `Layer.numInputs`, `Layer.numOutputs`: L156-L216.
* `xor` and `layerOut`: `xor` and `layer_outputs_with`, L218-L286. Rust pushes the outputs
  in the order `y`, `x`, `z`, so output `64 (5 y + x) + z` is bit `z` of lane `(x, y)`.
* `firstWeight` and `powWeight`: `first_layer_weights` and `powers`, L303-L329.

Inputs and outputs are indexed by natural numbers. A layer reads only the inputs below
`numInputs` (`layerOut_congr`). -/
namespace Ziren.Hash.Layers

/-- `RC`, L85-L110. -/
def RC : List Nat := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
  0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- `R[x][y]`, L113-L119. -/
def R : List (List Nat) := [
  [0, 36, 3, 41, 18],
  [1, 44, 10, 45, 2],
  [62, 6, 43, 15, 61],
  [28, 55, 25, 21, 56],
  [27, 20, 39, 8, 14]]

def rot (x y : Nat) : Nat := (R.getD x []).getD y 0

/-- Index of bit `z` of lane `(x, y)`. -/
def bit (x y z : Nat) : Nat := 64 * (5 * y + x) + z

/-- Index of bit `z` of column parity `x`. -/
def parity (x z : Nat) : Nat := 64 * x + z

/-- Bit `z` of the constant of round `4 i + t`: `(rc[4 i + t] >> z) & 1 == 1`. -/
def rcBit (t i z : Nat) : Bool := (RC.getD (4 * i + t) 0 >>> z) % 2 == 1

/-- `pi_rho_source`: the bit of `T` that rho and pi move to bit `z` of lane `(X, Y)`. The
lane `(x, y)` goes to `(y, 2 x + 3 y)`, so `x = X + 3 Y` and `y = X` modulo five. -/
def piRhoSource (k : Nat) : Nat :=
  let X := k / 64 % 5
  let Y := k / 320
  let z := k % 64
  let x := (X + 3 * Y) % 5
  bit x X ((z + 64 - rot x X) % 64)

/-- Every write `map[bit(y, (2x + 3y) % 5, z)] = bit(x, y, (z + 64 - R[x][y]) % 64)` of the
Rust loop agrees with `piRhoSource`. The targets of the writes cover all 1600 indices, since
`piRhoSource` is defined on all of them and each index `k < 1600` is the target of the write
for `x = (X + 3 Y) % 5` and `y = X`. -/
theorem piRho_rust : ∀ x < 5, ∀ y < 5, ∀ z < 64,
    piRhoSource (bit y ((2 * x + 3 * y) % 5) z) = bit x y ((z + 64 - rot x y) % 64) := by
  decide

/-- One layer sumcheck: `Chi t` is chi with iota, `Theta t` the XOR of theta, `Parity t`
the column parities of theta, all of round `t` of a row. -/
inductive Layer where
  | chi (t : Nat)
  | theta (t : Nat)
  | parity (t : Nat)
  deriving DecidableEq

/-- `layers()`: the twelve layers in proving order, from the output back to the committed
state: `Chi 3, Theta 3, Parity 3, Chi 2, …, Parity 0`. -/
def layers (k : Nat) : Layer :=
  match k % 3 with
  | 0 => .chi (3 - k / 3)
  | 1 => .theta (3 - k / 3)
  | _ => .parity (3 - k / 3)

def Layer.degree : Layer → Nat
  | .chi _ => 4
  | .theta _ => 3
  | .parity _ => 5

/-- Coefficients of one round message. -/
def Layer.messageLen (L : Layer) : Nat := L.degree + 2

def Layer.numInputs : Layer → Nat
  | .chi _ => 1606
  | .theta _ => 1926
  | .parity _ => 1606

def Layer.numOutputs : Layer → Nat
  | .chi _ => 1606
  | .theta _ => 1606
  | .parity _ => 1926

section Maps
variable {K : Type} [CommRing K]

/-- `xor(a, b) = a + b − 2ab`. -/
def xor (a b : K) : K := a + b - 2 * (a * b)

/-- The sum of the flags `i` whose round constant has bit `z`: the iota term. -/
def iotaSum (t z : Nat) (u : Nat → K) : K :=
  ((List.range 6).filter fun i => rcBit t i z).foldl (fun acc i => acc + u (1600 + i)) 0

/-- Output `o` of a layer on the inputs `u`: `layer_outputs_with` with the pinned `RC`. -/
def layerOut : Layer → (Nat → K) → Nat → K
  | .chi t, u, o =>
    if o < 1600 then
      let x := o / 64 % 5
      let y := o / 320
      let z := o % 64
      let b := fun x => u (piRhoSource (bit (x % 5) y z))
      let v := xor (b x) ((1 - b (x + 1)) * b (x + 2))
      if x = 0 ∧ y = 0 then xor v (iotaSum t z u) else v
    else u o
  | .theta _, u, o =>
    if o < 1600 then
      let x := o / 64 % 5
      let y := o / 320
      let z := o % 64
      let p := fun j => u (1600 + j)
      xor (u (bit x y z)) (xor (p (parity ((x + 4) % 5) z)) (p (parity ((x + 1) % 5) ((z + 63) % 64))))
    else u (o + 320)
  | .parity _, u, o =>
    if o < 1600 then u o
    else if o < 1920 then
      let x := (o - 1600) / 64
      let z := (o - 1600) % 64
      (List.range' 1 4).foldl (fun acc y => xor acc (u (bit x y z))) (u (bit x 0 z))
    else u (o - 320)

/-- The weights of the first layer: `γ^j 2^b` on bit `b` of output limb `j`, zero on the
flags. -/
def firstWeight (g : K) (o : Nat) : K := if o < 1600 then g ^ (o / 16) * 2 ^ (o % 16) else 0

/-- The weights `γ^i` of the later layers. -/
def powWeight (g : K) (i : Nat) : K := g ^ i

end Maps

/-! ## Facts about the model -/

/-- The outputs of layer `12 - n` from the inputs `u` of layer 11, the committed state bits
and flags: layers 11, 10, … applied in turn. -/
def above {K : Type} [CommRing K] : Nat → (Nat → K) → Nat → K
  | 0, u => u
  | n + 1, u => layerOut (layers (11 - n)) (above n u)

/-- The three layers of round `n`, from the bottom: parity, theta, chi. -/
theorem layers_round (n : Nat) (hn : n < 4) : layers (11 - 3 * n) = .parity n ∧
    layers (11 - (3 * n + 1)) = .theta n ∧ layers (11 - (3 * n + 2)) = .chi n := by
  interval_cases n <;> exact ⟨rfl, rfl, rfl⟩

theorem bit_lt {x y z : Nat} (hx : x < 5) (hy : y < 5) (hz : z < 64) : bit x y z < 1600 := by
  simp only [bit]; omega

theorem piRhoSource_lt (k : Nat) (hk : k < 1600) : piRhoSource k < 1600 := by
  simp only [piRhoSource]; exact bit_lt (by omega) (by omega) (by omega)

/-- The inputs of the later layer are the outputs of the earlier one. -/
theorem chain (k : Nat) (_hk : k + 1 < 12) : (layers k).numInputs = (layers (k + 1)).numOutputs := by
  have : k < 11 := by omega
  interval_cases k <;> rfl

section Congr
variable {K : Type} [CommRing K]

theorem iotaSum_congr {t z : Nat} {u u' : Nat → K} (h : ∀ i < 1606, u i = u' i) :
    iotaSum t z u = iotaSum t z u' := by
  unfold iotaSum
  apply List.foldl_ext
  intro acc i hi
  simp only [List.mem_filter, List.mem_range] at hi
  rw [h _ (by omega)]

/-- A layer reads only its inputs. -/
theorem layerOut_congr (L : Layer) {u u' : Nat → K} (h : ∀ i < L.numInputs, u i = u' i)
    (o : Nat) (ho : o < L.numOutputs) : layerOut L u o = layerOut L u' o := by
  cases L with
  | chi t =>
    simp only [Layer.numInputs, Layer.numOutputs] at h ho
    simp only [layerOut]
    split_ifs with h1 h2
    · have hb : ∀ x, u (piRhoSource (bit (x % 5) (o / 320) (o % 64))) =
          u' (piRhoSource (bit (x % 5) (o / 320) (o % 64))) := fun x =>
        h _ ((piRhoSource_lt _ (bit_lt (Nat.mod_lt _ (by norm_num)) (by omega)
          (Nat.mod_lt _ (by norm_num)))).trans (by norm_num))
      simp only [hb, iotaSum_congr h]
    · have hb : ∀ x, u (piRhoSource (bit (x % 5) (o / 320) (o % 64))) =
          u' (piRhoSource (bit (x % 5) (o / 320) (o % 64))) := fun x =>
        h _ ((piRhoSource_lt _ (bit_lt (Nat.mod_lt _ (by norm_num)) (by omega)
          (Nat.mod_lt _ (by norm_num)))).trans (by norm_num))
      simp only [hb]
    · exact h o ho
  | theta t =>
    simp only [Layer.numInputs, Layer.numOutputs] at h ho
    simp only [layerOut]
    split_ifs with h1
    · have hx : o / 64 % 5 < 5 := Nat.mod_lt _ (by norm_num)
      have hz : o % 64 < 64 := Nat.mod_lt _ (by norm_num)
      rw [h _ ((bit_lt hx (by omega) hz).trans (by norm_num)),
        h (1600 + parity ((o / 64 % 5 + 4) % 5) (o % 64)) (by simp only [parity]; omega),
        h (1600 + parity ((o / 64 % 5 + 1) % 5) ((o % 64 + 63) % 64)) (by simp only [parity]; omega)]
    · exact h _ (by omega)
  | parity t =>
    simp only [Layer.numInputs, Layer.numOutputs] at h ho
    simp only [layerOut]
    split_ifs with h1 h2
    · exact h o (by omega)
    · rw [h _ ((bit_lt (x := (o - 1600) / 64) (y := 0) (z := (o - 1600) % 64) (by omega) (by omega)
        (Nat.mod_lt _ (by norm_num))).trans (by norm_num))]
      apply List.foldl_ext
      intro acc y hy
      simp only [List.mem_range'_1] at hy
      rw [h _ ((bit_lt (x := (o - 1600) / 64) (z := (o - 1600) % 64) (by omega) (by omega)
        (Nat.mod_lt _ (by norm_num))).trans (by norm_num))]
    · exact h _ (by omega)

end Congr

end Ziren.Hash.Layers
