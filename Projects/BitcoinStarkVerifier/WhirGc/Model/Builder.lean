import Projects.BitcoinStarkVerifier.WhirGc.Generated.Builder

/-! The circuit under construction. The builder numbers its wires in order of
creation, and wires 0 and 1 carry the constants. -/
namespace BitcoinTape

/-- What drives a wire above the constants. An input keeps the bit supplied by
`set_input`. -/
inductive Item where
  | input (out : Nat) (bit : Bool)
  | gate (g : Gate)

/-- The next unused wire and the driven wires, newest first. -/
structure Build where
  next : Nat
  items : List Item

def Build.empty : Build := ⟨2, []⟩

/-- An assignment agrees with the constants, the input bits and every gate. -/
def Build.Holds (s : Build) (v : Nat → Bool) : Prop :=
  v 0 = false ∧ v 1 = true ∧ ∀ i ∈ s.items, match i with
    | .input o b => v o = b
    | .gate g => v g.out = g.op.eval (v g.x) (v g.y)

/-- A computation that extends the circuit. -/
def M (α : Type) := Build → α × Build

instance : Monad M where
  pure a s := (a, s)
  bind m f s := match m s with
    | (a, s) => f a s

/-- An input wire with its bit. -/
def fresh (b : Bool) : M Nat := fun s => (s.next, ⟨s.next + 1, .input s.next b :: s.items⟩)

/-- Drive a new wire. -/
def emitGate (op : Op) (x y : Nat) : M Nat := fun s =>
  (s.next, ⟨s.next + 1, .gate ⟨op, x, y, s.next⟩ :: s.items⟩)

/-- The outcome of the comparisons with wires 0 and 1 and between the operands. -/
def Pair.of : Nat → Nat → Pair
  | 0, 0 => .zeroZero
  | 0, 1 => .zeroOne
  | 0, _+2 => .zeroWire
  | 1, 0 => .oneZero
  | 1, 1 => .oneOne
  | 1, _+2 => .oneWire
  | _+2, 0 => .wireZero
  | _+2, 1 => .wireOne
  | x+2, y+2 => if x = y then .same else .distinct

/-- Request a gate and return the wire that carries its value. -/
def request (op : Op) (x y : Nat) : M Nat :=
  match fold op (Pair.of x y) with
  | .zero => pure 0
  | .one => pure 1
  | .left => pure x
  | .right => pure y
  | .gate => emitGate op x y

/-- Request every gate of a recorded list. `wires` maps the wires of the list
to host wires and grows by one entry for each request. -/
def requests (wires : Array Nat) : List Gate → M (Array Nat)
  | [] => pure wires
  | g :: gs => do
    let w ← request g.op (wires.getD g.x 0) (wires.getD g.y 0)
    requests (wires.push w) gs

/-- Build a recorded gadget on the given operand wires. -/
def place (c : Circuit) (ws : List Nat) : M (List Nat) := do
  let wires ← requests (#[0, 1] ++ ws) c.gates
  pure (c.out.map (wires.getD · 0))

end BitcoinTape
