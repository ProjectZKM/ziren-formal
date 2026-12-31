module

public import Mathlib.Algebra.Field.Basic

@[expose] public section

namespace Spec.Ziren

abbrev Lanes (F : Type) := Fin 16 → F
abbrev Permute (F : Type) := Lanes F → Lanes F

inductive Request (F : Type) where
  | observe (value : F)
  | sample

structure Duplex (F : Type) where
  lanes : Lanes F
  pending : List F
  ready : List F

variable {F : Type} [Field F] (π : Permute F)

def initial : Duplex F := ⟨fun _ => 0, [], []⟩

/-- A pure squeeze permutes the current state. An absorb replaces the
rate, pads it with zeros and adds the length to the first capacity lane. -/
def absorb (s : Duplex F) : Lanes F := fun i =>
  if s.pending.isEmpty then s.lanes i
  else if i.val < 8 then s.pending[i.val]?.getD 0
  else if i.val = 8 then s.lanes i + s.pending.length else s.lanes i

def refresh (s : Duplex F) : Duplex F :=
  let lanes := π (absorb s)
  ⟨lanes, [], ((List.ofFn lanes).take 8).reverse⟩

/-- The specification lists available outputs in sampling order. -/
def hostStep (s : Duplex F) : Request F → Duplex F × Option F
  | .observe x =>
    let next : Duplex F := ⟨s.lanes, s.pending ++ [x], []⟩
    (if next.pending.length = 8 then refresh π next else next, none)
  | .sample =>
    let next := if !s.pending.isEmpty || s.ready.isEmpty then refresh π s else s
    (⟨next.lanes, next.pending, next.ready.tail⟩, next.ready.head?)

def runDuplex (step : Duplex F → Request F → Duplex F × Option F)
    (s : Duplex F) : List (Request F) → Duplex F × List F
  | [] => (s, [])
  | req :: reqs =>
    let (next, output) := step s req
    let (final, tail) := runDuplex step next reqs
    (final, output.toList ++ tail)

end Spec.Ziren
