-- Generated from Ziren's key verifier and Select chip by Projects/Ziren/ZkmRecursionCircuit/extractor/complete.py.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.KeyPaths
public import Mathlib.Algebra.Field.Basic

@[expose] public section

namespace zkm_recursion_circuit.machine
open Spec.Ziren

variable {F : Type} [Field F] (C : CompressPair F)

def selectChain (node : Digest F) (step : Bool × Digest F) : Digest F :=
  let bit : F := if step.1 then 1 else 0
  let sibling := step.2
  C (fun i => bit * sibling i + (1 - bit) * node i)
    (fun i => bit * node i + (1 - bit) * sibling i)

def pathDigest (p : KeyPath F) (value : Digest F) : Digest F :=
  (p.index.reverse.zip p.siblings).foldl (selectChain C) value

def comparedKey (enabled : Bool) (expected value : Digest F) : Digest F :=
  match enabled with
  | true => expected
  | false => value

def keyChecks (enabled : Bool) (root : Digest F) (paths : List (KeyPath F))
    (values keys : List (Digest F)) : Prop :=
  ∀ item ∈ (paths.zip values).zip keys,
    (∀ i, pathDigest C item.1.1 item.1.2 i = root i) ∧
    (∀ i, comparedKey enabled item.2 item.1.2 i = item.1.2 i)

end zkm_recursion_circuit.machine
