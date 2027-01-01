-- Generated from the assertions of the pinned Normalize program.
module

public import Composition.Ziren.Normalize.Witness

@[expose] public section
namespace Composition.Ziren.Normalize
open Spec.Ziren BuilderIR

def assertions (x : Input) (w : Witness) : Prop :=
  (check bits (.compare (.eq (.mul (.input (w.first)) (.sub (.input (w.first)) (.imm 1))) (.imm 0)))) ∧
  (check bits (.compare (.eq (.mul (.input (w.first)) (.sub (.input (x.core 43)) (.imm 1))) (.imm 0)))) ∧
  (check bits (.compare (.ne (.mul (.sub (.imm 1) (.input (w.first))) (.input (x.core 43))) (.imm 1)))) ∧
  (check bits (.compare (.eq (.mul (.input (w.first)) (.sub (.input (x.core 40)) (.input (w.entry)))) (.imm 0)))) ∧
  (w.crossShard = true → ∀ i j : Fin 8, check bits (.compare (.eq (.mul (.input (w.first)) (.sub (.input (w.heads ⟨8 * i.val + j.val, by omega⟩)) (.input (w.origin ⟨j.val, by omega⟩)))) (.imm 0)))) ∧
  (∀ i : Fin 32, check bits (.compare (.eq (.mul (.input (w.first)) (.input (x.core ⟨45 + i.val, by omega⟩))) (.imm 0)))) ∧
  (∀ i : Fin 32, check bits (.compare (.eq (.mul (.input (w.first)) (.input (x.core ⟨109 + i.val, by omega⟩))) (.imm 0)))) ∧
  (x.cpu = false → check bits (.compare (.ne (.input (x.core 43)) (.imm 1)))) ∧
  (check bits (.compare (.eq (.input (x.core 43)) (.input (x.core 43))))) ∧
  (x.cpu = true → check bits (.compare (.eq (.input (x.core 44)) (.input (x.core 44))))) ∧
  (check bits (.compare (.eq (.input (x.core 40)) (.input (x.core 40))))) ∧
  (x.cpu = true → check bits (.compare (.ne (.input (x.core 40)) (.imm 0)))) ∧
  (x.cpu = true → check bits (.compare (.eq (.input (x.core 175)) (.add (.input (x.core 40)) (.imm 4))))) ∧
  (x.cpu = true → check bits (.compare (.eq (.input (x.core 176)) (.add (.input (x.core 41)) (.imm 4))))) ∧
  (x.cpu = false → check bits (.compare (.eq (.input (x.core 40)) (.input (x.core 41))))) ∧
  (x.cpu = false → check bits (.compare (.eq (.input (x.core 175)) (.input (x.core 176))))) ∧
  (check bits (.compare (.eq (.input (x.core 42)) (.imm 0)))) ∧
  (∀ i : Fin 32, check bits (.compare (.eq (.input (x.core ⟨45 + i.val, by omega⟩)) (.input (x.core ⟨45 + i.val, by omega⟩))))) ∧
  (∀ i : Fin 32, check bits (.compare (.eq (.input (x.core ⟨109 + i.val, by omega⟩)) (.input (x.core ⟨109 + i.val, by omega⟩))))) ∧
  (w.init = false → ∀ i : Fin 32, check bits (.compare (.eq (.input (x.core ⟨45 + i.val, by omega⟩)) (.input (x.core ⟨77 + i.val, by omega⟩))))) ∧
  (w.finalize = false → ∀ i : Fin 32, check bits (.compare (.eq (.input (x.core ⟨109 + i.val, by omega⟩)) (.input (x.core ⟨141 + i.val, by omega⟩))))) ∧
  (∀ i j : Fin 32, check bits (.compare (.eq (.mul (.input (x.core ⟨i.val, by omega⟩)) (.sub (.input (x.core ⟨j.val, by omega⟩)) (.input (x.core ⟨j.val, by omega⟩)))) (.imm 0)))) ∧
  (x.cpu = false → ∀ i : Fin 32, check bits (.compare (.eq (.input (x.core ⟨i.val, by omega⟩)) (.input (x.core ⟨i.val, by omega⟩))))) ∧
  (∀ i j : Fin 8, check bits (.compare (.eq (.mul (.input (x.core ⟨32 + i.val, by omega⟩)) (.sub (.input (x.core ⟨32 + j.val, by omega⟩)) (.input (x.core ⟨32 + j.val, by omega⟩)))) (.imm 0)))) ∧
  (x.cpu = false → ∀ i : Fin 8, check bits (.compare (.eq (.input (x.core ⟨32 + i.val, by omega⟩)) (.input (x.core ⟨32 + i.val, by omega⟩))))) ∧
  (check bits (.range 16 (.input (x.core 43)))) ∧
  (check bits (.compare (.eq (.input (x.core 42)) (.imm 0))))

end Composition.Ziren.Normalize
