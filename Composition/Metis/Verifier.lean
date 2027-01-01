import Composition.Metis.Settlement
import Projects.ZkmContracts.Model

/-! Direct v2.1.0 verifiers as the last guard before the projected Accepted write. -/
open Aeneas Aeneas.Std Spec Metis.Bridge ZkmContracts zkm_recursion_gnark

namespace Metis.Wrapper
noncomputable section

variable (b : Backend) (f : Family) (sha : Digest)

def verified : Verifier := fun key values proof => run b f sha key values proof = .success

/-- Some false is the adapter's own refusal. None represents a reverted subcall. -/
def reply (r : Request) (proof : Blob) : Option Bool :=
  if r.values.proofConfigHash = r.adapter.proofConfigHash then
    match run b f sha r.adapter.aggregationVkey (adapterInput r.values r.adapter) proof with
    | .success => some true
    | .reverted => none
  else some false

/-- Parameters before this guard, including the parent, route and publication
    checks, must already hold. The state observes only the latest Accepted endpoint. -/
def gate : Lib.Execution.Model (Option Endpoint) (Request × Blob) :=
  ⟨fun _ cmd =>
    if reply b f sha cmd.1 cmd.2 = some true then some (some (endpoint cmd.1.values)) else none⟩

def nativeInputs (r : Request) : List Nat :=
  [uint r.adapter.aggregationVkey,
   packing.packBytes (digits (sha (serialize (rustPublic r.values ++ rustPrograms r.adapter.programs)))),
   vkRoot f]

theorem routed (r : Request) :
    let data := adapterInput r.values r.adapter
    data.length = 1024 ∧
    inputs f sha r.adapter.aggregationVkey data = nativeInputs f sha r ∧
    inputs f sha r.adapter.aggregationVkey data ≠ outerInputs sdkRoot sha r.adapter.aggregationVkey data := by
  obtain ⟨_, _, size, _, journal⟩ := layout r.values r.adapter
  dsimp only
  refine ⟨size, ?_, mt (root_condition _ _ _ _ _).mp (release f).2.2.2.1⟩
  rw [(root_condition _ _ _ _ _).mpr rfl, ← journal]
  rfl

theorem reply_iff (r : Request) (proof : Blob) :
    reply b f sha r proof = some true ↔
      adapterGuard r.values r.adapter ∧
      verified b f sha r.adapter.aggregationVkey (adapterInput r.values r.adapter) proof := by
  rw [guard_iff]
  unfold reply verified
  cases run b f sha r.adapter.aggregationVkey (adapterInput r.values r.adapter) proof <;>
    split <;> simp_all

theorem passes (r : Request) (proof : Blob) :
    reply b f sha r proof = some true ↔
      adapterGuard r.values r.adapter ∧ proof.take 4 = selector f ∧
      Valid b f (proof.drop 4) (nativeInputs f sha r) := by
  rw [reply_iff, verified, run_iff, ← (root_condition _ _ _ _ _).mpr rfl, (routed f sha r).2.1]

theorem commit (before : Option Endpoint) (r : Request) (proof : Blob) :
    let result := (gate b f sha).run before [(r, proof)]
    (result.ok = true ↔ adapterGuard r.values r.adapter ∧ proof.take 4 = selector f ∧
      Valid b f (proof.drop 4) (nativeInputs f sha r)) ∧
    (result.ok = true → result.state = some (endpoint r.values)) ∧
    (result.ok = false → result.state = before) := by
  dsimp only
  refine ⟨?_, ?_, (gate b f sha).rollback before _⟩
  · rw [Lib.Execution.Model.singleton, ← passes]
    unfold gate
    dsimp only
    split <;> simp_all
  · rw [Lib.Execution.Model.singleton]
    unfold gate
    dsimp only
    split <;> simp

/-- A backend assumption under the *contract's* VK root. It is deliberately
    parameterized by the key and issued guest journals. -/
def Issuance (key : Bytes) (issued : Journal → Prop) : Prop :=
  ∀ data body, Valid b f body (outerInputs (vkRoot f) sha key data) →
    ∃ j, issued j ∧ guestInput j.values j.programs = data

theorem binding (key : Bytes) (issued : Journal → Prop) (h : Issuance b f sha key issued) :
    SoundFor (verified b f sha) key issued := by
  intro data proof success
  exact h data (proof.drop 4) ((run_iff _ _ _ _ _ _).mp success).2

theorem accepted (key : Bytes) (issued : Journal → Prop) (h : Issuance b f sha key issued)
    (r : Request) (proof : Blob) (approved : r.adapter.aggregationVkey = key)
    (ok : reply b f sha r proof = some true) :
    ∃ j, issued j ∧ Bound key j r ∧ j.values = r.values ∧ j.programs = r.adapter.programs ∧
      endpoint j.values = endpoint r.values := by
  obtain ⟨guards, success⟩ := (reply_iff _ _ _ _ _).mp ok
  obtain ⟨j, valid, bound⟩ := from_verifier (verified b f sha) key issued r proof
    (binding b f sha key issued h) approved guards success
  obtain ⟨_, values, programs, _⟩ := bound_fields _ _ _ bound
  exact ⟨j, valid, bound, values, programs, congrArg endpoint values⟩

end
end Metis.Wrapper
