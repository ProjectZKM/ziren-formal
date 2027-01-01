import Composition.Metis.Verifier

/-! Direct Groth16 and Plonk wrappers for the Metis settlement adapter.
The hash primitive, proof backends, approved aggregation key and successful
execution of the preceding settlement guards are external inputs. -/
open Spec Metis.Bridge Metis.Wrapper ZkmContracts zkm_recursion_gnark
namespace Formal

/-- Both bundled verifying-key hashes agree. The third input of the released
    wrappers differs from the bundled root of the pinned Rust verifier. -/
theorem metis_release_constants (f : Family) :
    verifierHash f = sdkHash f ∧ (selector f).length = 4 ∧
    vkRoot f = vkRoot .groth16 ∧ vkRoot f ≠ sdkRoot ∧
    vkRoot f < packing.scalar ∧ sdkRoot < packing.scalar :=
  release f

/-- The mask is the outer packing of the same SHA-256 bytes. The aggregation
    key and the contract root occupy the first and last public inputs. -/
theorem metis_wrapper_inputs (f : Family) (sha : Digest) (r : Request) :
    let data := adapterInput r.values r.adapter
    data.length = 1024 ∧
    inputs f sha r.adapter.aggregationVkey data = nativeInputs f sha r ∧
    inputs f sha r.adapter.aggregationVkey data ≠ outerInputs sdkRoot sha r.adapter.aggregationVkey data ∧
    uint (sha data) &&& (2 ^ 253 - 1) = packing.packBytes (digits (sha data)) ∧
    packing.packBytes (digits (sha data)) < 2 ^ 253 := by
  obtain ⟨size, wire, mismatch⟩ := routed f sha r
  exact ⟨size, wire, mismatch, digest_encoding _⟩

/-- A nonempty, decoded SDK proof using the bundled verifier hash reaches
    the selected backend dispatch with the exact original suffix. -/
theorem metis_sdk_dispatch (b : Backend) (f : Family) (sha : Digest) (key : Bytes)
    (data body : Blob) (nonempty : body ≠ []) :
    run b f sha key data (sdkBytes f body) = dispatch b f body (inputs f sha key data) :=
  sdk_dispatch b f sha key data body nonempty

/-- At this last guard the accepted record advances exactly on success.
    Both an adapter refusal and a reverted verifier restore the old endpoint. -/
theorem metis_verifier_gate (b : Backend) (f : Family) (sha : Digest)
    (before : Option Endpoint) (r : Request) (proof : Blob) :
    let result := (gate b f sha).run before [(r, proof)]
    (result.ok = true ↔ adapterGuard r.values r.adapter ∧ proof.take 4 = selector f ∧
      Valid b f (proof.drop 4) (nativeInputs f sha r)) ∧
    (result.ok = true → result.state = some (endpoint r.values)) ∧
    (result.ok = false → result.state = before) :=
  commit b f sha before r proof

/-- Conditional on the actual contract root and the approved program, a
    positive adapter response identifies a journal with the same endpoint. -/
theorem metis_issued_checkpoint (b : Backend) (f : Family) (sha : Digest)
    (key : Bytes) (issued : Journal → Prop) (h : Issuance b f sha key issued)
    (r : Request) (proof : Blob) (approved : r.adapter.aggregationVkey = key)
    (ok : reply b f sha r proof = some true) :
    ∃ j, issued j ∧ Bound key j r ∧ j.values = r.values ∧ j.programs = r.adapter.programs ∧
      endpoint j.values = endpoint r.values :=
  accepted b f sha key issued h r proof approved ok

end Formal
