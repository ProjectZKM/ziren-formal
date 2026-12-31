module

public import Projects.Ziren.ZkmRecursionCircuit.Generated.KeyPaths

open Spec.Ziren zkm_recursion_circuit.machine
namespace Proofs.Ziren.ZkmRecursionCircuit

variable {F : Type} [Field F] (C : CompressPair F)

private theorem select_eq (node : Digest F) (step : Bool × Digest F) :
    selectChain C node step = parent C step node := by
  rcases step with ⟨b, sibling⟩
  cases b <;> simp [selectChain, parent]

public theorem path_eq (p : KeyPath F) (value : Digest F) :
    pathDigest C p value = keyRootOf C p value := by
  have order : (p.index.zip p.siblings.reverse).reverse = p.index.reverse.zip p.siblings := by
    have h : p.index.length = p.siblings.reverse.length := by simp [p.aligned]
    simpa only [List.zip_eq_zipWith, List.reverse_reverse] using List.reverse_zipWith (f := Prod.mk) h
  unfold pathDigest keyRootOf
  rw [← order, List.foldl_reverse]
  simp_rw [select_eq]

omit [Field F] in
private theorem compare_eq (enabled : Bool) (key value : Digest F) :
    (∀ i, comparedKey enabled key value i = value i) ↔ (enabled = true → key = value) := by
  cases enabled <;> simp [comparedKey, funext_iff]

public theorem keys_iff (enabled : Bool) (root : Digest F) (paths : List (KeyPath F))
    (values keys : List (Digest F)) (hv : paths.length = values.length)
    (hk : paths.length = keys.length) :
    keyChecks C enabled root paths values keys ↔ KeyBatch C enabled root paths values keys := by
  induction paths generalizing values keys with
  | nil =>
    have valuesNil : values = [] := List.length_eq_zero_iff.mp hv.symm
    have keysNil : keys = [] := List.length_eq_zero_iff.mp hk.symm
    subst values keys
    simp [keyChecks, KeyBatch]
  | cons p ps ih =>
    cases values with
    | nil => simp at hv
    | cons v vs =>
      cases keys with
      | nil => simp at hk
      | cons k ks =>
        simp only [List.length_cons, Nat.succ.injEq] at hv hk
        rw [KeyBatch, ← ih vs ks hv hk]
        simp only [keyChecks, List.zip_cons_cons, List.forall_mem_cons, and_assoc,
          compare_eq, path_eq, funext_iff]

omit [Field F] in
private theorem batch_opens (root : Digest F) (paths : List (KeyPath F))
    (values keys : List (Digest F)) (ok : KeyBatch C true root paths values keys) :
    List.Forall₂ (fun path key => keyRootOf C path key = root) paths keys := by
  induction paths generalizing values keys with
  | nil =>
    cases values <;> cases keys <;> simp [KeyBatch] at ok
    exact .nil
  | cons p ps ih =>
    cases values <;> cases keys <;> simp only [KeyBatch] at ok
    obtain ⟨valid, bind, rest⟩ := ok
    exact .cons (by rw [bind trivial]; exact valid) (ih _ _ rest)

public theorem keys_open (root : Digest F) (paths : List (KeyPath F))
    (values keys : List (Digest F)) (hv : paths.length = values.length)
    (hk : paths.length = keys.length) (ok : keyChecks C true root paths values keys) :
    List.Forall₂ (fun path key => keyRootOf C path key = root) paths keys :=
  batch_opens C root paths values keys ((keys_iff C true root paths values keys hv hk).mp ok)

end Proofs.Ziren.ZkmRecursionCircuit
