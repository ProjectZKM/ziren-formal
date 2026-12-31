module

public import CompPoly.Fields.KoalaBear.Basic
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Bounds
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.KeyPaths

open Spec.Ziren zkm_recursion_circuit.machine

namespace Formal

open BuilderIR

/-- Symbolic execution preserves all register values and the ordered checks. -/
public theorem builder_lowering {A : Type} (ρ : A → KoalaBear.Field)
    (s : Store (Expr A)) (ops : List Instr) :
    run (Expr.eval ρ ∘ s) ops =
      (Expr.eval ρ ∘ (lower s ops).1, (lower s ops).2.map (Gate.map (Expr.eval ρ))) :=
  lower_correct ρ s ops

/-- The extracted register trace produces the checks used by the completion proof. -/
public theorem complete_replay (p : BoundaryValues KoalaBear.Field) (c : KoalaBear.Field) :
    (run (Expr.eval id ∘ completePorts p c) completeCode).2 =
      (assert_complete p c).map Gate.compare :=
  Proofs.Ziren.ZkmRecursionCircuit.complete_run p c

/-- Exact acceptance condition of the extracted local assertions in the
KoalaBear field. The caller supplies the completion flag. -/
public theorem assert_complete_iff (p : BoundaryValues KoalaBear.Field) (flag : KoalaBear.Field) :
    FeltAssertion.AllHold (assert_complete p flag) ↔
      flag = 0 ∨ (flag = 1 ∧ Complete p) :=
  Proofs.Ziren.ZkmRecursionCircuit.assert_complete_iff p flag

/-- The argument, the checked field and the committed field agree. The
statement mode publishes exactly the specified projection. -/
public theorem caller_commit (m : Caller) (p : Row KoalaBear.Field) :
    commit m p = published m p ∧ checkedFlag m p = p completionSlot ∧
      commit m p completionSlot = checkedFlag m p :=
  ⟨Proofs.Ziren.ZkmRecursionCircuit.commit_eq m p,
   Proofs.Ziren.ZkmRecursionCircuit.flag_eq m p⟩

/-- Exact condition for the local assertions together with a linked root guard. -/
public theorem root_complete_iff (m : Caller) (g : RootCheck) (p seen : Row KoalaBear.Field)
    (link : seen completionSlot = commit m p completionSlot) :
    FeltAssertion.AllHold (assert_complete (boundary p) (checkedFlag m p)) ∧ rootGuard g seen ↔
      checkedFlag m p = 1 ∧ Complete (boundary p) :=
  Proofs.Ziren.ZkmRecursionCircuit.root_complete_iff m g p seen link

/-- The operational completion checks and a linked root guard characterize the
published projection, its completion field and the checked pre-commit boundary. -/
public theorem root_replay_iff (m : Caller) (g : RootCheck) (p seen : Row KoalaBear.Field)
    (bits : Nat → KoalaBear.Field → Prop)
    (link : seen completionSlot = commit m p completionSlot) :
    (∀ c ∈ (run (Expr.eval id ∘ completePorts (boundary p) (checkedFlag m p))
      completeCode).2, Gate.holds bits c) ∧ rootGuard g seen ↔
      commit m p = published m p ∧ commit m p completionSlot = 1 ∧ Complete (boundary p) :=
  Proofs.Ziren.ZkmRecursionCircuit.root_replay_iff m g p seen bits link

variable (H : HashWords KoalaBear.Field)

/-- The extracted Shrink tail implements the public-value specification. -/
public theorem shrink_iff (m : DigestMode) (key : Option (Digest KoalaBear.Field))
    (p q : Row KoalaBear.Field) :
    shrinkChecks H m key p ∧ q = shrinkCommit H m p ↔ Shrink H m key p q :=
  Proofs.Ziren.ZkmRecursionCircuit.shrink_iff H m key p q

/-- Every accepted output preserves the root statement and carries the
correct digest for its mode. -/
public theorem shrink_valid (m : DigestMode) (key : Option (Digest KoalaBear.Field))
    (p q : Row KoalaBear.Field) (h : shrinkChecks H m key p ∧ q = shrinkCommit H m p) :
    q completionSlot = 1 ∧ rootWords q = rootWords p ∧ stored q = H (outputWords m q) :=
  Proofs.Ziren.ZkmRecursionCircuit.shrink_valid H m key p q ((shrink_iff H m key p q).mp h)

/-- A consumer that recomputes the reduce digest sees the complete checked
row, conditional on digest transport and binding for these two inputs. -/
public theorem compose_shrink (m : DigestMode) (reduce : m ≠ .root)
    (key : Option (Digest KoalaBear.Field)) (p seen : Row KoalaBear.Field)
    (localChecks : FeltAssertion.AllHold (assert_complete (boundary p) (checkedFlag .reduce p)))
    (emitted : stored p = callerDigest H .reduce p)
    (digestLink : stored (commit .reduce p) = stored seen)
    (binding : H (reduceWords p) = H (reduceWords seen) → reduceWords p = reduceWords seen)
    (checks : shrinkChecks H m key seen) :
    seen = p ∧ checkedFlag .reduce p = 1 ∧ Complete (boundary p) ∧
      Shrink H m key p (shrinkCommit H m seen) :=
  Proofs.Ziren.ZkmRecursionCircuit.compose_shrink H m reduce key p seen
    localChecks emitted digestLink binding checks

variable (k : Digest KoalaBear.Field) (flag : KoalaBear.Field)

/-- Equivalence of the extracted fold and ordered segment composition. -/
public theorem compose_iff (out : Summary KoalaBear.Field) (xs : List (Row KoalaBear.Field)) :
    composeFold H k flag out xs ↔ Compose summary H k flag out xs :=
  Proofs.Ziren.ZkmRecursionCircuit.compose_iff k flag H out xs

/-- Successful composition and a linked Shrink force the original flag to
one and establish the segment checks and the final publication rule. -/
public theorem compress_shrink (m : DigestMode) (reduce : m ≠ .root)
    (xs : List (Row KoalaBear.Field)) (r seen : Row KoalaBear.Field)
    (fold : composeFold H k flag (summary r) xs)
    (checks : FeltAssertion.AllHold (assert_complete (boundary (reduceRow H r)) flag))
    (link : stored (commit .reduce (reduceRow H r)) = stored seen)
    (binding : H (reduceWords (reduceRow H r)) = H (reduceWords seen) →
      reduceWords (reduceRow H r) = reduceWords seen)
    (shrink : shrinkChecks H m (some k) seen) :
    flag = 1 ∧ Compose summary H k flag (summary r) xs ∧
    seen = reduceRow H r ∧ Complete (boundary seen) ∧
    Shrink H m (some k) seen (shrinkCommit H m seen) :=
  Proofs.Ziren.ZkmRecursionCircuit.compress_shrink k flag H m reduce xs r seen
    fold checks link binding shrink

variable (C : CompressPair KoalaBear.Field) (root : Digest KoalaBear.Field)
  (paths : List (KeyPath KoalaBear.Field)) (values keys : List (Digest KoalaBear.Field))

/-- A batch of aligned paths checks its leaf values and, when enabled,
compares those leaves with the supplied verification key digests. -/
public theorem keys_iff (enabled : Bool) (hv : paths.length = values.length)
    (hk : paths.length = keys.length) :
    keyChecks C enabled root paths values keys ↔ KeyBatch C enabled root paths values keys :=
  Proofs.Ziren.ZkmRecursionCircuit.keys_iff C enabled root paths values keys hv hk

/-- Every expected key digest opens to the supplied root in the enabled mode. -/
public theorem keys_open (hv : paths.length = values.length) (hk : paths.length = keys.length)
    (ok : keyChecks C true root paths values keys) :
    List.Forall₂ (fun path key => keyRootOf C path key = root) paths keys :=
  Proofs.Ziren.ZkmRecursionCircuit.keys_open C root paths values keys hv hk ok

/-- The decomposition constraints admit exactly the 16-bit shard numbers. -/
public theorem shard_iff (x : KoalaBear.Field) : shardChecks x ↔ bits 16 x :=
  Proofs.Ziren.ZkmRecursionCircuit.shard_iff x

/-- The lookup slack has a witness exactly when it has a 21-bit representation. -/
public theorem slack_iff (x : KoalaBear.Field) : slackChecks x ↔ bits 21 x :=
  Proofs.Ziren.ZkmRecursionCircuit.slack_iff x

/-- Given bounded child counts, the accepted parent count is the natural sum. -/
public theorem compose_units (out : Summary KoalaBear.Field) (xs : List (Row KoalaBear.Field))
    (bounded : ∀ p ∈ xs, (summary p).units.val ≤ 2080768)
    (ok : composeFold H k flag out xs) :
    out.units.val = (xs.map fun p => (summary p).units.val).sum ∧
    out.units.val ≤ 2080768 :=
  Proofs.Ziren.ZkmRecursionCircuit.compose_units H k flag out xs bounded ok

end Formal
