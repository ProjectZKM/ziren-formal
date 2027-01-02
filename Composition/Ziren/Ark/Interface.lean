module

public import ArkLib.ProofSystem.Whir.Instances.ACFY24

/-!
# The ArkLib interface this repository relies on

These examples replace the text pins of the former `tools/arklib_bridge.py`. They fail to
compile if ArkLib changes the constructors of `ACFY24Params` or `ACFY24Cert`, the clauses of
`ACFY24Cert.Secure`, or the statements of the soundness theorems in a way that matters here.
`#print axioms` of every theorem used is part of the audit in `tests/Audit.lean`.
-/

open Whir Whir.ACFY24 Domain FiberChart Interactive Interactive.Choreo Interaction OracleComp PFunctor CompPoly

namespace Composition.Ziren.Ark.Interface

variable {F : Type} [Field F]

example {k c n : ℕ} (D : SmoothCosetFftDomain (k + n) F) (t : ℕ) : ACFY24Params F k c n :=
  .close D t

example {k k' c' n n' : ℕ} (D : SmoothCosetFftDomain (k + n) F) (s t : ℕ)
    (rest : ACFY24Params F k' c' n') : ACFY24Params F k (k' + c') n :=
  .level D ⟨s, t⟩ rest

example {k c n : ℕ} (D : SmoothCosetFftDomain (k + n) F) (t A L : ℕ) :
    (ACFY24Cert.close A L : ACFY24Cert (.close (k := k) (c := c) (n := n) D t)).Secure ↔
      c ≤ n ∧ ListBoundCert (2 ^ n) (2 ^ c - 1) A L := Iff.rfl

example {k k' c' n n' : ℕ} (D : SmoothCosetFftDomain (k + n) F) (p : ACFY24LevelParams)
    (rest : ACFY24Params F k' c' n') (A L : ℕ) (cs : ACFY24Cert rest) :
    (ACFY24Cert.level A L cs : ACFY24Cert (.level D p rest)).Secure ↔
      k' + c' ≤ n ∧ ListBoundCert (2 ^ n) (2 ^ (k' + c') - 1) A L ∧
        (p.ood = 0 → cs.list ≤ 1) ∧ cs.Secure := Iff.rfl

variable [Fintype F] [DecidableEq F] [SampleableType F]

example {k c n : ℕ} (P : ACFY24Params F k c n) (cs : ACFY24Cert P) (h : cs.Secure) :
    (oracleVerifier (acfy24Whir P)).rbrKnowledgeSoundness
      (whirInRel (foldedCode P.domain c) k cs.thr)
      (whirOutRel (acfy24WhirSpec P).close.terminalMode)
      (whirRbrError (acfy24WhirSpec P) (acfy24WhirBounds P cs) (acfy24WhirErrors P cs)) :=
  acfy24_rbrKnowledgeSoundness P cs h

example {k c n : ℕ} (P : ACFY24Params F k c n) (cs : ACFY24Cert P) :
    acfy24ErrorSum P cs ≤ acfy24ErrorBound P cs :=
  acfy24ErrorSum_le P cs

end Composition.Ziren.Ark.Interface
