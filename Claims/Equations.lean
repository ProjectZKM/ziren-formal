module

public import Composition.Ziren.Equations
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.NativeValues

/-! Claims that a recursion program asserts the equations of the native verifier. -/
open Spec.Ziren Spec.Ziren.Shard Spec.Ziren.Jagged Spec.Ziren.Machine zkm_recursion_core
open zkm_recursion_core.compiler zkm_recursion_core.equations zkm_recursion_core.fraction
open Proofs.Ziren.ZkmRecursionCore Proofs.Ziren.ZkmRecursionCore.Equations Composition.Ziren
open zkm_recursion_circuit.shard zkm_pcs.shard_level
open Proofs.Ziren.ZkmRecursionCircuit

namespace Formal

section Program
variable {perm : (Fin 16 → Machine.Base) → Fin 16 → Machine.Base} {pv : Fin 8 → Machine.Base} {ρ : Nat → Block Machine.Base}
  {live : Arg → Prop}

/-- Register values on which the operations of a certified trace hold satisfy the equations of
LogUp, of the zerocheck and of the jagged reduction for the shard proof that the certificate
names. The constraint evaluations in them are the folds that the recursive verifier emits at the
opened columns, and the fractions are the native ones. Every quotient that the trace reads must be
constrained, which `program_checks` derives for a compiled program. -/
public theorem asserted_equations {c : Certificate} (ok : c.Checked)
    (holds : ∀ ir ∈ c.trace.irs, ir.holds perm pv ρ live)
    (read : ∀ i j, c.trace.reads i j = true → live (.reg (c.trace.reg i))) :
    Recursive omega c.members c.publics c.order (c.registers.map fun r => element (ρ r)) :=
  certificate_sound ok holds read

/-- If the tables of the chips pass the kernel check, the same register values satisfy the
equations with the native fold of the constraints. -/
public theorem asserted_native {c : Certificate} (ok : c.Checked)
    (tables : ∀ m ∈ c.members, m.tables.Checked) (holds : ∀ ir ∈ c.trace.irs, ir.holds perm pv ρ live)
    (read : ∀ i j, c.trace.reads i j = true → live (.reg (c.trace.reg i))) :
    Native omega c.members c.publics c.order (c.registers.map fun r => element (ρ r)) :=
  certificate_native ok tables holds read

/-- If the certificate also reads the heights, the value that the program computes as the height
of each chip is the one height that the native verifier accepts for the opened degree bits. -/
public theorem asserted_heights {c : Certificate} (ok : c.Checked) (heights : c.Heights)
    (holds : ∀ ir ∈ c.trace.irs, ir.holds perm pv ρ live)
    (read : ∀ i j, c.trace.reads i j = true → live (.reg (c.trace.reg i))) :
    Observed (c.registers.map fun r => element (ρ r)) :=
  certificate_observed ok heights holds read

end Program

/-- Satisfying, balanced rows of the recursion machine that carry a compiled program, fewer than
`2 ^ 26` instructions, give a memory on which every operation of the program holds. There every
shard proof with a certificate whose operations occur in the program passes the check of the
recursive verifier, the check of the native verifier if the tables of its chips are checked, and
has the native heights if the certificate reads them. -/
public theorem program_checks {prog : List Ir} {out : Output} (h : compile prog = some out)
    (small : out.ops.length < 2 ^ 26) (v : Nat → Machine.Base) (rows : List Row) (valid : ∀ r ∈ rows, r.Valid v)
    (balanced : Balanced rows) (same : (program rows).Perm out.program) :
    ∃ mem : Machine.Base → Block Machine.Base, (∀ ir ∈ prog, ir.holds hash (digest v) (out.values mem) out.live) ∧
      ∀ c : Certificate, c.Checked → (∀ ir ∈ c.trace.irs, ir ∈ prog) →
        (Equations.check c (out.values mem)).accepted omega ∧
        ((Equations.check c (out.values mem)).conforms → (Equations.check c (out.values mem)).native omega) ∧
        (c.Heights → Observed (Equations.check c (out.values mem)).data) :=
  Equations.checks_of_rows h small v rows valid balanced same

section Child
variable {E W : Type} [Field E]

/-- A child of the recursion machine whose values satisfy the equations of a program without
public lookups is accepted in the sense of the shard model. The transcript, the interface
`constraints` and the openings remain premises. The evaluations of its constraints and lookups
are those that the program computes. -/
public theorem child_accepted {ω : E} {ms : List Member} {order : List (Bool × Nat)} {d : Data E}
    (h : Recursive ω ms [] order d) (sorted : ∀ m ∈ ms, Equations.Sorted m) {F : Type}
    (rest : Interfaces F E W) (c : Child F (Shard.Witness E W)) (words : List F) {points : List Nat}
    {pcs : W} (proof : c.proof = Equations.witness ms d points pcs) (transcript : rest.transcript c words)
    (constraints : rest.constraints c)
    (openings : rest.openings c c.proof.zero.point
      (columns c.proof.insertionPoints (c.proof.chips.map Opened.chip))) :
    Accepted ω rest c words :=
  Equations.accepted h sorted rest c words proof transcript constraints openings

/-- The lookup fractions of such a child are those that `native_logup` takes as a premise, if the
chips of the program have the lookups of the recursion chips `names`. -/
public theorem child_evaluated (c : OrdinaryChild E) (x : Tape.Extra E) (names : List ChipName)
    {ms : List Member} {d : Data E} {points : List Nat} {pcs : Opening E}
    (proof : c.proof = Equations.witness ms d points pcs) (named : Equations.Named names ms)
    (size : d.openings.length = ms.length) (alpha : x.alpha = d.α) (betas : x.betas = d.seeds)
    (seeds : d.seeds.length = seedDim) : Lookups.Evaluated (fun _ => names) (fun _ => x) c :=
  Equations.evaluated c x names proof named size alpha betas seeds

end Child

section Observed
variable {E : Type} [Field E]

/-- For every child whose observed heights are native and whose outer reduction has rounds of three
coefficients there is a native proof with the same values: heights that pass the native
comparison with the opened degrees, and round values that pass the native checks. On it the
native verifier, reading its own heights and interpolating its own coefficients, sends the same
steps through the challenger as the recursive verifier, from the key to the samples before WHIR. -/
public theorem native_values (two : (2 : E) ≠ 0) (n : Nat) (bound : n < 64) (k : Fin 249)
    (x : Tape.Extra E) (c : OrdinaryChild E) (heights : NativeValues.Heights n x c)
    (three : ∀ r ∈ c.proof.pcs.sumcheck.outer.rounds, r.coeffs.length = 3) (y claim : E)
    (rounds : RoundEquations y claim c.proof.pcs.sumcheck.outer.rounds) :
    ∃ w : NativeValues.View E,
      NativeValues.nativeSteps nativeCaller nativeOrder k x c w =
        Proofs.Ziren.ZkmRecursionCircuit.Tape.program tapeOrder k x c ∧
      NativeValues.NativeRounds y claim w.rounds ∧
      List.Forall₂ (fun h (o : Shard.Opened E) => h.1 ≤ 2 ^ n ∧ o.chip.degree = heightBits h.1 (n + 1))
        w.chips c.proof.chips :=
  NativeValues.native_view two n bound k x c heights three y claim rounds

/-- The native verifier observes any three coefficients for exactly one choice of the round
values, accepts the round for the same claims as the recursive verifier, and continues with the
value of the observed polynomial. -/
public theorem native_round (two : (2 : E) ≠ 0) :
    (∀ c0 c1 c2 : E, ∃ p : E × E × E, NativeValues.observed p = [c0, c1, c2] ∧
      ∀ q, NativeValues.observed q = [c0, c1, c2] → q = p) ∧
    ∀ (p : E × E × E) (x : E),
      powers 0 0 (NativeValues.observed p) + powers 1 0 (NativeValues.observed p) = p.1 + p.2.1 ∧
      roundValue p.1 p.2.1 p.2.2 x = powers x 0 (NativeValues.observed p) :=
  ⟨NativeValues.observed_bijective two, fun p x =>
    ⟨NativeValues.round_claim two p, NativeValues.round_value two p x⟩⟩

end Observed

end Formal
