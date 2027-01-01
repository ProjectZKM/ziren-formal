import Projects.BitVMNode.Assert.Proofs

/-! From the assertion on Bitcoin to a run of the operator program. The
scripts compare the asserted `x_d` with a commitment to the three public
values, the constant with the one of the graph and the bitmap with the opened
acknowledgements. An accepted proof with that `x_d` is a run of the operator
model with these public values, for the graph of the constant. -/

set_option linter.deprecated false

open BitVM.Circuits
open BitVM.Circuits.Sha256 (Bytes sha256 sha256_length)
open BitVM.Circuits.Merkle (Collision)
open BitVM.Circuits.LightModel
open BitVM.Assert

namespace Composition.BitVM.Operator

/-- The array lengths of the inputs of the operator `main`. -/
def Typed (req : Request) : Prop :=
  req.graphId.length = 16 ∧ req.genesis.length = 32 ∧ req.gateway.length = 20 ∧
    req.initTxid.length = 32 ∧ (∀ x ∈ req.keys, x.length = 32) ∧ req.committed.length = 32 ∧
    ∀ t ∈ req.withdrawalPath, t.length = 32

instance (req : Request) : Decidable (Typed req) := by unfold Typed; infer_instance

/-- The assumption about the proof system for the operator program.
`accepts a` says that the 96-byte assertion `a = pi1.x | pi1.y | x_d` extends
by some `pi2` and `pi3` to a proof that the Groth16 verifier of the wrapper
accepts for the operator program, with `x_d` as the input that commits to the
public values. Such a proof attests a run of the operator model, and `x_d` is
the commitment of the scripts to the bytes that run commits. -/
structure Sound {PV Seq L : Type} (env : Env PV Seq L) (commit : Bytes → Bytes)
    (accepts : Bytes → Prop) : Prop where
  exec : ∀ a, accepts a → ∃ req hp cp sp spv out, propose env req hp cp sp spv = some out ∧
    segment 2 a = commit (publicValues out) ∧ Typed req

/-- The three committed values of a run are its inputs. -/
theorem propose_out {PV Seq L : Type} {env : Env PV Seq L} {req : Request} {hp cp sp : Proof PV}
    {spv : Spv} {out : OperatorOutput} (h : propose env req hp cp sp spv = some out) :
    out = ⟨req.committed,
      operatorConstant req.graphId req.genesis req.gateway req.initTxid req.keys, req.included⟩ := by
  simp only [propose, Option.bind_eq_bind, Option.bind_eq_some_iff, check_some, Option.pure_def,
    Option.some.injEq, exists_const] at h
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h
  rfl

/-- An accepted assertion that the pubin-disprove leaf cannot contest. The
guest public input `p` that the operator signed is the committed output of a
run of the operator model for the graph of the setup, and the bitmap of that
run has the bit of every watchtower whose acknowledgement preimage is in
`pre`. The alternatives are a collision of SHA-256 or of the commitment. -/
theorem undisputed {K S PV Seq L : Type} {env : Env PV Seq L} {P : Prims K S} {s : Setup K}
    (sized : s.Sized) {accepts : Bytes → Prop} (sound : Sound env P.commit accepts)
    {a p : Bytes} {pre : List Bytes} (hacc : accepts a)
    (clean : disputable P s.constant s.hashlocks p a pre = false) :
    Collision sha256 ∨ Collision P.commit ∨
      ∃ req hp cp sp spv out, propose env req hp cp sp spv = some out ∧ Typed req ∧
        p = publicValues out ∧
        req.graphId = s.graphId ∧ req.genesis = s.genesis ∧ req.gateway = s.gateway ∧
        req.initTxid = s.initTxid ∧ req.keys = s.keys ∧
        ∀ i < s.hashlocks.length, i < 256 →
          P.hash160 (pre.getD i []) = s.hashlocks.getD i [] → out.included.testBit i = true := by
  obtain ⟨req, hp, cp, sp, spv, out, hrun, hxd, typed⟩ := sound.exec a hacc
  obtain ⟨hconst, hcommit, hbits⟩ := (disputable_false P _ _ _ _ _).mp clean
  by_cases e : p = publicValues out
  swap
  · exact .inr (.inl ⟨p, publicValues out, e, hcommit.symm.trans hxd⟩)
  have ho := propose_out hrun
  have hb : out.best.length = 32 := by rw [ho]; exact typed.2.2.2.2.2.1
  have hc : out.constant.length = 32 := by rw [ho]; exact sha256_length _
  obtain ⟨_, p1, p2⟩ := publicValues_parts out hb hc
  have hk : operatorConstant req.graphId req.genesis req.gateway req.initTxid req.keys =
      operatorConstant s.graphId s.genesis s.gateway s.initTxid s.keys := by
    have : out.constant = s.constant := by rw [← p1, ← e, hconst]
    rw [ho] at this
    exact this
  rcases Operator.constant_inj ⟨typed.1, typed.2.1, typed.2.2.1, typed.2.2.2.1, typed.2.2.2.2.1⟩
    sized hk with hcol | ⟨e1, e2, e3, e4, e5⟩
  · exact .inl hcol
  refine .inr (.inr ⟨req, hp, cp, sp, spv, out, hrun, typed, e, e1, e2, e3, e4, e5,
    fun i hi h256 hopen => ?_⟩)
  have := hbits i hi hopen
  rwa [e, p2, mapBit_leBytes _ _ h256] at this

/-! ### A satisfiable instance -/

namespace Toy
open Watchtower.Toy

/-- Stand-in functions: SHA-256 for the commitment and for the hashlocks. -/
def prims : Prims Unit Unit := ⟨sha256, sha256, fun _ _ _ => true⟩

/-- The graph of the accepted request of `Operator.example_accepted`, with
one watchtower whose acknowledgement preimage is `[7]`. -/
def setup : Setup Unit :=
  { graphId := graph, genesis := CommitChain.toyTxid commitTx, gateway := gateway,
    initTxid := CommitChain.toyTxid initTx, keys := [List.replicate 32 1],
    hashlocks := [sha256 [7]], assertKey := (), pubinKey := () }

/-- The output of that run. -/
def out : OperatorOutput := ⟨Model.computeBlockHash block, setup.constant, 1⟩

/-- An assertion whose `x_d` commits to the output. -/
def assertion : Bytes := List.replicate 64 0 ++ sha256 (publicValues out)

/-- A proof system that accepts this one assertion is sound for the toy
environment. -/
theorem example_sound : Sound (env 7) prims.commit (· = assertion) := by
  refine ⟨fun a ha => ?_⟩
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp Operator.example_accepted
  have hout : o = out := by rw [propose_out ho]; rfl
  refine ⟨_, _, _, _, _, o, ho, ?_, by decide +kernel⟩
  rw [ha, hout]
  decide +kernel

/-- The premises of `undisputed` hold together: the setup has the array
lengths, and the leaf cannot contest the committed output with the opened
acknowledgement. With a bitmap that omits the watchtower it can. -/
theorem example_clean :
    setup.Sized ∧
    disputable prims setup.constant setup.hashlocks (publicValues out) assertion [[7]] = false ∧
    disputable prims setup.constant setup.hashlocks (publicValues { out with included := 0 })
      (List.replicate 64 0 ++ sha256 (publicValues { out with included := 0 })) [[7]] = true := by
  decide +kernel

end Toy

end Composition.BitVM.Operator
