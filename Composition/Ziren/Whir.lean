module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.WhirRounds
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Mixing
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Linked

@[expose] public section
open Spec.Ziren Spec.Ziren.Whir Spec.Ziren.Jagged zkm_recursion_circuit.whir
open Proofs.Ziren.ZkmRecursionCircuit.Whir

namespace Composition.Ziren.Whir
variable {E : Type} [Field E] (h : Hashing E) (gen : Nat → Base)

/-- Connect the component checks with a growing buffer of consumed challenges.
    The last query reads the suffix of that buffer. Intermediate rounds consume
    the previous oracle before installing their own commitment. -/
def run (n : Nat) (tr : Schedule E) :
    List (Layer E) → Source → Nat → List E → E → List (Term E) → Prop
  | [], src, rate, fr, claim, terms =>
    let all := fr ++ tr.messages.map Message.challenge
    let rs := all.drop (all.length - tr.messages.length)
    ∃ y answers,
      foldMessages y claim tr.messages ∧
      verifyQueries h src tr.lambda (gen (n - all.length + rate)) tr.finalLog
        rs (some tr.poly) tr.openings answers ∧
      terminalCheck n tr.finalLog all tr.poly terms y
  | l :: ls, src, rate, fr, claim, terms =>
    let rs := l.messages.map Message.challenge
    let all := fr ++ rs
    let rem := n - all.length
    ∃ y answers,
      foldMessages y claim l.messages ∧
      verifyQueries h src tr.lambda (gen (rem + rate)) rem rs none l.openings answers ∧
      let s := mix rem l.rho y terms l.ood answers
      run n tr ls (.folded l.nextRoot) l.nextRate all s.claim s.terms

def checkBatch (tr : Schedule E) (roots : List (Digest Base)) (point : List E)
    (batches : List (List E)) : Prop :=
  roots.length = batches.length ∧ LayoutOK point.length tr ∧
  run h gen point.length tr tr.layers (.initial roots (batches.map List.length))
    tr.firstRate [] (batch tr.lambda 1 0 batches.flatten) [⟨.lagrange, point, 1, point.length⟩]

def checkBatches (admitTrace : Transcript E) : OpenBatches E :=
  fun roots point batches =>
    ∃ tr, admitTrace roots point batches tr ∧ checkBatch h gen tr roots point batches

theorem run_iff (n : Nat) (tr : Schedule E) (ls : List (Layer E))
    (src : Source) (rate : Nat) (fr : List E) (claim : E) (ts : List (Term E))
    (dim : n = (folds tr.layers tr.messages).length + tr.finalLog)
    (history : fr ++ folds ls tr.messages = folds tr.layers tr.messages) :
    run h gen n tr ls src rate fr claim ts ↔ Rounds h gen n tr ls src rate claim ts := by
  induction ls generalizing src rate fr claim ts with
  | nil =>
    have complete : fr ++ tr.messages.map Message.challenge = folds tr.layers tr.messages := by
      simpa [folds] using history
    have suffix :
        (fr ++ tr.messages.map Message.challenge).drop
          ((fr ++ tr.messages.map Message.challenge).length - tr.messages.length) =
            tr.messages.map Message.challenge := by
      rw [List.length_append, List.length_map, Nat.add_sub_cancel, List.drop_left]
    rw [complete] at suffix
    have d : n - (folds tr.layers tr.messages).length = tr.finalLog := by omega
    simp only [run, Rounds, messages_iff, queries_iff, terminal_iff, suffix, complete, d]
  | cons l ls ih =>
    have more : (fr ++ l.messages.map Message.challenge) ++ folds ls tr.messages =
        folds tr.layers tr.messages := by
      simpa [folds, List.append_assoc] using history
    have d : n - (fr ++ l.messages.map Message.challenge).length =
        (folds ls tr.messages).length + tr.finalLog := by
      rw [← more, List.length_append] at dim
      omega
    simp only [run, Rounds, d, messages_iff, queries_iff, mix_eq, mixed]
    exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => ih _ _ _ _ _ more

theorem batch_iff (tr : Schedule E) (roots : List (Digest Base)) (point : List E)
    (bs : List (List E)) :
    checkBatch h gen tr roots point bs ↔ Batch h gen tr roots point bs := by
  have initial := batch_eq tr.lambda 0 0 bs.flatten
  rw [pow_zero, zero_add] at initial
  unfold checkBatch Batch
  rw [initial]
  exact and_congr_right fun _ => and_congr_right fun shape =>
    run_iff h gen _ _ _ _ _ _ _ _ shape.1 (List.nil_append _)

theorem batches_eq (admitTrace : Transcript E) :
    checkBatches h gen admitTrace = Batches h gen admitTrace := by
  funext roots p bs
  apply propext
  simp only [checkBatches, Batches, batch_iff]

open Spec.Ziren.Shard zkm_recursion_circuit.machine zkm_recursion_circuit.shard
open zkm_recursion_circuit.jagged

/-- The same raw roots, stack point and batch drive interpolation and the WHIR equations.
    The two callers have separate transcript relations. -/
theorem programs (n : Fin 249) (k : Digest Base) (auth : Admission Base)
    (ω : E) (root : IsPrimitiveRoot ω 16) (groups : List E → List (List E))
    (ordered : ∀ xs, (groups xs).flatten = xs) (l r : Remaining E)
    (lv rv : Transcript E) (sn : Fin 249) (sa : Admission Base)
    (kind : ShrinkKind) (cs : List (OrdinaryChild E))
    (flag : Base) (acc compressed : Row Base) (c : OrdinaryChild E) (out : Row Base)
    (count : auth.paths.length = cs.length) (single : sa.paths.length = 1)
    (lc : ∀ child ∈ cs, Supported true child) (rc : Supported false c)
    (hc : compressProgram h.H h.C (checkShard ω (withOpenings l
      (checkOpening ⟨h.cast, true, h.H, h.C, checkBatches h gen lv⟩ groups ω))) n true k auth cs flag acc compressed)
    (hs : shrinkProgram h.H h.C (checkShard ω (withOpenings r
      (checkOpening ⟨h.cast, false, h.H, h.C, checkBatches h gen rv⟩ groups ω))) sn true k sa kind c out)
    (link : stored compressed = stored c.row)
    (binding : h.H (reduceWords compressed) = h.H (reduceWords c.row) →
      reduceWords compressed = reduceWords c.row) :
    Children h.H h.C (Accepted ω (withOpenings l (ChecksOpening ⟨h.cast, true, h.H, h.C, Batches h gen lv⟩ ω)))
      n true k auth cs ∧
    Children h.H h.C (Accepted ω (withOpenings r (ChecksOpening ⟨h.cast, false, h.H, h.C, Batches h gen rv⟩ ω)))
      sn true k sa [c] ∧
    flag = 1 ∧ Compose summary h.H k flag (summary acc) (cs.map Child.row) ∧
    c.row = compressed ∧ Complete (zkm_recursion_circuit.machine.boundary c.row) ∧
    Shrink h.H (expectedMode kind) (some k) c.row out ∧
    out completionSlot = 1 ∧ rootWords out = rootWords compressed ∧
    stored out = h.H (outputWords (expectedMode kind) out) := by
  rw [batches_eq] at hc hs
  exact Proofs.Ziren.ZkmRecursionCircuit.jagged_programs h.H h.C n k auth ω root groups ordered
    h.cast l r _ _ sn sa kind cs flag acc compressed c out count single lc rc hc hs link binding

end Composition.Ziren.Whir
