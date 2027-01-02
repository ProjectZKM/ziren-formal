module

public import Projects.Ziren.ZkmRecursionCore.Proofs.Equations.Logup
public import Projects.Ziren.ZkmRecursionCircuit.Proofs.Reduction

@[expose] public section

/-! A program in which `reduction` finds its steps satisfies the equations of the jagged
reduction, up to the two values that other parts of the verifier supply. -/
namespace Proofs.Ziren.ZkmRecursionCore.Equations
open Spec.Ziren Spec.Ziren.Jagged zkm_recursion_core zkm_recursion_core.equations
open zkm_recursion_circuit.machine zkm_recursion_circuit.logup

variable {E : Type} [Field E] {e : Env} {v : Nat → E} (h : Valued e v)
include h

omit h in
theorem replay_sample {y claim : E} {point acc : List E} {rs : List (Round E)}
    (hc : Chain y claim rs) (hp : acc ++ rs.map Round.alpha = point) :
    replay false point y acc claim rs := by
  induction rs generalizing acc claim with
  | nil => exact ⟨by simpa using hp, hc⟩
  | cons r rs ih => exact ⟨hc.1, ih hc.2 (by simpa using hp)⟩

theorem sumcheck_sound (reversed : Bool) (s : Sum Nat) :
    Sound (equations.sumcheck reversed s : Look e Unit) fun _ =>
      PartialSumcheck reversed (v s.claim) (v s.value) (s.point.map v) (s.rounds.map (mapRound v)) := by
  refine Sound.bind (sound_guard _) fun _ hg => Sound.bind (rounds_sound h _ _ _) fun _ hr =>
    (equal_sound h _ _).mono fun _ hp => ?_
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hg
  refine (Proofs.Ziren.ZkmRecursionCircuit.sumcheck_iff ..).mp ⟨?_, by simpa using hg.2, ?_⟩
  · intro z
    have : s.rounds = [] := by simpa using z
    rw [this] at hg
    exact absurd hg.1 (by simp)
  · rw [← hp]
    cases reversed
    · exact replay_sample hr (by simp [mapRound, Function.comp_def])
    · exact replay_of hr (by simp [mapRound, Function.comp_def])

theorem reduction_sound (row : List E) (rs : List (Columns Nat)) (p : Reduction Nat) :
    Sound (equations.reduction rs p : Look e Unit) fun _ =>
      Reduced row (rs.map (mapColumns v)) (mapReduction v p) := by
  refine Sound.bind (sound_zero h) fun nul h0 => Sound.bind (sound_one h) fun one h1 => ?_
  have cells : (rs.flatMap fun r => r.cells ++ List.replicate r.pad nul).map v =
      entries (rs.map (mapColumns v)) := by
    rw [List.map_flatMap, entries, List.flatMap_map]
    refine List.flatMap_congr fun r _ => ?_
    simp [mapColumns, h0]
  generalize (rs.flatMap fun r => r.cells ++ List.replicate r.pad nul) = vs at cells
  refine Sound.bind (sound_guard _) fun _ hg => Sound.bind (ones_sound h h1 _) fun ws hws =>
    Sound.bind (dot_sound h _ _ _) fun c hc => Sound.bind (sound_eq h _ _) fun _ hclaim =>
    Sound.bind (sumcheck_sound h _ _) fun _ outer => Sound.bind (sumcheck_sound h _ _) fun _ inner =>
    Sound.bind (sound_mul h _ _) fun w hw => (sound_eq h _ _).mono fun _ hv => ?_
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
  have size : (entries (rs.map (mapColumns v))).length = vs.length := by rw [← cells, List.length_map]
  have log : Nat.clog 2 vs.length = p.cols.length := by
    refine le_antisymm ((Nat.clog_le_iff_le_pow (by decide)).mpr hg.1) ?_
    rcases hg.2 with z | lt
    · rw [z]; exact Nat.zero_le _
    · have := (Nat.lt_clog_iff_pow_lt (by decide)).mpr lt
      omega
  intro links final stacked
  refine ⟨?_, ?_, outer, inner, final, ?_, stacked⟩
  · rw [size, log]; simp [mapReduction]
  · change v p.outer.claim = _
    rw [← hclaim, hc, hws, h0, ← Proofs.Ziren.ZkmRecursionCircuit.evaluate_eq, evaluate, padCube, size, log,
      List.map_append, cells, List.map_replicate, h0]
    rfl
  · change v p.outer.value = v p.expected * v p.inner.claim
    rw [← hv, hw, mul_comm]

end Proofs.Ziren.ZkmRecursionCore.Equations
