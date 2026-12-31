import Projects.BitcoinStarkVerifier.WhirGc.Model.Hasher
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Prime.Basic

/-! The stack of the reference implementation computes the Blake3 tree. -/
namespace BitcoinTape.Blake3

private abbrev call (cv block : List Word) (counter len flags : Nat) : Id (List Word) :=
  compress cv block counter len flags

/-- The chaining value of `n` chunks from chunk `i`. -/
private def value (cs : List (List (List Word × Nat))) (i n : Nat) : List Word :=
  ((tree i ((cs.drop i).take n)).chain call).run

/-- The left subtree has `2^e` chunks when at most as many remain. -/
private theorem tree_split (cs : List (List (List Word × Nat))) (i e r : Nat) (hr : 0 < r)
    (le : r ≤ 2^e) (len : i + 2^e + r ≤ cs.length) :
    tree i ((cs.drop i).take (2^e + r)) = parent iv (value cs i (2^e)) (value cs (i + 2^e) r) := by
  have pos := Nat.two_pow_pos e
  have size : ((cs.drop i).take (2^e + r)).length = 2^e + r := by
    rw [List.length_take, List.length_drop]; omega
  have k : Nat.log2 (2^e + r - 1) = e :=
    (Nat.log2_eq_iff (by omega)).mpr ⟨by omega, by rw [Nat.pow_succ]; omega⟩
  rw [tree, dite_eq_right (by omega)]
  simp only [size, k]
  rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop,
    Nat.add_sub_cancel_left]
  rfl

/-- The entries are the chaining values of complete subtrees that end at chunk
`i`, with strictly growing sizes from the top. -/
private def Covers (cs : List (List (List Word × Nat))) : List (List Word) → Nat → Prop
  | [], i => i = 0
  | v :: rest, i => ∃ e, 2^e ≤ i ∧ 2^(e+1) ∣ i - 2^e ∧ v = value cs (i - 2^e) (2^e) ∧
      Covers cs rest (i - 2^e)

private theorem push_covers (cs : List (List (List Word × Nat))) (stack : List (List Word))
    (fuel e m : Nat) (hf : m < fuel) (len : 2^e * (m+1) ≤ cs.length)
    (h : Covers cs stack (2^e * m)) :
    Covers cs (push call iv fuel (m+1) stack (value cs (2^e * m) (2^e))).run (2^e * (m+1)) := by
  have pos := Nat.two_pow_pos e
  have grow : 2^e * (m+1) = 2^e * m + 2^e := by ring
  induction stack generalizing fuel e m with
  | nil =>
    have hm : m = 0 := by
      have : 2^e * m = 0 := h
      rcases Nat.mul_eq_zero.mp this with h | h
      · omega
      · exact h
    subst hm
    have e1 : push call iv fuel (0+1) [] (value cs (2^e * 0) (2^e)) = pure [value cs (2^e * 0) (2^e)] := by
      cases fuel <;> rfl
    rw [e1]
    exact ⟨e, by omega, by rw [grow, Nat.add_sub_cancel, Nat.mul_zero]; exact Nat.dvd_zero _,
      by rw [grow, Nat.add_sub_cancel], by rw [grow, Nat.add_sub_cancel]; exact h⟩
  | cons v rest ih =>
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    unfold push
    by_cases even : (m+1) % 2 = 0
    · rw [ite_eq_left even]
      obtain ⟨q, rfl⟩ : ∃ q, m = 2*q + 1 := ⟨m / 2, by omega⟩
      obtain ⟨e', le', dvd, hv, hrest⟩ := h
      -- The top entry has the same size as the new subtree.
      have same : e' = e := by
        obtain ⟨c, hc⟩ := dvd
        have total : 2^e * (2*q+1) = 2^e' * (2*c+1) := by
          have : 2^e * (2*q+1) = 2^(e'+1) * c + 2^e' := by omega
          rw [this]; ring
        rcases Nat.lt_trichotomy e' e with lt | eq | lt
        · obtain ⟨d, rfl⟩ : ∃ d, e = e' + d + 1 := ⟨e - e' - 1, by omega⟩
          have : 2^e' * (2 * (2^d * (2*q+1))) = 2^e' * (2*c+1) := by rw [← total]; ring
          have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos e') this
          omega
        · exact eq
        · obtain ⟨d, rfl⟩ : ∃ d, e' = e + d + 1 := ⟨e' - e - 1, by omega⟩
          have : 2^e * (2*q+1) = 2^e * (2 * (2^d * (2*c+1))) := by rw [total]; ring
          have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos e) this
          omega
      subst same
      have base : 2^e' * (2*q+1) - 2^e' = 2^(e'+1) * q := by
        have : 2^e' * (2*q+1) = 2^(e'+1) * q + 2^e' := by ring
        omega
      have double : 2^(e'+1) = 2^e' + 2^e' := by ring
      have next : 2^e' * (2*q+1) = 2^(e'+1) * q + 2^e' := by ring
      rw [base] at hv hrest
      have merged : ((parent iv v (value cs (2^e' * (2*q+1)) (2^e'))).chain call).run =
          value cs (2^(e'+1) * q) (2^(e'+1)) := by
        have := tree_split cs (2^(e'+1) * q) e' (2^e') pos (Nat.le_refl _) (by omega)
        rw [← double] at this
        rw [hv, next]
        exact (congrArg (fun n => (Node.chain call n).run) this).symm
      have half : (2*q+1+1) / 2 = q + 1 := by omega
      have total : 2^e' * (2*q+1+1) = 2^(e'+1) * (q+1) := by ring
      have r := ih fuel (e'+1) q (by omega) (by omega) hrest (Nat.two_pow_pos _) (by ring)
      rw [total, half]
      rw [← merged] at r
      exact r
    · rw [ite_eq_right even]
      refine ⟨e, by omega, ?_, by rw [grow, Nat.add_sub_cancel], by rw [grow, Nat.add_sub_cancel]; exact h⟩
      rw [grow, Nat.add_sub_cancel]
      obtain ⟨q, rfl⟩ : ∃ q, m = 2*q := ⟨m / 2, by omega⟩
      exact ⟨q, by ring⟩

private theorem finish_covers (cs : List (List (List Word × Nat))) (stack : List (List Word))
    (i r : Nat) (hr : 0 < r) (len : i + r ≤ cs.length)
    (small : ∀ v rest, stack = v :: rest → ∀ e, 2^e ≤ i → 2^(e+1) ∣ i - 2^e → r ≤ 2^e)
    (h : Covers cs stack i) :
    (finish call iv stack (tree i ((cs.drop i).take r))).run = tree 0 (cs.take (i + r)) := by
  induction stack generalizing i r with
  | nil =>
    obtain rfl : i = 0 := h
    simp only [finish, List.drop_zero, Nat.zero_add]
    rfl
  | cons v rest ih =>
    obtain ⟨e, le, dvd, hv, hrest⟩ := h
    have bound := small v rest rfl e le dvd
    have pos := Nat.two_pow_pos e
    have here := tree_split cs (i - 2^e) e r hr bound (by omega)
    rw [Nat.sub_add_cancel le] at here
    have step : finish call iv (v :: rest) (tree i ((cs.drop i).take r)) =
        finish call iv rest (parent iv v (value cs i r)) := rfl
    rw [step, hv, ← here, ih (i - 2^e) (2^e + r) (by omega) (by omega) ?_ hrest]
    · congr 2; omega
    · intro _ _ _ e' le' dvd'
      -- A smaller subtree cannot divide a multiple of `2^(e+1)` this way.
      have double : 2^(e+1) = 2^e + 2^e := by ring
      suffices e < e' by
        have := Nat.pow_le_pow_right (n := 2) (by decide) (show e+1 ≤ e' from this)
        omega
      by_contra hn
      obtain ⟨d, rfl⟩ : ∃ d, e = e' + d := ⟨e - e', by omega⟩
      obtain ⟨c, hc⟩ := dvd
      obtain ⟨c', hc'⟩ := dvd'
      have : 2^(e'+d+1) * c = 2^(e'+1) * c' + 2^e' := by omega
      have : 2^e' * (2 * (2^d * c)) = 2^e' * (2*c' + 1) := by
        calc _ = 2^(e'+d+1) * c := by ring
          _ = _ := by rw [this]; ring
      have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos e') this
      omega

private theorem hash_covers (cs : List (List (List Word × Nat))) (rest : List (List (List Word × Nat)))
    (i : Nat) (stack : List (List Word)) (hr : rest = cs.drop i) (ne : rest ≠ [])
    (h : Covers cs stack i) :
    (hashFrom call iv i stack rest).run = ((tree 0 cs).root call).run := by
  induction rest generalizing i stack with
  | nil => exact absurd rfl ne
  | cons c rest ih =>
    have lt : i < cs.length := by
      by_contra hn
      rw [List.drop_eq_nil_of_le (by omega)] at hr
      cases hr
    have one : (cs.drop i).take 1 = [c] := by rw [← hr]; rfl
    have leaf : (chunkNode call i iv 1 c).run = tree i ((cs.drop i).take 1) := by
      rw [one, tree, dite_eq_left (by simp)]
      rfl
    cases rest with
    | nil =>
      have last : i + 1 = cs.length := by
        have := congrArg List.length hr
        simp only [List.length_cons, List.length_nil, List.length_drop] at this
        omega
      have r := finish_covers cs stack i 1 (by decide) (by omega)
        (fun _ _ _ e _ _ => Nat.two_pow_pos e) h
      rw [last, List.take_length, ← leaf] at r
      change ((finish call iv stack (chunkNode call i iv 1 c).run).run.root call).run = _
      rw [r]
    | cons d rest =>
      have r := push_covers cs stack (i+1) 0 i (by omega) (by omega) (by simpa using h)
      simp only [Nat.pow_zero, Nat.one_mul] at r
      rw [value, ← leaf] at r
      refine ih (i+1) _ ?_ (by simp) r
      rw [← List.drop_drop, ← hr]
      rfl

/-- The incremental evaluation gives the tree hash for every message. -/
theorem hash_reference (msg : List Byte) : hash msg = reference msg := by
  refine (hash_covers (chunksOf msg) _ 0 [] (List.drop_zero).symm ?_ rfl).symm
  simp only [chunksOf, ne_eq, List.map_eq_nil_iff]
  cases msg.length <;> simp only [pieces]
  · simp
  · split <;> simp

end BitcoinTape.Blake3
