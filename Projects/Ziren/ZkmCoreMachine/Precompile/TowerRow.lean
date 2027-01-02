import Projects.Ziren.ZkmCoreMachine.Precompile.CurveRow
import Projects.Ziren.ZkmCoreMachine.Precompile.FieldModuli

set_option autoImplicit false

/-! Statements about the field tower rows on their messages.

The first part turns an accepted field operation into the reduced result. The second part shows
that the calls and the previous states of a row determine its new states. -/

namespace ZirenDet.Bridge.Precompile
open ZirenDet

namespace Rows

noncomputable section

variable {ρ : ℕ → F} {a b r m : Opd} {c : List ℕ} {p : ℕ}

/-- The identity of a sum, over the integers. -/
theorem sum_row (h : (Op.mk [] [a, b] r c m).claim ρ) :
    a.val ρ + b.val ρ = r.val ρ + limbs (c.map ρ) * m.val ρ := by
  simpa [Op.claim] using h

/-- A sum row with a result below the modulus. -/
theorem add_result (h : (Op.mk [] [a, b] r c m).claim ρ) (hm : m.val ρ = (p : ℤ))
    (pos : 0 ≤ r.val ρ) (lt : r.val ρ < m.val ρ) :
    r.val ρ = (a.val ρ + b.val ρ) % (p : ℤ) := by
  have e := sum_row h
  rw [hm] at e lt
  exact reduced e pos lt

/-- A product row with a result below the modulus. -/
theorem mul_result (h : (Op.mk [(a, b)] [] r c m).claim ρ) (hm : m.val ρ = (p : ℤ))
    (pos : 0 ≤ r.val ρ) (lt : r.val ρ < m.val ρ) :
    r.val ρ = (a.val ρ * b.val ρ) % (p : ℤ) := by
  have e := product_row h
  rw [hm] at e lt
  exact reduced e pos lt

/-- A subtraction row states `r + b = a + c p`. The result is the reduced difference. -/
theorem sub_result (h : (Op.mk [] [r, b] a c m).claim ρ) (hm : m.val ρ = (p : ℤ))
    (pos : 0 ≤ r.val ρ) (lt : r.val ρ < m.val ρ) :
    r.val ρ = (a.val ρ - b.val ρ) % (p : ℤ) := by
  have e := sum_row h
  rw [hm] at e lt
  exact reduced_sub e pos lt

/-- The carry `c` of a subtraction row is not negative, so `a` is below `b + p`. -/
theorem sub_operands (h : (Op.mk [] [r, b] a c m).claim ρ) (hm : m.val ρ = (p : ℤ))
    (_ : 0 ≤ r.val ρ) (lt : r.val ρ < m.val ρ) : a.val ρ < b.val ρ + (p : ℤ) := by
  have e := sum_row h
  rw [hm] at e lt
  have := mul_nonneg (limbs_nonneg (c.map ρ)) (Int.natCast_nonneg p)
  omega

/-- The reduced difference of two products, from their two rows and the row that subtracts
them. -/
theorem products_sub {a' b' s t : Opd} {d e : List ℕ}
    (h : (Op.mk [(a, b)] [] s c m).claim ρ) (h' : (Op.mk [(a', b')] [] t d m).claim ρ)
    (k : (Op.mk [] [r, t] s e m).claim ρ) (hm : m.val ρ = (p : ℤ)) (pos : 0 ≤ r.val ρ)
    (lt : r.val ρ < m.val ρ) :
    r.val ρ = (a.val ρ * b.val ρ - a'.val ρ * b'.val ρ) % (p : ℤ) := by
  have h0 := product_row h
  have h1 := product_row h'
  have h2 := sum_row k
  rw [hm] at h0 h1 h2 lt
  exact reduced_diff h0 h1 h2 pos lt

/-- The reduced sum of two products, from their two rows and the row that adds them. -/
theorem products_add {a' b' s t : Opd} {d e : List ℕ}
    (h : (Op.mk [(a, b)] [] s c m).claim ρ) (h' : (Op.mk [(a', b')] [] t d m).claim ρ)
    (k : (Op.mk [] [s, t] r e m).claim ρ) (hm : m.val ρ = (p : ℤ)) (pos : 0 ≤ r.val ρ)
    (lt : r.val ρ < m.val ρ) :
    r.val ρ = (a.val ρ * b.val ρ + a'.val ρ * b'.val ρ) % (p : ℤ) := by
  have h0 := product_row h
  have h1 := product_row h'
  have h2 := sum_row k
  rw [hm] at h0 h1 h2 lt
  exact reduced_cross h0 h1 h2 pos lt

end

end Rows

/-- The operation number `f a + (1 - f) s` is `a` only if the bit `f` is one. -/
theorem flag_one {f a s : F} (bit : f = ((0 : ℕ) : F) ∨ f = ((1 : ℕ) : F)) (ne : s ≠ a)
    (h : f * a + (1 - f) * s = a) : f = ((1 : ℕ) : F) := by
  rcases bit with rfl | rfl
  · exact absurd (by simpa using h) ne
  · rfl

/-- The operation number `f a + (1 - f) s` is `s` only if the bit `f` is zero. -/
theorem flag_zero {f a s : F} (bit : f = ((0 : ℕ) : F) ∨ f = ((1 : ℕ) : F)) (ne : s ≠ a)
    (h : f * a + (1 - f) * s = s) : f = ((0 : ℕ) : F) := by
  rcases bit with rfl | rfl
  · rfl
  · exact absurd (by simpa using h.symm) ne

/-! ### Determinism -/

/-- Byte limbs are determined by their value. -/
theorem limbs_inj : ∀ {a b : List F}, a.length = b.length → (∀ x ∈ a, x.val ≤ 255) →
    (∀ x ∈ b, x.val ≤ 255) → limbs a = limbs b → a = b
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | x :: a, y :: b, h, ha, hb, e => by
    have hx := ha x List.mem_cons_self
    have hy := hb y List.mem_cons_self
    simp only [limbs, List.foldr_cons] at e
    have head : x.val = y.val := by omega
    have tail := limbs_inj (a := a) (b := b) (by simpa using h)
      (fun z hz => ha z (List.mem_cons_of_mem _ hz)) (fun z hz => hb z (List.mem_cons_of_mem _ hz))
      (by simp only [limbs]; omega)
    rw [ZMod.val_injective KB head, tail]

/-- The number of limbs of each word of the messages. -/
def shape (ms : List (F × List F)) : List ℕ := (wordsOf ms).map List.length

/-- `n` words of bytes from position `i` on are determined by their value. -/
theorem num_inj {n i : ℕ} {ms ms' : List (F × List F)} (hs : shape ms = shape ms')
    (hb : ByteWords (wordsOf ms)) (hb' : ByteWords (wordsOf ms'))
    (h : num n i ms = num n i ms') :
    ((wordsOf ms).drop i).take n = ((wordsOf ms').drop i).take n := by
  have lengths : (((wordsOf ms).drop i).take n).map List.length =
      (((wordsOf ms').drop i).take n).map List.length := by
    rw [List.map_take, List.map_drop, List.map_take, List.map_drop]
    exact congrArg (fun l => (l.drop i).take n) hs
  have bytes : ∀ {l : List (List F)}, ByteWords l →
      ∀ x ∈ ((l.drop i).take n).flatten, x.val ≤ 255 := by
    intro l hl x hx
    obtain ⟨w, hw, hx⟩ := List.mem_flatten.mp hx
    exact hl w (List.mem_of_mem_drop (List.mem_of_mem_take hw)) x hx
  refine List.eq_iff_flatten_eq.mpr ⟨limbs_inj ?_ (bytes hb) (bytes hb') h, lengths⟩
  rw [List.length_flatten, List.length_flatten, lengths]

/-- Messages are determined by their stamps and their words. -/
theorem messages_ext : ∀ {ms ms' : List (F × List F)}, stamps ms = stamps ms' →
    wordsOf ms = wordsOf ms' → ms = ms'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp [stamps] at h
  | _ :: _, [], h, _ => by simp [stamps] at h
  | (g, l) :: t, (g', l') :: t', h, h' => by
    simp only [stamps, wordsOf, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h h'
    have rest := messages_ext (ms := t) (ms' := t') h.2 h'.2
    have same : l = l' := by
      rw [← List.take_append_drop 3 l, ← List.take_append_drop 3 l', h.1.2, h'.1]
    rw [h.1.1, same, rest]

/-- Two rows that write the same words back and write results of equal value have the same new
states. The results are `k` elements of `n` words after the `n k` words that a row keeps. -/
theorem writes_unique {n k : ℕ} {reads writes reads' writes' : List (F × List F)}
    (hr : reads = reads') (stamp : stamps writes = stamps writes')
    (hs : shape writes = shape writes') (size : (wordsOf writes).length = n * k + n * k)
    (kept : Kept (n * k) 0 reads writes) (kept' : Kept (n * k) 0 reads' writes')
    (hb : ByteWords (wordsOf writes)) (hb' : ByteWords (wordsOf writes'))
    (h : ∀ i < k, num n (n * k + n * i) writes = num n (n * k + n * i) writes') :
    writes = writes' := by
  subst hr
  refine messages_ext stamp ?_
  have size' : (wordsOf writes').length = n * k + n * k := by
    have := congrArg List.length hs
    simp only [shape, List.length_map] at this
    omega
  have step : ∀ j ≤ k, (wordsOf writes).take (n * k + n * j) =
      (wordsOf writes').take (n * k + n * j) := by
    intro j
    induction j with
    | zero =>
      intro _
      have := kept.trans kept'.symm
      simpa using this
    | succ j ih =>
      intro hj
      have part := num_inj hs hb hb' (h j (by omega))
      rw [show n * k + n * (j + 1) = n * k + n * j + n by rw [Nat.mul_succ]; omega,
        List.take_add (i := n * k + n * j), List.take_add (i := n * k + n * j), ih (by omega), part]
  have all := step k le_rfl
  rwa [← size, List.take_length, size, ← size', List.take_length] at all

end ZirenDet.Bridge.Precompile
