module

public import Composition.Ziren.Soundness.Reduction
public import Projects.Ziren.ZkmRecursionCircuit.Model.Opening

/-!
# The column layout from the height and area checks

`Jagged.lean` and `Reduction.lean` take the column layout as the premise `Geometry`: Boolean
prefix sums of one length, in increasing order, with column heights at most the row cube and
the last prefix sum inside the stacked cube. This file derives that premise from the checks
of the recursive verifier on the layout (`LayoutChecks`, a part of `ChecksOpening`):

* every height is at most the row cube as a number (`Heights`);
* the prefix sums of the heights in the field are the values of the bit rows, and the total is
  the value of the last row (`Layout.offsets`, `Aligned`);
* at the end of each round the total is the committed area of the rounds so far (`Aligned`);
* the bit rows are Boolean (`PrefixRows` and, on the chip path, `Digits`).

The passage to natural numbers is the statement that no prefix sum wraps around the modulus
`p = 2^31 - 2^24 + 1`. With rows of `n` bits and a row cube of `2^ρ` it holds when
`2^n + 2^ρ ≤ p` (`nowrap`): a Boolean row of `n` bits has a value below `2^n`, so adding one
height to it stays below `p`, and the next row is again below `2^n`. This forces `n ≤ 30`.

For rows of 31 bits or more (`prefix_wide`, `layout_geometry_wide`, `checked_count_wide`) the
premise `nowrap` is replaced by `hsum`: the heights sum to less than `p` as natural numbers.
`hsum` is a premise; it is not derived from the checks here.

Numeric premises that remain, all about the shape of the proof and not about its values:

* `dim`: every bit row has length `n`;
* `hbits`: `n ≤ max ρ m + 1`, so the branching program reads every bit;
* `nowrap`: `2^n + 2^ρ ≤ p`;
* `area`, `areaP`: the committed area of all rounds is at most `2^m` and below `p`.

`nowrap_core` and `nowrap_recursion` discharge `nowrap` for the pinned row cubes, and
`area_recursion` the area premises for a recursion proof of the largest pinned class.
-/

@[expose] public section
open Finset

namespace Composition.Ziren.Soundness
open Spec.Ziren Spec.Ziren.Jagged

/-! ## Prefix sums in the field -/

theorem offsets_add (a x : Base) (xs : List Base) :
    offsets (a + x) xs = (offsets a xs).map (x + ·) := by
  induction xs with
  | nil => simp [offsets]
  | cons y ys ih =>
    simp only [offsets, ih, List.map_cons, List.map_map, List.cons.injEq, Function.comp_def]
    exact ⟨add_comm .., List.map_congr_left (by intros; ring)⟩

theorem offsets_append (a : Base) (xs ys : List Base) :
    offsets a (xs ++ ys) = offsets a xs ++ offsets (a + xs.sum) ys := by
  induction xs generalizing a with
  | nil => simp [offsets]
  | cons x xs ih =>
    have e : a + (x + xs.sum) = a + xs.sum + x := by ring
    show a :: (offsets a (xs ++ ys)).map (x + ·) =
      (a :: (offsets a xs).map (x + ·)) ++ offsets (a + (x :: xs).sum) ys
    rw [ih, List.map_append, List.sum_cons, e, offsets_add (a + xs.sum) x ys]
    rfl

theorem offsets_eq (a : Base) (xs : List Base) :
    offsets a xs = (List.range xs.length).map fun k => a + (xs.take k).sum := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    show a :: (offsets a xs).map (x + ·) = _
    rw [ih, List.length_cons, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map]
    congr 1
    · simp
    · refine List.map_congr_left fun k _ => ?_
      simp only [Function.comp_apply, Nat.succ_eq_add_one, List.take_succ_cons, List.sum_cons]
      ring

/-- The rounds in sequence: the offsets of all columns, the total of all heights, and the
    total as the committed area. -/
theorem aligned_flat (N : ℕ) : ∀ (rs : List Layout) (a last : Base), Aligned N a rs last →
    rs.flatMap Layout.offsets = offsets a (rs.flatMap Layout.heights) ∧
    last = a + (rs.flatMap Layout.heights).sum ∧
    last = a + (((rs.map (Layout.area N)).sum : ℕ) : Base)
  | [], a, last, h => by
    rw [Aligned] at h
    simp [offsets, h]
  | r :: rs, a, last, h => by
    rw [Aligned] at h
    obtain ⟨off, ar, rest⟩ := h
    obtain ⟨o1, s1, a1⟩ := aligned_flat N rs _ _ rest
    refine ⟨?_, ?_, ?_⟩
    · rw [List.flatMap_cons, List.flatMap_cons, offsets_append, off, o1]
    · rw [s1, List.flatMap_cons, List.sum_append, add_assoc]
    · rw [a1, ar, List.map_cons, List.sum_cons, Nat.cast_add, add_assoc]

/-! ## Natural numbers and field elements -/

theorem cast_sum_val (l : List Base) : (((l.map ZMod.val).sum : ℕ) : Base) = l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.sum_cons, Nat.cast_add, ih, ZMod.natCast_zmod_val]

theorem sum_take_succ {M : Type} [AddCommMonoid M] (l : List M) (k : ℕ) (h : k < l.length) :
    (l.take (k + 1)).sum = (l.take k).sum + l[k] := by
  induction l generalizing k with
  | nil => simp at h
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]
      rw [ih k (by simpa using h), add_assoc]

/-- One step of the prefix scan does not wrap. -/
theorem val_step (T T' : ℕ) (h : Base) (hT' : T' < KoalaBear.fieldSize)
    (hsum : T + h.val < KoalaBear.fieldSize) (e : (T' : Base) = (T : Base) + h) :
    T' = T + h.val := by
  have e' : ((T' : ℕ) : Base) = ((T + h.val : ℕ) : Base) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    exact e
  have := congrArg ZMod.val e'
  rwa [ZMod.val_natCast_of_lt hT', ZMod.val_natCast_of_lt hsum] at this

theorem bits_le_30 {n ρ : ℕ} (nowrap : 2 ^ n + 2 ^ ρ ≤ KoalaBear.fieldSize) : n ≤ 30 := by
  by_contra h
  have h1 : (2 : ℕ) ^ 31 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 0 < 2 ^ ρ := by positivity
  have h3 : KoalaBear.fieldSize = 2130706433 := rfl
  have h4 : (2 : ℕ) ^ 31 = 2147483648 := by decide
  rw [h3] at nowrap
  omega

/-! ## Boolean rows -/

/-- The Boolean list of a bit row, lowest bit first. Rows have the highest bit first. -/
def boolRow (b : List Base) : List Bool := b.reverse.map fun x => decide (x = 1)

theorem boolRow_length (b : List Base) : (boolRow b).length = b.length := by
  simp [boolRow]

theorem bitRow_boolRow (b : List Base) (h : ∀ x ∈ b, x = 0 ∨ x = 1) :
    ((boolRow b).map baseBit).reverse = b := by
  have e : (b.reverse.map fun x => decide (x = 1)).map baseBit = b.reverse := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id b.reverse]
    refine List.map_congr_left fun x hx => ?_
    rcases h x (List.mem_reverse.mp hx) with rfl | rfl
    · simp [baseBit]
    · simp [baseBit]
  unfold boolRow
  rw [e, List.reverse_reverse]

theorem bitRows_boolRow (bs : List (List Base)) (h : ∀ b ∈ bs, ∀ x ∈ b, x = 0 ∨ x = 1) :
    bitRows (bs.map boolRow) = bs := by
  unfold bitRows
  rw [List.map_map]
  calc bs.map ((fun l : List Bool => (l.map baseBit).reverse) ∘ boolRow) = bs.map id :=
        List.map_congr_left fun b hb => bitRow_boolRow b (h b hb)
    _ = bs := List.map_id bs

theorem msb_bitRow (l : List Bool) : msb ((l.map baseBit).reverse) = (bitsVal l : Base) := by
  unfold msb
  rw [List.reverse_reverse]
  induction l with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    rw [List.map_cons, List.foldr_cons, ih, bitsVal]
    cases b
    · show (0 : Base) + 2 * (bitsVal bs : Base) = ((2 * bitsVal bs + 0 : ℕ) : Base)
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero]
      ring
    · show (1 : Base) + 2 * (bitsVal bs : Base) = ((2 * bitsVal bs + 1 : ℕ) : Base)
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring

theorem msb_boolRow (b : List Base) (h : ∀ x ∈ b, x = 0 ∨ x = 1) :
    msb b = (bitsVal (boolRow b) : Base) := by
  conv_lhs => rw [← bitRow_boolRow b h]
  exact msb_bitRow _

theorem getD_map_boolRow (bs : List (List Base)) (k : ℕ) :
    (bs.map boolRow).getD k [] = boolRow (bs.getD k []) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bs[k]? <;> rfl

theorem eq_nil_or_snoc {α : Type} (l : List α) : l = [] ∨ ∃ init lst, l = init ++ [lst] := by
  rcases List.eq_nil_or_concat l with h | ⟨i, b, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, b, by rw [h, List.concat_eq_append]⟩

theorem mem_windows_fst {α : Type} : ∀ (l : List α) (a : α), a ∈ l.dropLast →
    ∃ w ∈ l.zip l.tail, w.1 = a
  | [], a, h => by simp at h
  | [_], a, h => by simp at h
  | x :: y :: rest, a, h => by
    have h : a ∈ x :: (y :: rest).dropLast := h
    rcases List.mem_cons.mp h with e | h
    · exact ⟨(x, y), by simp, e.symm⟩
    · obtain ⟨w, hw, e⟩ := mem_windows_fst (y :: rest) a h
      refine ⟨w, ?_, e⟩
      show w ∈ (x, y) :: (y :: rest).zip (y :: rest).tail
      exact List.mem_cons_of_mem _ hw

/-- Rows of at most 30 bits that pass the lift, and on the chip path the chip, are Boolean. -/
theorem rows_boolean {chip : Bool} {n : ℕ} {bs : List (List Base)} (hn : n ≤ 30)
    (dim : Dimensions n bs) (rows : PrefixRows chip bs) (digits : chip = true → Digits bs) :
    ∀ b ∈ bs, ∀ x ∈ b, x = 0 ∨ x = 1 := by
  obtain ⟨r1, r2⟩ := rows
  have checked : ∀ b ∈ bs, PrefixRow true b → ∀ x ∈ b, x = 0 ∨ x = 1 := by
    intro b hb hr x hx
    have len : b.length ≤ 30 := by rw [dim.2 b hb]; exact hn
    obtain ⟨-, hr⟩ := hr
    simp only [len, ↓reduceIte] at hr
    have z : b.length - 31 = 0 := by omega
    have low : lowBits b = b.reverse := by rw [lowBits, z, List.drop_zero]
    rw [low] at hr
    exact hr trivial x (List.mem_reverse.mpr hx)
  rcases eq_nil_or_snoc bs with rfl | ⟨init, lst, rfl⟩
  · simp
  · intro b hb
    rcases List.mem_append.mp hb with hi | hl
    · cases chip with
      | false => exact checked b hb (r1 b (by simpa using hi))
      | true =>
        obtain ⟨w, hw, rfl⟩ := mem_windows_fst (init ++ [lst]) b (by simpa using hi)
        exact fun x hx => digits rfl w hw x (List.mem_append_left _ hx)
    · rw [List.mem_singleton.mp hl]
      exact checked lst (by simp) (r2 lst (by simp))

/-- A Boolean row of at most 30 bits passes the lift. -/
theorem prefixRow_of_boolean (c : Bool) (b : List Base) (len : b.length ≤ 30)
    (h : ∀ x ∈ b, x = 0 ∨ x = 1) : PrefixRow c b := by
  have z : b.length - 31 = 0 := by omega
  refine ⟨by rw [z]; simp, ?_⟩
  simp only [len, ↓reduceIte]
  intro _ x hx
  rw [lowBits, z, List.drop_zero] at hx
  exact h x (List.mem_reverse.mp hx)

/-! ## The prefix scan in natural numbers -/

/-- **No wrap-around.** Boolean rows of `n` bits whose values are the field prefix sums of
    heights of at most `2^ρ` have the natural prefix sums of the heights as values, when
    `2^n + 2^ρ ≤ p`. -/
theorem walk_exact {n ρ : ℕ} (nowrap : 2 ^ n + 2 ^ ρ ≤ KoalaBear.fieldSize) (H : List Base)
    (init : List (List Base)) (lst : List Base)
    (bool : ∀ b ∈ init ++ [lst], ∀ x ∈ b, x = 0 ∨ x = 1)
    (len : ∀ b ∈ init ++ [lst], b.length = n) (small : ∀ x ∈ H, x.val ≤ 2 ^ ρ)
    (hoff : init.map msb = offsets 0 H) (hlast : msb lst = H.sum) :
    init.length = H.length ∧ ∀ k, k ≤ H.length →
      bitsVal (boolRow ((init ++ [lst]).getD k [])) < 2 ^ n ∧
      bitsVal (boolRow ((init ++ [lst]).getD k [])) = ((H.map ZMod.val).take k).sum := by
  rw [offsets_eq] at hoff
  have hlen : init.length = H.length := by
    have := congrArg List.length hoff
    simpa using this
  have mem : ∀ k, k ≤ H.length → (init ++ [lst]).getD k [] ∈ init ++ [lst] := by
    intro k hk
    have lt : k < (init ++ [lst]).length := by simp; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some]
    exact List.getElem_mem lt
  have field : ∀ k, k ≤ H.length → msb ((init ++ [lst]).getD k []) = (H.take k).sum := by
    intro k hk
    rcases Nat.lt_or_eq_of_le hk with lt | e
    · have hk' : k < init.length := by omega
      have e1 := List.getElem_of_eq hoff (by simpa using hk' : k < (init.map msb).length)
      simp only [List.getElem_map, List.getElem_range, zero_add] at e1
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk',
        List.getElem?_eq_getElem hk', Option.getD_some]
      exact e1
    · have g : (init ++ [lst]).getD k [] = lst := by
        rw [e, ← hlen]
        simp [List.getD_eq_getElem?_getD]
      rw [g, hlast, e, List.take_length]
  have castT : ∀ k, k ≤ H.length →
      (bitsVal (boolRow ((init ++ [lst]).getD k [])) : Base) = (H.take k).sum := by
    intro k hk
    rw [← msb_boolRow _ (bool _ (mem k hk)), field k hk]
  have ltT : ∀ k, k ≤ H.length → bitsVal (boolRow ((init ++ [lst]).getD k [])) < 2 ^ n := by
    intro k hk
    have := bitsVal_lt (boolRow ((init ++ [lst]).getD k []))
    rwa [boolRow_length, len _ (mem k hk)] at this
  have pn : 2 ^ n ≤ KoalaBear.fieldSize := le_trans (Nat.le_add_right _ _) nowrap
  refine ⟨hlen, fun k => ?_⟩
  induction k with
  | zero =>
    intro hk
    refine ⟨ltT 0 hk, ?_⟩
    have h0 := castT 0 hk
    rw [List.take_zero, List.sum_nil] at h0
    have := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (ltT 0 hk) pn), ZMod.val_zero] at this
    simpa using this
  | succ k ih =>
    intro hk
    have lt : k < H.length := hk
    refine ⟨ltT (k + 1) hk, ?_⟩
    have e := castT (k + 1) hk
    rw [sum_take_succ H k lt, ← castT k lt.le] at e
    have hs : (H[k]).val ≤ 2 ^ ρ := small _ (List.getElem_mem lt)
    have t0 := ltT k lt.le
    have step := val_step _ _ (H[k]) (lt_of_lt_of_le (ltT (k + 1) hk) pn) (by omega) e
    rw [step, (ih lt.le).2, sum_take_succ (H.map ZMod.val) k (by simpa using lt)]
    simp

/-! ## Rows of 31 bits or more -/

theorem bitsVal_append (a b : List Bool) :
    bitsVal (a ++ b) = bitsVal a + 2 ^ a.length * bitsVal b := by
  induction a with
  | nil => simp [bitsVal]
  | cons x xs ih =>
    rw [List.cons_append, bitsVal, bitsVal, ih, List.length_cons, pow_succ]
    ring

theorem bitsVal_false (l : List Bool) (h : ∀ x ∈ l, x = false) : bitsVal l = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [bitsVal, ih fun y hy => h y (List.mem_cons_of_mem _ hy), h x (by simp)]
    rfl

theorem bitsVal_gap (l : List Bool) (h : false ∈ l) : bitsVal l + 1 < 2 ^ l.length := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rw [bitsVal, List.length_cons, pow_succ]
    have hx : x.toNat ≤ 1 := by cases x <;> decide
    rcases List.mem_cons.mp h with e | h'
    · have h0 : x.toNat = 0 := by rw [← e]; rfl
      have := bitsVal_lt xs
      omega
    · have := ih h'
      omega

/-- A row of 31 bits or more that passes the lift is Boolean and its value is below the
    modulus: the bits above the low 31 are zero and the low 31 are a canonical
    decomposition. -/
theorem row_canonical {c : Bool} (b : List Base) (len : 30 < b.length) (r : PrefixRow c b) :
    (∀ x ∈ b, x = 0 ∨ x = 1) ∧ bitsVal (boolRow b) < KoalaBear.fieldSize := by
  obtain ⟨hi, r⟩ := r
  have nl : ¬ b.length ≤ 30 := by omega
  simp only [nl, ↓reduceIte] at r
  obtain ⟨bool, guard⟩ := r
  have split : b = b.take (b.length - 31) ++ b.drop (b.length - 31) :=
    (List.take_append_drop _ b).symm
  have bl : ∀ x ∈ b, x = 0 ∨ x = 1 := by
    intro x hx
    rw [split] at hx
    rcases List.mem_append.mp hx with h | h
    · exact Or.inl (hi x h)
    · exact bool x (by rw [lowBits]; exact List.mem_reverse.mpr h)
  refine ⟨bl, ?_⟩
  have e : boolRow b = (lowBits b).map (fun x => decide (x = 1)) ++
      (b.take (b.length - 31)).reverse.map (fun x => decide (x = 1)) := by
    unfold boolRow lowBits
    conv_lhs => rw [split]
    rw [List.reverse_append, List.map_append]
  have z : bitsVal ((b.take (b.length - 31)).reverse.map fun x => decide (x = 1)) = 0 := by
    refine bitsVal_false _ fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rw [hi y (List.mem_reverse.mp hy)]
    simp
  have ll : (lowBits b).length = 31 := by
    rw [lowBits, List.length_reverse, List.length_drop]
    omega
  have sp : (lowBits b).map (fun x => decide (x = 1)) =
      ((lowBits b).take 24).map (fun x => decide (x = 1)) ++
      ((lowBits b).drop 24).map (fun x => decide (x = 1)) := by
    rw [← List.map_append, List.take_append_drop]
  have l1 : (((lowBits b).take 24).map fun x => decide (x = 1)).length = 24 := by
    simp [ll]
  have l2 : (((lowBits b).drop 24).map fun x => decide (x = 1)).length = 7 := by
    simp [ll]
  have v1 := bitsVal_lt (((lowBits b).take 24).map fun x => decide (x = 1))
  have v2 := bitsVal_lt (((lowBits b).drop 24).map fun x => decide (x = 1))
  rw [l1] at v1
  rw [l2] at v2
  rw [e, bitsVal_append, z, mul_zero, add_zero, sp, bitsVal_append, l1]
  have e24 : (2 : ℕ) ^ 24 = 16777216 := by norm_num
  have e7 : (2 : ℕ) ^ 7 = 128 := by norm_num
  have hp : KoalaBear.fieldSize = 2130706433 := rfl
  refine lt_of_lt_of_le ?_ (le_of_eq hp.symm)
  rw [e24]
  rw [e24] at v1
  rw [e7] at v2
  rcases guard with g | ⟨y, hy, y0⟩
  · have z1 : bitsVal (((lowBits b).take 24).map fun x => decide (x = 1)) = 0 := by
      refine bitsVal_false _ fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rw [g y hy]
      simp
    omega
  · have gap := bitsVal_gap (((lowBits b).drop 24).map fun x => decide (x = 1))
      (List.mem_map.mpr ⟨y, hy, by rw [y0]; simp⟩)
    rw [l2, e7] at gap
    omega

/-- The prefix scan for rows whose values are below the modulus, when the heights sum to less
    than the modulus as natural numbers. -/
theorem walk_wide (H : List Base) (init : List (List Base)) (lst : List Base)
    (bool : ∀ b ∈ init ++ [lst], ∀ x ∈ b, x = 0 ∨ x = 1)
    (canon : ∀ b ∈ init ++ [lst], bitsVal (boolRow b) < KoalaBear.fieldSize)
    (total : (H.map ZMod.val).sum < KoalaBear.fieldSize)
    (hoff : init.map msb = offsets 0 H) (hlast : msb lst = H.sum) :
    init.length = H.length ∧ ∀ k, k ≤ H.length →
      bitsVal (boolRow ((init ++ [lst]).getD k [])) = ((H.map ZMod.val).take k).sum := by
  rw [offsets_eq] at hoff
  have hlen : init.length = H.length := by
    have := congrArg List.length hoff
    simpa using this
  have mem : ∀ k, k ≤ H.length → (init ++ [lst]).getD k [] ∈ init ++ [lst] := by
    intro k hk
    have lt : k < (init ++ [lst]).length := by simp; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some]
    exact List.getElem_mem lt
  have field : ∀ k, k ≤ H.length → msb ((init ++ [lst]).getD k []) = (H.take k).sum := by
    intro k hk
    rcases Nat.lt_or_eq_of_le hk with lt | e
    · have hk' : k < init.length := by omega
      have e1 := List.getElem_of_eq hoff (by simpa using hk' : k < (init.map msb).length)
      simp only [List.getElem_map, List.getElem_range, zero_add] at e1
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk',
        List.getElem?_eq_getElem hk', Option.getD_some]
      exact e1
    · have g : (init ++ [lst]).getD k [] = lst := by
        rw [e, ← hlen]
        simp [List.getD_eq_getElem?_getD]
      rw [g, hlast, e, List.take_length]
  have castT : ∀ k, k ≤ H.length →
      (bitsVal (boolRow ((init ++ [lst]).getD k [])) : Base) = (H.take k).sum := by
    intro k hk
    rw [← msb_boolRow _ (bool _ (mem k hk)), field k hk]
  have ltT : ∀ k, k ≤ H.length →
      bitsVal (boolRow ((init ++ [lst]).getD k [])) < KoalaBear.fieldSize :=
    fun k hk => canon _ (mem k hk)
  refine ⟨hlen, fun k => ?_⟩
  induction k with
  | zero =>
    intro hk
    have h0 := castT 0 hk
    rw [List.take_zero, List.sum_nil] at h0
    have := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (ltT 0 hk), ZMod.val_zero] at this
    simpa using this
  | succ k ih =>
    intro hk
    have lt : k < H.length := hk
    have e := castT (k + 1) hk
    rw [sum_take_succ H k lt, ← castT k lt.le] at e
    have lt' : k < (H.map ZMod.val).length := by simpa using lt
    have s1 := sum_take_succ (H.map ZMod.val) k lt'
    have s2 := List.sum_take_add_sum_drop (H.map ZMod.val) (k + 1)
    have g : (H.map ZMod.val)[k] = (H[k]).val := by simp
    have ihk := ih lt.le
    have step := val_step _ _ (H[k]) (ltT (k + 1) hk) (by omega) e
    rw [step, ihk, s1, g]

/-! ## The checks of the recursive verifier on the layout -/

/-- The part of `ChecksOpening` that concerns the layout, for the row cube `2^ρ` and the
    stacking height `2^N`. -/
structure LayoutChecks (chip : Bool) (ρ N : ℕ) (rounds : List Layout)
    (bs : List (List Base)) : Prop where
  heights : ∀ r ∈ rounds, Heights ρ r
  offsets : rounds.flatMap Layout.offsets = bs.dropLast.map msb
  aligned : Aligned N 0 rounds (msb (bs.getLastD []))
  rows : PrefixRows chip bs
  digits : chip = true → Digits bs
  nonempty : bs ≠ []

theorem LayoutChecks.of_opening {E : Type} [Field E] {cfg : Config E} {ω : E} {o : Opening E}
    {row : List E} (h : ChecksOpening cfg ω o row) :
    LayoutChecks cfg.chip row.length o.stack.height o.rounds o.bits := by
  obtain ⟨-, hh, -, off, al, rows, inner⟩ := h
  obtain ⟨blen, -, -, dig, -⟩ := inner
  exact ⟨hh, off, al, rows, dig, by intro e; rw [e] at blen; simp at blen⟩

/-- The heights of all columns as natural numbers, in column order. -/
def heightsOf (rounds : List Layout) : List ℕ := (rounds.flatMap Layout.heights).map ZMod.val

theorem heights_le (ρ : ℕ) (r : Layout) (h : Heights ρ r) : ∀ x ∈ r.heights, x.val ≤ 2 ^ ρ := by
  obtain ⟨hg, hp, -⟩ := h
  intro x hx
  have hx : x ∈ (r.groups.flatMap fun g => List.replicate g.2 g.1) ++ r.padding := hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨g, hg', hx⟩ := List.mem_flatMap.mp hx
    rw [(List.mem_replicate.mp hx).2]
    exact hg g hg'
  · exact hp x hx

/-- **The prefix sums as natural numbers.** Under the layout checks and `2^n + 2^ρ ≤ p` the
    bit rows are Boolean, there is one row more than columns, every height is at most `2^ρ`,
    row `k` is the sum of the first `k` heights, and the heights sum to the committed area. -/
theorem prefix_exact {chip : Bool} {ρ N n : ℕ} {rounds : List Layout} {bs : List (List Base)}
    (c : LayoutChecks chip ρ N rounds bs) (dim : Dimensions n bs)
    (nowrap : 2 ^ n + 2 ^ ρ ≤ KoalaBear.fieldSize)
    (areaP : (rounds.map (Layout.area N)).sum < KoalaBear.fieldSize) :
    (∀ b ∈ bs, ∀ x ∈ b, x = 0 ∨ x = 1) ∧ bs.length = (heightsOf rounds).length + 1 ∧
    (∀ x ∈ heightsOf rounds, x ≤ 2 ^ ρ) ∧
    (∀ k, k ≤ (heightsOf rounds).length →
      bitsVal (boolRow (bs.getD k [])) = ((heightsOf rounds).take k).sum) ∧
    (heightsOf rounds).sum = (rounds.map (Layout.area N)).sum := by
  have bool := rows_boolean (bits_le_30 nowrap) dim c.rows c.digits
  obtain ⟨off, tot, ar⟩ := aligned_flat N rounds 0 _ c.aligned
  rw [zero_add] at tot ar
  have small : ∀ x ∈ rounds.flatMap Layout.heights, x.val ≤ 2 ^ ρ := by
    intro y hy
    obtain ⟨r, hr, hy⟩ := List.mem_flatMap.mp hy
    exact heights_le ρ r (c.heights r hr) y hy
  have hoffs := c.offsets
  rcases eq_nil_or_snoc bs with e | ⟨init, lst, e⟩
  · exact absurd e c.nonempty
  · subst e
    have hl : (init ++ [lst]).getLastD [] = lst := by simp
    rw [hl] at tot ar
    rw [List.dropLast_concat, off] at hoffs
    obtain ⟨hlen, key⟩ := walk_exact nowrap (rounds.flatMap Layout.heights) init lst bool dim.2
      small hoffs.symm tot
    have hK : (heightsOf rounds).length = (rounds.flatMap Layout.heights).length := by
      simp [heightsOf]
    refine ⟨bool, by simp [hK, hlen], ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact small y hy
    · intro k hk
      exact (key k (by rwa [hK] at hk)).2
    · obtain ⟨lt, eq⟩ := key (rounds.flatMap Layout.heights).length le_rfl
      have pn : 2 ^ n ≤ KoalaBear.fieldSize := le_trans (Nat.le_add_right _ _) nowrap
      have full : (heightsOf rounds).sum =
          ((rounds.flatMap Layout.heights).map ZMod.val |>.take
            (rounds.flatMap Layout.heights).length).sum := by
        unfold heightsOf
        rw [List.take_of_length_le (by simp)]
      rw [full, ← eq]
      have c1 : ((bitsVal (boolRow ((init ++ [lst]).getD
          (rounds.flatMap Layout.heights).length [])) : ℕ) : Base) =
          (((rounds.map (Layout.area N)).sum : ℕ) : Base) := by
        rw [eq, ← List.map_take, cast_sum_val, List.take_length, ← tot, ar]
      have := congrArg ZMod.val c1
      rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le lt pn), ZMod.val_natCast_of_lt areaP] at this

/-- **The prefix sums as natural numbers, for rows of 31 bits or more.** The conclusion of
    `prefix_exact` under the premise `hsum` that the heights sum to less than the modulus as
    natural numbers. This premise is not derived from the checks here. -/
theorem prefix_wide {chip : Bool} {ρ N n : ℕ} {rounds : List Layout} {bs : List (List Base)}
    (c : LayoutChecks chip ρ N rounds bs) (dim : Dimensions n bs) (wide : 30 < n)
    (hsum : (heightsOf rounds).sum < KoalaBear.fieldSize)
    (areaP : (rounds.map (Layout.area N)).sum < KoalaBear.fieldSize) :
    (∀ b ∈ bs, ∀ x ∈ b, x = 0 ∨ x = 1) ∧ bs.length = (heightsOf rounds).length + 1 ∧
    (∀ x ∈ heightsOf rounds, x ≤ 2 ^ ρ) ∧
    (∀ k, k ≤ (heightsOf rounds).length →
      bitsVal (boolRow (bs.getD k [])) = ((heightsOf rounds).take k).sum) ∧
    (heightsOf rounds).sum = (rounds.map (Layout.area N)).sum := by
  obtain ⟨off, tot, ar⟩ := aligned_flat N rounds 0 _ c.aligned
  rw [zero_add] at tot ar
  have small : ∀ x ∈ rounds.flatMap Layout.heights, x.val ≤ 2 ^ ρ := by
    intro y hy
    obtain ⟨r, hr, hy⟩ := List.mem_flatMap.mp hy
    exact heights_le ρ r (c.heights r hr) y hy
  have hoffs := c.offsets
  have rows := c.rows
  rcases eq_nil_or_snoc bs with e | ⟨init, lst, e⟩
  · exact absurd e c.nonempty
  · subst e
    have hl : (init ++ [lst]).getLastD [] = lst := by simp
    rw [hl] at tot ar
    rw [List.dropLast_concat, off] at hoffs
    have can : ∀ b ∈ init ++ [lst],
        (∀ x ∈ b, x = 0 ∨ x = 1) ∧ bitsVal (boolRow b) < KoalaBear.fieldSize := by
      intro b hb
      have len : 30 < b.length := by rw [dim.2 b hb]; exact wide
      rcases List.mem_append.mp hb with hi | hl
      · exact row_canonical b len (rows.1 b (by simpa using hi))
      · rw [List.mem_singleton.mp hl] at len ⊢
        exact row_canonical lst len (rows.2 lst (by simp))
    have bool : ∀ b ∈ init ++ [lst], ∀ x ∈ b, x = 0 ∨ x = 1 := fun b hb => (can b hb).1
    obtain ⟨hlen, key⟩ := walk_wide (rounds.flatMap Layout.heights) init lst bool
      (fun b hb => (can b hb).2) hsum hoffs.symm tot
    have hK : (heightsOf rounds).length = (rounds.flatMap Layout.heights).length := by
      simp [heightsOf]
    refine ⟨bool, by simp [hK, hlen], ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact small y hy
    · intro k hk
      exact key k (by rwa [hK] at hk)
    · have c1 : (((heightsOf rounds).sum : ℕ) : Base) =
          (((rounds.map (Layout.area N)).sum : ℕ) : Base) := by
        unfold heightsOf
        rw [cast_sum_val, ← tot, ar]
      have := congrArg ZMod.val c1
      rwa [ZMod.val_natCast_of_lt hsum, ZMod.val_natCast_of_lt areaP] at this

/-- `Geometry` from the prefix sums as natural numbers. -/
theorem geometry_of_exact {F : Type} [Field F] {ρ N n m : ℕ} {rounds : List Layout}
    {bs : List (List Base)} (rowR : List F) (hρ : rowR.length = ρ) (h4 : 4 ≤ ρ)
    (dim : Dimensions n bs) (hbits : n ≤ max ρ m + 1)
    (area : (rounds.map (Layout.area N)).sum ≤ 2 ^ m)
    (pe : (∀ b ∈ bs, ∀ x ∈ b, x = 0 ∨ x = 1) ∧ bs.length = (heightsOf rounds).length + 1 ∧
      (∀ x ∈ heightsOf rounds, x ≤ 2 ^ ρ) ∧
      (∀ k, k ≤ (heightsOf rounds).length →
        bitsVal (boolRow (bs.getD k [])) = ((heightsOf rounds).take k).sum) ∧
      (heightsOf rounds).sum = (rounds.map (Layout.area N)).sum) :
    bitRows (bs.map boolRow) = bs ∧ bs.length = (heightsOf rounds).length + 1 ∧
    Geometry rowR (fun k => (bs.map boolRow).getD k []) (heightsOf rounds).length n m ∧
    ∀ k, k ≤ (heightsOf rounds).length →
      bitsVal ((bs.map boolRow).getD k []) = ((heightsOf rounds).take k).sum := by
  obtain ⟨bool, blen, small, key, total⟩ := pe
  have key' : ∀ k, k ≤ (heightsOf rounds).length →
      bitsVal ((bs.map boolRow).getD k []) = ((heightsOf rounds).take k).sum := by
    intro k hk
    rw [getD_map_boolRow]
    exact key k hk
  have stepS : ∀ k (hk : k < (heightsOf rounds).length),
      bitsVal ((bs.map boolRow).getD (k + 1) []) =
        bitsVal ((bs.map boolRow).getD k []) + (heightsOf rounds)[k] := by
    intro k hk
    rw [key' (k + 1) hk, key' k hk.le, sum_take_succ _ k hk]
  have hle : ∀ k (hk : k < (heightsOf rounds).length), (heightsOf rounds)[k] ≤ 2 ^ ρ :=
    fun k hk => small _ (List.getElem_mem hk)
  refine ⟨bitRows_boolRow bs bool, blen, ?_, key'⟩
  refine ⟨by omega, ?_, by rw [hρ]; exact hbits, ?_, ?_, ?_⟩
  · intro k hk
    show ((bs.map boolRow).getD k []).length = n
    have lt : k < bs.length := by omega
    rw [getD_map_boolRow, boolRow_length, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem lt, Option.getD_some]
    exact dim.2 _ (List.getElem_mem lt)
  · intro k hk
    show bitsVal ((bs.map boolRow).getD k []) ≤ bitsVal ((bs.map boolRow).getD (k + 1) [])
    have := stepS k hk
    omega
  · intro k hk
    show bitsVal ((bs.map boolRow).getD (k + 1) []) - bitsVal ((bs.map boolRow).getD k []) ≤
      2 ^ rowR.length
    have := stepS k hk
    have := hle k hk
    rw [hρ]
    omega
  · intro k hk
    show bitsVal ((bs.map boolRow).getD (k + 1) []) ≤ 2 ^ m
    have h1 := List.sum_take_add_sum_drop (heightsOf rounds) (k + 1)
    rw [key' (k + 1) hk]
    omega

/-- **The layout premise from the checks.** The Boolean lists of the bit rows satisfy
    `Geometry` for the row point `rowR`, and their values are the prefix sums of the heights. -/
theorem layout_geometry {F : Type} [Field F] {chip : Bool} {ρ N n m : ℕ} {rounds : List Layout}
    {bs : List (List Base)} (rowR : List F) (hρ : rowR.length = ρ) (h4 : 4 ≤ ρ)
    (c : LayoutChecks chip ρ N rounds bs) (dim : Dimensions n bs) (hbits : n ≤ max ρ m + 1)
    (nowrap : 2 ^ n + 2 ^ ρ ≤ KoalaBear.fieldSize)
    (area : (rounds.map (Layout.area N)).sum ≤ 2 ^ m)
    (areaP : (rounds.map (Layout.area N)).sum < KoalaBear.fieldSize) :
    bitRows (bs.map boolRow) = bs ∧ bs.length = (heightsOf rounds).length + 1 ∧
    Geometry rowR (fun k => (bs.map boolRow).getD k []) (heightsOf rounds).length n m ∧
    ∀ k, k ≤ (heightsOf rounds).length →
      bitsVal ((bs.map boolRow).getD k []) = ((heightsOf rounds).take k).sum :=
  geometry_of_exact rowR hρ h4 dim hbits area (prefix_exact c dim nowrap areaP)

/-- The layout premise for rows of 31 bits or more, under the premise `hsum` that the heights
    sum to less than the modulus as natural numbers. -/
theorem layout_geometry_wide {F : Type} [Field F] {chip : Bool} {ρ N n m : ℕ}
    {rounds : List Layout} {bs : List (List Base)} (rowR : List F) (hρ : rowR.length = ρ)
    (h4 : 4 ≤ ρ) (c : LayoutChecks chip ρ N rounds bs) (dim : Dimensions n bs)
    (hbits : n ≤ max ρ m + 1) (wide : 30 < n)
    (hsum : (heightsOf rounds).sum < KoalaBear.fieldSize)
    (area : (rounds.map (Layout.area N)).sum ≤ 2 ^ m)
    (areaP : (rounds.map (Layout.area N)).sum < KoalaBear.fieldSize) :
    bitRows (bs.map boolRow) = bs ∧ bs.length = (heightsOf rounds).length + 1 ∧
    Geometry rowR (fun k => (bs.map boolRow).getD k []) (heightsOf rounds).length n m ∧
    ∀ k, k ≤ (heightsOf rounds).length →
      bitsVal ((bs.map boolRow).getD k []) = ((heightsOf rounds).take k).sum :=
  geometry_of_exact rowR hρ h4 dim hbits area (prefix_wide c dim wide hsum areaP)

/-! ## The column evaluations in terms of the heights -/

variable {F : Type} [Field F]

/-- The evaluation of column `k` of the stacked table `Q` at the row point, for the column
    heights `hs`: the column starts at the sum of the heights before it. -/
def columnEval (ω : F) (rowR : List F) (hs : List ℕ) (Q : ℕ → F) (k : ℕ) : F :=
  ∑ r ∈ range (hs.getD k 0), rowWeight ω rowR r * Q ((hs.take k).sum + r)

theorem colEval_heights (ω : F) (rowR : List F) (bd : ℕ → List Bool) (hs : List ℕ)
    (key : ∀ k, k ≤ hs.length → bitsVal (bd k) = (hs.take k).sum) (Q : ℕ → F) (k : ℕ)
    (hk : k < hs.length) : colEval ω rowR bd Q k = columnEval ω rowR hs Q k := by
  have g : hs.getD k 0 = hs[k] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  unfold colEval columnEval
  rw [key (k + 1) hk, key k hk.le, sum_take_succ hs k hk, Nat.add_sub_cancel_left, g]

/-! ## The bound with the layout checks in place of the layout premise -/

open scoped Classical in
/-- The bound for the checked opening, given the layout premise from the layout checks. -/
theorem checked_count_of [Fintype F] {κ m n : ℕ} (cfg : Config F) (ω : F) (o : Opening F)
    (row : List F)
    (layout : LayoutChecks cfg.chip row.length o.stack.height o.rounds o.bits → 4 ≤ row.length →
      bitRows (o.bits.map boolRow) = o.bits ∧
      o.bits.length = (heightsOf o.rounds).length + 1 ∧
      Geometry row.reverse (fun k => (o.bits.map boolRow).getD k [])
        (heightsOf o.rounds).length n m ∧
      ∀ k, k ≤ (heightsOf o.rounds).length →
        bitsVal ((o.bits.map boolRow).getD k []) = ((heightsOf o.rounds).take k).sum)
    (Q : ℕ → F) (P : Prover κ m n F) (fair : P.Fair)
    (p : (Fin κ → F) × (Fin m → F) × (Fin (n + n) → F) → Reduction F) (tr : Transcript P p)
    (opened : ∀ c, Stacked cfg.openBatches o.raw o.stack (p c).outer.point (p c).expected →
      (p c).expected = mle Q (p c).outer.point)
    (wrong : ∃ k, k < (entries o.columns).length ∧
      (entries o.columns).getD k 0 ≠ columnEval ω row.reverse (heightsOf o.rounds) Q k) :
    #{c | ChecksOpening cfg ω { o with sumcheck := p c } row} * Fintype.card F ≤
      (κ + 2 * m + 2 * (n + n)) * Fintype.card F ^ (κ + m + (n + n)) := by
  by_cases ex : ∃ c, ChecksOpening cfg ω { o with sumcheck := p c } row
  · obtain ⟨c0, h0⟩ := ex
    have lay := LayoutChecks.of_opening h0
    have lay : LayoutChecks cfg.chip row.length o.stack.height o.rounds o.bits := lay
    obtain ⟨-, -, -, -, -, -, in0⟩ := h0
    obtain ⟨blen, row4, -⟩ := in0
    have blen : o.bits.length = (entries o.columns).length + 1 := blen
    obtain ⟨hb, blen', geo, key⟩ := layout lay (by omega)
    have hK : (heightsOf o.rounds).length = (entries o.columns).length := by omega
    rw [hK] at geo
    have wrong' : ∃ k, k < (entries o.columns).length ∧ (entries o.columns).getD k 0 ≠
        colEval ω row.reverse (fun k => (o.bits.map boolRow).getD k []) Q k := by
      obtain ⟨k, hk, ne⟩ := wrong
      refine ⟨k, hk, ?_⟩
      rw [colEval_heights ω row.reverse (fun k => (o.bits.map boolRow).getD k [])
        (heightsOf o.rounds) key Q k (by omega)]
      exact ne
    refine (Nat.mul_le_mul_right _ (card_le_card ?_)).trans
      (inner_count cfg.cast cfg.chip ω (Stacked cfg.openBatches o.raw o.stack) row o.columns
        (o.bits.map boolRow) geo Q P fair p tr opened wrong')
    intro c hc
    obtain ⟨-, -, -, -, -, -, hin⟩ := (mem_filter.mp hc).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [hb]
    exact hin
  · have : (univ.filter fun c => ChecksOpening cfg ω { o with sumcheck := p c } row) = ∅ :=
      filter_eq_empty_iff.mpr fun c _ hc => ex ⟨c, hc⟩
    rw [this]
    simp

open scoped Classical in
/-- **Soundness of the jagged reduction for the checked opening.** Fix the opening `o` apart
    from its reduction proof, the row point, and a stacked table `Q` such that the stacked
    predicate only accepts true evaluations of `Q`. Suppose the shape of the proof satisfies
    the numeric premises above. If some column claim differs from the evaluation of its column
    of `Q` for the heights carried by the opening, then every fair prover satisfies
    `ChecksOpening` on at most a `(κ + 2 * m + 4 * n) / |F|` fraction of the challenges. -/
theorem checked_count [Fintype F] {κ m n : ℕ} (cfg : Config F) (ω : F) (o : Opening F)
    (row : List F) (dim : Dimensions n o.bits) (hbits : n ≤ max row.length m + 1)
    (nowrap : 2 ^ n + 2 ^ row.length ≤ KoalaBear.fieldSize)
    (area : (o.rounds.map (Layout.area o.stack.height)).sum ≤ 2 ^ m)
    (areaP : (o.rounds.map (Layout.area o.stack.height)).sum < KoalaBear.fieldSize)
    (Q : ℕ → F) (P : Prover κ m n F) (fair : P.Fair)
    (p : (Fin κ → F) × (Fin m → F) × (Fin (n + n) → F) → Reduction F) (tr : Transcript P p)
    (opened : ∀ c, Stacked cfg.openBatches o.raw o.stack (p c).outer.point (p c).expected →
      (p c).expected = mle Q (p c).outer.point)
    (wrong : ∃ k, k < (entries o.columns).length ∧
      (entries o.columns).getD k 0 ≠ columnEval ω row.reverse (heightsOf o.rounds) Q k) :
    #{c | ChecksOpening cfg ω { o with sumcheck := p c } row} * Fintype.card F ≤
      (κ + 2 * m + 2 * (n + n)) * Fintype.card F ^ (κ + m + (n + n)) :=
  checked_count_of cfg ω o row
    (fun lay h4 => layout_geometry row.reverse (by simp) h4 lay dim hbits nowrap area areaP)
    Q P fair p tr opened wrong

open scoped Classical in
/-- The bound of `checked_count` for prefix sums of 31 bits or more, under the premise `hsum`
    that the heights carried by the opening sum to less than the modulus as natural numbers.
    This premise is not derived from `ChecksOpening` here. -/
theorem checked_count_wide [Fintype F] {κ m n : ℕ} (cfg : Config F) (ω : F) (o : Opening F)
    (row : List F) (dim : Dimensions n o.bits) (hbits : n ≤ max row.length m + 1)
    (wide : 30 < n) (hsum : (heightsOf o.rounds).sum < KoalaBear.fieldSize)
    (area : (o.rounds.map (Layout.area o.stack.height)).sum ≤ 2 ^ m)
    (areaP : (o.rounds.map (Layout.area o.stack.height)).sum < KoalaBear.fieldSize)
    (Q : ℕ → F) (P : Prover κ m n F) (fair : P.Fair)
    (p : (Fin κ → F) × (Fin m → F) × (Fin (n + n) → F) → Reduction F) (tr : Transcript P p)
    (opened : ∀ c, Stacked cfg.openBatches o.raw o.stack (p c).outer.point (p c).expected →
      (p c).expected = mle Q (p c).outer.point)
    (wrong : ∃ k, k < (entries o.columns).length ∧
      (entries o.columns).getD k 0 ≠ columnEval ω row.reverse (heightsOf o.rounds) Q k) :
    #{c | ChecksOpening cfg ω { o with sumcheck := p c } row} * Fintype.card F ≤
      (κ + 2 * m + 2 * (n + n)) * Fintype.card F ^ (κ + m + (n + n)) :=
  checked_count_of cfg ω o row
    (fun lay h4 =>
      layout_geometry_wide row.reverse (by simp) h4 lay dim hbits wide hsum area areaP)
    Q P fair p tr opened wrong

/-! ## The pinned sizes -/

open zkm_recursion_circuit.jagged in
/-- Core shards: a row cube of `2^22` and prefix sums of at most 30 bits. -/
theorem nowrap_core {n : ℕ} (hn : n ≤ 30) : 2 ^ n + 2 ^ coreRowLog ≤ KoalaBear.fieldSize := by
  have h1 : (2 : ℕ) ^ n ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hn
  have h2 : (2 : ℕ) ^ 30 + 2 ^ coreRowLog ≤ KoalaBear.fieldSize := by decide
  omega

open zkm_recursion_circuit.jagged in
/-- Recursion proofs, as the compress, shrink and wrap programs verify them: a row cube of
    `2^20` and prefix sums of at most 30 bits. -/
theorem nowrap_recursion {n : ℕ} (hn : n ≤ 30) :
    2 ^ n + 2 ^ recursionRowLog ≤ KoalaBear.fieldSize := by
  have h1 : (2 : ℕ) ^ n ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hn
  have h2 : (2 : ℕ) ^ 30 + 2 ^ recursionRowLog ≤ KoalaBear.fieldSize := by decide
  omega

open zkm_recursion_circuit.jagged in
/-- A recursion proof of the largest pinned class commits two rounds of `2^27` cells, in
    stripes of `2^21`: the area fits 28 variables, is below the modulus, and its prefix sums
    have 29 bits. -/
theorem area_recursion :
    2 * 2 ^ recursionRoundLog ≤ 2 ^ 28 ∧ 2 * 2 ^ recursionRoundLog < KoalaBear.fieldSize ∧
    2 * 2 ^ recursionRoundLog = 2 ^ (recursionRoundLog - stackingLog + 1) * 2 ^ stackingLog ∧
    29 ≤ max recursionRowLog 28 + 1 ∧ 2 ^ 29 + 2 ^ recursionRowLog ≤ KoalaBear.fieldSize := by
  decide

/-! ## A layout with two columns of different heights -/

/-- One round with a column of height 3 and a column of height 1, in one stripe of 4 cells. -/
def exRound : Layout := ⟨[(3, 1), (1, 1)], [], 1, [0, 3]⟩

/-- The prefix sums 0, 3 and 4 in three bits, highest first. -/
def exBits : List (List Base) := [[0, 0, 0], [0, 1, 1], [1, 0, 0]]

theorem exHeights : Heights 5 exRound := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, List.Pairwise.nil⟩
  · simp only [exRound, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide +kernel
  · cases hx

theorem exOffsets : [exRound].flatMap Layout.offsets = exBits.dropLast.map msb := by
  decide +kernel

theorem exAligned : Aligned 2 0 [exRound] (msb (exBits.getLastD [])) := by
  rw [Aligned, Aligned]
  decide +kernel

theorem exBoolean : ∀ b ∈ exBits, b.length ≤ 30 ∧ ∀ x ∈ b, x = 0 ∨ x = 1 := by
  intro b hb
  simp only [exBits, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> refine ⟨by decide, fun x hx => ?_⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with rfl | rfl | rfl <;> simp

theorem exRows : PrefixRows false exBits := by
  have last : exBits.getLast? = some [1, 0, 0] := rfl
  refine ⟨fun b h => ?_, fun b h => ?_⟩
  · have := exBoolean b (List.dropLast_subset _ h)
    exact prefixRow_of_boolean _ b this.1 this.2
  · rw [last] at h
    have e : [1, 0, 0] = b := Option.some.inj h
    have m : b ∈ exBits := by rw [← e]; simp [exBits]
    exact prefixRow_of_boolean _ b (exBoolean b m).1 (exBoolean b m).2

theorem exLayout : LayoutChecks false 5 2 [exRound] exBits where
  heights := by
    intro r hr
    rw [List.mem_singleton.mp hr]
    exact exHeights
  offsets := exOffsets
  aligned := exAligned
  rows := exRows
  digits := by intro h; cases h
  nonempty := by simp [exBits]

theorem exDimensions : Dimensions 3 exBits := by
  refine ⟨by decide, fun b hb => ?_⟩
  simp only [exBits, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> rfl

/-- An opening with this layout: the claims `1` and `0` for the two columns. -/
def exOpening : Opening Base :=
  ⟨[], [], [exRound], [⟨[1, 0], 0⟩], exBits, ⟨[], ⟨0, 0, [], []⟩, ⟨0, 0, [], []⟩, 0⟩, ⟨2, [], []⟩⟩

def exRow : List Base := [0, 0, 0, 0, 0]

/-- A prover that sends empty messages and the claim zero. -/
def exProver : Prover 1 2 3 Base := ⟨fun _ _ _ _ => [], fun _ _ _ _ => [], fun _ _ => 0⟩

def exProof (c : (Fin 1 → Base) × (Fin 2 → Base) × (Fin (3 + 3) → Base)) : Reduction Base :=
  ⟨List.ofFn c.1, ⟨0, 0, [], List.ofFn fun i => ⟨[], c.2.1 i⟩⟩,
    ⟨0, 0, [], List.ofFn fun i => ⟨[], c.2.2 i⟩⟩, 0⟩

/-- The layout checks, the shape premises and the premises on the prover of `checked_count`
    hold together for this layout: over the base field, with the zero table, whose evaluation
    the expected value of the proof always is, and with the false claim `1` for the first
    column. The example does not exhibit a challenge on which all of `ChecksOpening` holds. -/
theorem exPremises :
    LayoutChecks false exRow.length exOpening.stack.height exOpening.rounds exOpening.bits ∧
    Dimensions 3 exOpening.bits ∧ 3 ≤ max exRow.length 2 + 1 ∧
    2 ^ 3 + 2 ^ exRow.length ≤ KoalaBear.fieldSize ∧
    (exOpening.rounds.map (Layout.area exOpening.stack.height)).sum ≤ 2 ^ 2 ∧
    (exOpening.rounds.map (Layout.area exOpening.stack.height)).sum < KoalaBear.fieldSize ∧
    heightsOf exOpening.rounds = [3, 1] ∧
    exProver.Fair ∧ Transcript exProver exProof ∧
    (∀ c, (exProof c).expected = mle (fun _ => 0) (exProof c).outer.point) ∧
    ∃ k, k < (entries exOpening.columns).length ∧ (entries exOpening.columns).getD k 0 ≠
      columnEval 1 exRow.reverse (heightsOf exOpening.rounds) (fun _ => 0) k := by
  refine ⟨exLayout, exDimensions, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel,
    ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => Nat.zero_le 3, fun _ _ _ _ _ => rfl,
      fun _ _ _ _ => Nat.zero_le 3⟩,
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun c => by simp [exProof, mle],
    0, by simp [exOpening, entries], ?_⟩
  have z : columnEval (1 : Base) exRow.reverse (heightsOf exOpening.rounds) (fun _ => 0) 0 = 0 := by
    simp [columnEval]
  rw [z]
  simp [exOpening, entries]

end Composition.Ziren.Soundness
