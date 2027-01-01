import Projects.Hyperliquid.Funding.Model

namespace Hyperliquid.Funding

theorem rounding_error (mode : Rounding) (n d : Int) (pos : 0 < d) :
    -d < d * rounded mode n d - n ∧ d * rounded mode n d - n < d := by
  have h := Int.emod_add_mul_ediv n d
  have lo := Int.emod_nonneg n (by omega : d ≠ 0)
  have hi := Int.emod_lt_of_pos n pos
  cases mode <;> simp only [rounded]
  · omega
  all_goals split <;> first | omega | rw [Int.mul_add, Int.mul_one]; omega

theorem nearest_error (n d : Int) (pos : 0 < d) :
    -d ≤ 2 * (d * rounded .nearestAway n d - n) ∧
    2 * (d * rounded .nearestAway n d - n) ≤ d := by
  have h := Int.emod_add_mul_ediv n d
  have lo := Int.emod_nonneg n (by omega : d ≠ 0)
  have hi := Int.emod_lt_of_pos n pos
  simp only [rounded]
  split <;> first | omega | rw [Int.mul_add, Int.mul_one]; omega

theorem rounded_exact (mode : Rounding) (k d : Int) (pos : 0 < d) :
    rounded mode (k * d) d = k := by
  cases mode <;> simp [rounded, Int.mul_ediv_cancel k (by omega : d ≠ 0)] <;> omega

theorem rounded_sign (mode : Rounding) (n d : Int) (pos : 0 < d) :
    (0 ≤ n → 0 ≤ rounded mode n d) ∧ (n ≤ 0 → rounded mode n d ≤ 0) := by
  have h := rounding_error mode n d pos
  constructor
  · intro hn
    by_cases neg : rounded mode n d ≤ -1
    · have e := Int.mul_le_mul_of_nonneg_left neg (Int.le_of_lt pos)
      rw [Int.mul_neg, Int.mul_one] at e
      omega
    · omega
  · intro hn
    by_cases hp : 1 ≤ rounded mode n d
    · have e := Int.mul_le_mul_of_nonneg_left hp (Int.le_of_lt pos)
      rw [Int.mul_one] at e
      omega
    · omega

def mirror : Rounding → Rounding
  | .floor => .ceil
  | .ceil => .floor
  | .towardZero => .towardZero
  | .nearestAway => .nearestAway

theorem rounded_neg (mode : Rounding) (n d : Int) (pos : 0 < d) :
    rounded (mirror mode) (-n) d = -rounded mode n d := by
  have lo := Int.emod_nonneg n (by omega : d ≠ 0)
  have hi := Int.emod_lt_of_pos n pos
  have sign := Int.sign_eq_one_of_pos pos
  have abs : (d.natAbs : Int) = d := by omega
  by_cases divides : d ∣ n
  · obtain ⟨k, rfl⟩ := divides
    rw [Int.mul_comm d k, ← Int.neg_mul, rounded_exact _ _ _ pos, rounded_exact _ _ _ pos]
  · have positive : 0 < n % d := by
      rw [Int.dvd_iff_emod_eq_zero] at divides
      omega
    have nz : n ≠ 0 := fun h => divides ⟨0, by simp [h]⟩
    cases mode <;>
      simp only [rounded, mirror, Int.neg_ediv, Int.neg_emod, divides, ↓reduceIte, sign, abs] <;>
      repeat' first | omega | split

theorem clip_bounds (bound x : Int) (h : 0 ≤ bound) :
    -bound ≤ clip bound x ∧ clip bound x ≤ bound := by
  unfold clip
  omega

theorem rate_bounds (mode : Rounding) (p : Int) :
    -cap ≤ hourlyRate mode p ∧ hourlyRate mode p ≤ cap := by
  have bounds := clip_bounds (8 * cap) (rate8 p) (by decide)
  have h := rounding_error mode (clip (8 * cap) (rate8 p)) 8 (by decide)
  unfold hourlyRate
  omega

theorem interest_band (mode : Rounding) (p : Int)
    (lo : interest8 - dampener ≤ p) (hi : p ≤ interest8 + dampener) :
    rate8 p = interest8 ∧ hourlyRate mode p = 12500000000000 := by
  have eq : rate8 p = interest8 := by unfold rate8 clip; omega
  refine ⟨eq, ?_⟩
  rw [hourlyRate, eq]
  cases mode <;> decide

theorem payment_error (mode : Rounding) (size : Int) (oracle : Nat) (r : Int) :
    -denominator < denominator * payment mode size oracle r - numerator size oracle r ∧
    denominator * payment mode size oracle r - numerator size oracle r < denominator :=
  rounding_error _ _ _ (by decide)

theorem direction (mode : Rounding) (size : Int) (oracle : Nat) (r : Int) :
    (0 ≤ size * r → payment mode size oracle r ≤ 0) ∧
    (size * r ≤ 0 → 0 ≤ payment mode size oracle r) := by
  have sign := rounded_sign mode (numerator size oracle r) denominator (by decide)
  have formula : numerator size oracle r = -((size * r) * oracle) := by
    rw [numerator, Int.neg_mul, Int.neg_mul, Int.mul_assoc, Int.mul_comm (oracle : Int),
      ← Int.mul_assoc]
  constructor
  · intro h
    apply sign.2
    rw [formula]
    exact Int.neg_nonpos_of_nonneg (Int.mul_nonneg h (by omega))
  · intro h
    apply sign.1
    rw [formula]
    have hx := Int.mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ (oracle : Int) by omega)
    omega

/-- Equal and opposite positions conserve value under dual debit/credit
    rounding. Toward-zero and nearest-away are their own duals. -/
theorem balanced (mode : Rounding) (size : Int) (oracle : Nat) (r : Int) :
    payment mode size oracle r + payment (mirror mode) (-size) oracle r = 0 := by
  have h : numerator (-size) oracle r = -numerator size oracle r := by
    simp [numerator, Int.neg_mul]
  unfold payment
  rw [h, rounded_neg _ _ _ (by decide)]
  omega

theorem policy_range (mode : Rounding) (n d : Int) (hd : 0 < d) :
    rounded .floor n d ≤ rounded mode n d ∧ rounded mode n d ≤ rounded .ceil n d := by
  cases mode <;> simp only [rounded] <;> repeat' first | omega | split

theorem due_add {start mid stop : Nat} (h₁ : start ≤ mid) (h₂ : mid ≤ stop) :
    due start stop = due start mid + due mid stop := by
  have a := Nat.div_le_div_right (c := hourMs) h₁
  have b := Nat.div_le_div_right (c := hourMs) h₂
  unfold due
  omega

theorem boundaries (last now : Nat) :
    (due last now = 0 ↔ now < nextBoundary last) ∧
    (due last now = 1 ↔ nextBoundary last ≤ now ∧ now < nextBoundary last + hourMs) := by
  unfold due nextBoundary hourMs
  omega

theorem within_hour (mode : Rounding) (s : Account) (now : Nat) :
    advance mode s now none = some {s with lastMs := now} ↔
      s.lastMs ≤ now ∧ now < nextBoundary s.lastMs := by
  rw [← (boundaries s.lastMs now).1]
  simp [advance]

theorem charge_iff (mode : Rounding) (s t : Account) (now : Nat) (x : Snapshot) :
    advance mode s now (some x) = some t ↔
      s.lastMs ≤ now ∧ due s.lastMs now = 1 ∧ x.boundary = nextBoundary s.lastMs ∧
      0 < x.oracle ∧ -cap ≤ x.rate ∧ x.rate ≤ cap ∧
      t.lastMs = now ∧ t.balance = s.balance + payment mode x.position x.oracle x.rate := by
  cases t
  simp [advance, valid, and_assoc]
  omega

theorem mark_irrelevant (mode : Rounding) (s : Account) (now : Nat) (x : Snapshot) (mark : Nat) :
    advance mode s now (some {x with mark}) = advance mode s now (some x) := rfl

theorem no_recharge (mode : Rounding) (s t : Account) (now : Nat) (x : Snapshot)
    (ok : advance mode s now (some x) = some t) (later : Nat) (y : Snapshot)
    (same : y.boundary = x.boundary) :
    advance mode t later (some y) = none := by
  obtain ⟨_, dueNow, atSlot, _, _, _, next, _⟩ := (charge_iff _ _ _ _ _).mp ok
  have passed := ((boundaries _ _).2.mp dueNow).1
  have future : t.lastMs < nextBoundary t.lastMs := by
    rw [← (boundaries _ _).1]
    simp [due]
  cases retry : advance mode t later (some y) with
  | none => rfl
  | some u =>
    have slot := ((charge_iff _ _ _ _ _).mp retry).2.2.1
    omega

theorem reject_gap (mode : Rounding) (s : Account) (now : Nat) (x : Option Snapshot)
    (gap : 1 < due s.lastMs now) : advance mode s now x = none := by
  have h₀ : due s.lastMs now ≠ 0 := by omega
  have h₁ : due s.lastMs now ≠ 1 := by omega
  cases x <;> simp [advance, h₀, h₁]

theorem sample_exact (mode : Rounding) (x : Prices) (positive : 0 < x.oracle)
    (p : Int) (exactRatio : impactDifference x * rateScale = p * x.oracle) :
    sample mode x = some p := by
  have valid : 0 < (x.oracle : Int) := by omega
  simp [sample, Nat.ne_of_gt positive, exactRatio, rounded_exact mode p _ valid]

theorem reconstruction_bounds (mode : Rounding) (xs : List Prices) (r : Int)
    (ok : fromSamples mode xs = some r) :
    xs.length = samplesPerHour ∧ -cap ≤ r ∧ r ≤ cap := by
  unfold fromSamples at ok
  split at ok
  · contradiction
  · rename_i len
    refine ⟨by omega, ?_⟩
    cases h : xs.mapM (sample mode) with
    | none => simp [h] at ok
    | some ps =>
      simp [h] at ok
      rw [← ok]
      exact rate_bounds _ _

theorem saturated (mode : Rounding) (p : Int) :
    (8 * cap ≤ rate8 p → hourlyRate mode p = cap) ∧
    (rate8 p ≤ -(8 * cap) → hourlyRate mode p = -cap) := by
  have positive : 0 < cap := by decide
  constructor
  · intro h
    have eq : clip (8 * cap) (rate8 p) = cap * 8 := by unfold clip; omega
    rw [hourlyRate, eq, rounded_exact _ _ _ (by decide)]
  · intro h
    have eq : clip (8 * cap) (rate8 p) = -cap * 8 := by unfold clip; omega
    rw [hourlyRate, eq, rounded_exact _ _ _ (by decide)]

theorem narrow (n d : Int) : rounded .ceil n d - rounded .floor n d ≤ 1 := by
  simp only [rounded]
  split <;> omega

end Hyperliquid.Funding
