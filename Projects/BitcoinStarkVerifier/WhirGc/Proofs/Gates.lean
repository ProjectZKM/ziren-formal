import Projects.BitcoinStarkVerifier.WhirGc.Generated.Gates
import Lib.Arithmetic

/-! Correctness of the recorded Boolean gadgets for all inputs.

The readers below follow the recursive structure of the Rust generators. A
reader consumes a gate list and fails at the first gate that differs from the
expected request. Each specification holds for every wire assignment that
satisfies the consumed gates. The kernel then runs the readers on the recorded
lists, so the final theorems concern the recorded data alone. -/
open BitcoinTape

namespace Proofs.BitcoinStarkVerifier.WhirGc.Gates

/-! ### Reading a gate list -/

def Reader (α : Type) := List Gate → Option (α × List Gate)

instance : Monad Reader where
  pure a gs := some (a, gs)
  bind m f gs := match m gs with
    | some (a, rest) => f a rest
    | none => none

def fail {α : Type} : Reader α := fun _ => none

def need (b : Bool) : Reader Unit := fun gs => if b then some ((), gs) else none

/-- Read one gate with the given operation and operands. -/
def emit (op : Op) (x y : Nat) : Reader Nat
  | [] => none
  | g :: gs => if g.op = op ∧ g.x = x ∧ g.y = y then some (g.out, gs) else none

section
variable {v : Nat → Bool} {α β : Type}

def Sat (v : Nat → Bool) (gs : List Gate) : Prop :=
  ∀ g ∈ gs, v g.out = g.op.eval (v g.x) (v g.y)

def Spec (v : Nat → Bool) (m : Reader α) (P : α → Prop) : Prop :=
  ∀ gs a rest, m gs = some (a, rest) → Sat v gs → P a ∧ Sat v rest

theorem spec_pure {a : α} {P : α → Prop} (h : P a) : Spec v (pure a : Reader α) P := by
  intro gs b rest hr hs
  obtain ⟨rfl, rfl⟩ : a = b ∧ gs = rest := by simpa [pure] using hr
  exact ⟨h, hs⟩

theorem spec_bind {m : Reader α} {f : α → Reader β} {P : α → Prop} {Q : β → Prop}
    (hm : Spec v m P) (hf : ∀ a, P a → Spec v (f a) Q) : Spec v (m >>= f) Q := by
  intro gs b rest hr hs
  simp only [bind] at hr
  split at hr
  · rename_i a mid h
    obtain ⟨ha, hmid⟩ := hm _ _ _ h hs
    exact hf a ha _ _ _ hr hmid
  · cases hr

theorem spec_mono {m : Reader α} {P Q : α → Prop} (hm : Spec v m P) (h : ∀ a, P a → Q a) :
    Spec v m Q := fun gs a rest hr hs => (hm gs a rest hr hs).imp_left (h a)

theorem spec_fail {P : α → Prop} : Spec v (fail : Reader α) P := by
  intro gs a rest hr
  cases hr

theorem spec_need {b : Bool} : Spec v (need b) fun _ => b = true := by
  intro gs a rest hr hs
  cases b
  · cases hr
  · obtain ⟨_, rfl⟩ : () = a ∧ gs = rest := by simpa [need] using hr
    exact ⟨rfl, hs⟩

theorem spec_emit {op : Op} {x y : Nat} :
    Spec v (emit op x y) fun w => v w = op.eval (v x) (v y) := by
  intro gs a rest hr hs
  cases gs with
  | nil => cases hr
  | cons g gs =>
    simp only [emit] at hr
    split at hr
    · rename_i h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨rfl, rfl⟩ : g.out = a ∧ gs = rest := by simpa using hr
      exact ⟨hs g List.mem_cons_self, fun k hk => hs k (List.mem_cons_of_mem _ hk)⟩
    · cases hr

end

/-- The reader accepts the whole recorded list and returns its output wires. -/
def Matches (m : Reader (List Nat)) (c : Circuit) : Bool :=
  match m c.gates with
  | some (out, []) => decide (out = c.out)
  | _ => false

theorem apply_match {m : Reader (List Nat)} {c : Circuit} {v : Nat → Bool} {P : List Nat → Prop}
    (hc : Matches m c = true) (hv : c.Holds v) (hm : Spec v m P) : P c.out := by
  unfold Matches at hc
  split at hc
  · rename_i out h
    rw [← of_decide_eq_true hc]
    exact (hm _ _ _ h hv.2.2).1
  · cases hc

/-! ### Words -/

theorem word_lt (v : Nat → Bool) (ws : List Nat) : word v ws < 2^ws.length := by
  induction ws with
  | nil => simp [word]
  | cons w ws ih =>
    have := Bool.toNat_le (v w)
    simp only [word, List.length_cons, Nat.pow_succ]
    omega

theorem word_split (v : Nat → Bool) (n : Nat) (ws : List Nat) :
    word v ws = word v (ws.take n) + 2^n * word v (ws.drop n) := by
  induction n generalizing ws with
  | zero => simp [word]
  | succ n ih =>
    cases ws with
    | nil => simp [word]
    | cons w ws =>
      simp only [word, List.take_succ_cons, List.drop_succ_cons]
      rw [ih ws, Nat.pow_succ]
      ring

theorem word_take (v : Nat → Bool) {n : Nat} {ws : List Nat} (h : word v ws < 2^n) :
    word v (ws.take n) = word v ws := by
  have := word_split v n ws
  rcases Nat.eq_zero_or_pos (word v (ws.drop n)) with hz | hp
  · rw [hz] at this; omega
  · have := Nat.le_mul_of_pos_right (2^n) hp
    omega

private theorem carry_mod {s n k : Nat} (hs : s < 2) : s + 2 * (n % 2^k) = (s + 2 * n) % 2^(k+1) := by
  rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mod_mul]
  congr 1
  · omega
  · congr 2; omega

def bit (v : Nat → Bool) (w : Nat) : Nat := (v w).toNat

/-- An absent operand or carry counts as zero. -/
def obit (v : Nat → Bool) : Option Nat → Nat
  | none => 0
  | some w => bit v w

theorem bit_lt (v : Nat → Bool) (w : Nat) : bit v w < 2 := Bool.toNat_lt (v w)

theorem word_head (v : Nat → Bool) (ws : List Nat) :
    word v ws = obit v ws.head? + 2 * word v ws.tail := by
  cases ws <;> simp [word, obit, bit]

/-! ### Adders -/

def fullAdder (x y c : Nat) : Reader (Nat × Nat) := do
  let xy ← emit .xor x y
  let s ← emit .xor xy c
  let xc ← emit .xor x c
  let yc ← emit .xor y c
  let t ← emit .and xc yc
  let carry ← emit .xor c t
  pure (s, carry)

theorem full_adder {v : Nat → Bool} (x y c : Nat) :
    Spec v (fullAdder x y c) fun r => bit v r.1 + 2 * bit v r.2 = bit v x + bit v y + bit v c := by
  refine spec_bind spec_emit fun xy h1 => spec_bind spec_emit fun s h2 =>
    spec_bind spec_emit fun xc h3 => spec_bind spec_emit fun yc h4 =>
    spec_bind spec_emit fun t h5 => spec_bind spec_emit fun carry h6 => spec_pure ?_
  simp only [bit, h6, h5, h4, h3, h2, h1, Op.eval]
  cases v x <;> cases v y <;> cases v c <;> rfl

def halfAdder (x y : Nat) : Reader (Nat × Nat) := do
  let s ← emit .xor x y
  let c ← emit .and x y
  pure (s, c)

theorem half_adder {v : Nat → Bool} (x y : Nat) :
    Spec v (halfAdder x y) fun r => bit v r.1 + 2 * bit v r.2 = bit v x + bit v y := by
  refine spec_bind spec_emit fun s h1 => spec_bind spec_emit fun c h2 => spec_pure ?_
  simp only [bit, h1, h2, Op.eval]
  cases v x <;> cases v y <;> rfl

/-- One bit of `add_const`. -/
def constStep : Option Nat → Bool → Option Nat → Reader (Nat × Option Nat)
  | none, false, none => pure (0, none)
  | none, false, some c => pure (c, none)
  | none, true, none => pure (1, none)
  | none, true, some c => do
    let s ← emit .xor c 1
    pure (s, some c)
  | some w, false, none => pure (w, none)
  | some w, false, some c => do
    let (s, k) ← halfAdder w c
    pure (s, some k)
  | some w, true, none => do
    let s ← emit .xor w 1
    pure (s, some w)
  | some w, true, some c => do
    let t ← emit .xor w c
    let s ← emit .xor t 1
    let k ← emit .or w c
    pure (s, some k)

theorem const_step {v : Nat → Bool} (h0 : v 0 = false) (h1 : v 1 = true)
    (x : Option Nat) (b : Bool) (c : Option Nat) :
    Spec v (constStep x b c) fun r =>
      bit v r.1 + 2 * obit v r.2 = obit v x + b.toNat + obit v c := by
  cases x <;> cases b <;> cases c <;> simp only [constStep]
  · exact spec_pure (by simp [bit, obit, h0])
  · exact spec_pure (by simp [bit, obit])
  · exact spec_pure (by simp [bit, obit, h1])
  · rename_i c
    refine spec_bind spec_emit fun s hs => spec_pure ?_
    simp only [bit, obit, hs, Op.eval, h1]
    cases v c <;> rfl
  · exact spec_pure (by simp [bit, obit])
  · exact spec_bind (half_adder _ _) fun r hr => spec_pure (by simpa [obit] using hr)
  · rename_i w
    refine spec_bind spec_emit fun s hs => spec_pure ?_
    simp only [bit, obit, hs, Op.eval, h1]
    cases v w <;> rfl
  · rename_i w c
    refine spec_bind spec_emit fun t ht => spec_bind spec_emit fun s hs =>
      spec_bind spec_emit fun k hk => spec_pure ?_
    simp only [bit, obit, ht, hs, hk, Op.eval, h1]
    cases v w <;> cases v c <;> rfl

def addConst (x : List Nat) (c : Nat) : Nat → Option Nat → Reader (List Nat)
  | 0, _ => pure []
  | n+1, carry => do
    let (s, k) ← constStep x.head? (c % 2 == 1) carry
    let rest ← addConst x.tail (c / 2) n k
    pure (s :: rest)

theorem add_const {v : Nat → Bool} (h0 : v 0 = false) (h1 : v 1 = true)
    (n : Nat) (x : List Nat) (c : Nat) (carry : Option Nat) :
    Spec v (addConst x c n carry) fun out =>
      out.length = n ∧ word v out = (word v x + c + obit v carry) % 2^n := by
  induction n generalizing x c carry with
  | zero => exact spec_pure (by simp [word, Nat.mod_one])
  | succ n ih =>
    refine spec_bind (const_step h0 h1 _ _ _) fun r hr =>
      spec_bind (ih _ _ _) fun rest ⟨hl, hw⟩ => spec_pure ⟨by simp [hl], ?_⟩
    have hb := bit_lt v r.1
    have hc : (c % 2 == 1).toNat = c % 2 := by
      rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h]
    have hx := word_head v x
    rw [hc] at hr
    change bit v r.1 + 2 * word v rest = _
    rw [hw, carry_mod hb]
    congr 1
    omega

def subConst (x : List Nat) (c n : Nat) : Reader (List Nat × Nat) := do
  need (decide (c ≤ 2^n))
  let out ← addConst x (2^n - c) (n+1) none
  pure (out.take n, out.getD n 0)

theorem sub_const {v : Nat → Bool} (h0 : v 0 = false) (h1 : v 1 = true)
    {x : List Nat} {c n : Nat} (hx : word v x < 2^n) :
    Spec v (subConst x c n) fun r => r.1.length = n ∧ v r.2 = decide (c ≤ word v x) ∧
      (c ≤ word v x → word v r.1 = word v x - c) := by
  refine spec_bind spec_need fun _ hc => spec_bind (add_const h0 h1 _ _ _ _) fun out ⟨hl, hw⟩ =>
    spec_pure ⟨by simp [hl], ?_⟩
  have hc := of_decide_eq_true hc
  have split := word_split v n out
  have low := word_lt v (out.take n)
  have hlen : (out.take n).length = n := by simp [hl]
  rw [hlen] at low
  have hn : n < out.length := by omega
  have hdrop : out.drop n = [out.getD n 0] := by
    rw [List.drop_eq_getElem_cons hn, List.drop_eq_nil_of_le (by omega), List.getD_eq_getElem _ _ hn]
  rw [hdrop] at split
  have hlt : word v x + (2^n - c) + obit v none < 2^(n+1) := by
    simp only [obit, Nat.pow_succ]; omega
  rw [Nat.mod_eq_of_lt hlt] at hw
  simp only [word, obit] at split hw
  cases hb : v (out.getD n 0) with
  | false =>
    simp only [hb, Bool.toNat_false] at split
    have : ¬ c ≤ word v x := by omega
    simp [this]
  | true =>
    simp only [hb, Bool.toNat_true] at split
    have : c ≤ word v x := by omega
    simp only [this, decide_true, true_and, true_implies]
    omega

/-- Negation of one bit, where an absent bit counts as zero. -/
def negate : Option Nat → Reader Nat
  | none => pure 1
  | some w => emit .xor w 1

theorem negate_spec {v : Nat → Bool} (h1 : v 1 = true) (w : Option Nat) :
    Spec v (negate w) fun b => bit v b + obit v w = 1 := by
  cases w with
  | none => exact spec_pure (by simp [bit, obit, h1])
  | some w =>
    refine spec_mono spec_emit fun b hb => ?_
    simp only [bit, obit, hb, Op.eval, h1]
    cases v w <;> rfl

def complement (y : List Nat) : Nat → Reader (List Nat)
  | 0 => pure []
  | n+1 => do
    let b ← negate y.head?
    let rest ← complement y.tail n
    pure (b :: rest)

theorem complement_spec {v : Nat → Bool} (h1 : v 1 = true) (n : Nat) (y : List Nat) :
    Spec v (complement y n) fun out =>
      out.length = n ∧ word v out + word v y % 2^n + 1 = 2^n := by
  induction n generalizing y with
  | zero => exact spec_pure (by simp [word, Nat.mod_one])
  | succ n ih =>
    refine spec_bind (negate_spec h1 _) fun b hb => spec_bind (ih _) fun rest ⟨hl, hw⟩ =>
      spec_pure ⟨by simp [hl], ?_⟩
    have hy := word_head v y
    have ho : obit v y.head? < 2 := by omega
    have hm := carry_mod (n := word v y.tail) (k := n) ho
    rw [hy, ← hm]
    change bit v b + 2 * word v rest + _ + 1 = _
    rw [Nat.pow_succ]
    omega

def addWords (x : List Nat) : List Nat → Nat → Reader (List Nat)
  | [], _ => pure []
  | n :: ns, carry => do
    let (s, k) ← fullAdder (x.headD 0) n carry
    let rest ← addWords x.tail ns k
    pure (s :: rest)

theorem add_words {v : Nat → Bool} (h0 : v 0 = false) (ys x : List Nat) (carry : Nat) :
    Spec v (addWords x ys carry) fun out => out.length = ys.length ∧
      word v out = (word v x + word v ys + bit v carry) % 2^ys.length := by
  induction ys generalizing x carry with
  | nil => exact spec_pure (by simp [word, Nat.mod_one])
  | cons y ys ih =>
    refine spec_bind (full_adder _ _ _) fun r hr => spec_bind (ih _ _) fun rest ⟨hl, hw⟩ =>
      spec_pure ⟨by simp [hl], ?_⟩
    have hx := word_head v x
    have hd : bit v (x.headD 0) = obit v x.head? := by
      cases x <;> simp [bit, obit, h0]
    change bit v r.1 + 2 * word v rest = (word v x + (bit v y + 2 * word v ys) + _) % _
    rw [hw, carry_mod (bit_lt v r.1), List.length_cons]
    congr 1
    omega

def subWords (x y : List Nat) (n : Nat) : Reader (List Nat) := do
  let ny ← complement y n
  addWords x ny 1

theorem sub_words {v : Nat → Bool} (h0 : v 0 = false) (h1 : v 1 = true)
    {x y : List Nat} {n : Nat} (hx : word v x < 2^n) (hy : word v y ≤ word v x) :
    Spec v (subWords x y n) fun out => out.length = n ∧ word v out = word v x - word v y := by
  refine spec_bind (complement_spec h1 _ _) fun ny ⟨hl, hw⟩ =>
    spec_mono (add_words h0 _ _ _) fun out ⟨hlen, ho⟩ => ⟨by rw [hlen, hl], ?_⟩
  rw [hl] at ho
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hy hx)] at hw
  have : word v x + word v ny + bit v 1 = word v x - word v y + 2^n := by
    simp only [bit, h1, Bool.toNat_true]; omega
  rw [ho, this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

def mux (sel : Nat) : List Nat → List Nat → Reader (List Nat)
  | [], [] => pure []
  | p :: ps, q :: qs => do
    let d ← emit .xor p q
    let t ← emit .and sel d
    let r ← emit .xor p t
    let rest ← mux sel ps qs
    pure (r :: rest)
  | _, _ => fail

theorem mux_spec {v : Nat → Bool} (sel : Nat) (x y : List Nat) :
    Spec v (mux sel x y) fun out => word v out = if v sel then word v y else word v x := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact spec_pure (by simp [word])
    | cons q qs => exact spec_fail
  | cons p ps ih =>
    cases y with
    | nil => exact spec_fail
    | cons q qs =>
      refine spec_bind spec_emit fun d hd => spec_bind spec_emit fun t ht =>
        spec_bind spec_emit fun r hr => spec_bind (ih _) fun rest hrest => spec_pure ?_
      simp only [word, hrest, hr, ht, hd, Op.eval]
      cases v sel <;> cases v p <;> cases v q <;> rfl

/-! ### Columns -/

/-- Number of set wires in a column and value of weighted columns. -/
def tally (v : Nat → Bool) : List Nat → Nat
  | [] => 0
  | w :: ws => bit v w + tally v ws

def total (v : Nat → Bool) : List (List Nat) → Nat
  | [] => 0
  | c :: cs => tally v c + 2 * total v cs

theorem tally_append (v : Nat → Bool) (a b : List Nat) : tally v (a ++ b) = tally v a + tally v b := by
  induction a with
  | nil => simp [tally]
  | cons w a ih => simp only [List.cons_append, tally, ih]; omega

def push : List (List Nat) → Nat → Nat → List (List Nat)
  | [], 0, w => [[w]]
  | [], k+1, w => [] :: push [] k w
  | c :: cs, 0, w => (c ++ [w]) :: cs
  | c :: cs, k+1, w => c :: push cs k w

theorem total_push (v : Nat → Bool) (k : Nat) (cs : List (List Nat)) (w : Nat) :
    total v (push cs k w) = total v cs + 2^k * bit v w := by
  induction k generalizing cs with
  | zero => cases cs <;> simp [push, total, tally, tally_append]; omega
  | succ k ih => cases cs <;> simp only [push, total, tally, ih, Nat.pow_succ] <;> ring

def column : List Nat → Reader (List Nat × List Nat)
  | x :: y :: z :: rest => do
    let (s, c) ← fullAdder x y z
    let (ss, cs) ← column rest
    pure (s :: ss, c :: cs)
  | [x, y] => do
    let (s, c) ← halfAdder x y
    pure ([s], [c])
  | [x] => pure ([x], [])
  | [] => pure ([], [])

theorem column_spec {v : Nat → Bool} (ws : List Nat) :
    Spec v (column ws) fun r => tally v r.1 + 2 * tally v r.2 = tally v ws := by
  induction ws using column.induct with
  | case1 x y z rest ih =>
    refine spec_bind (full_adder _ _ _) fun r hr => spec_bind ih fun q hq => spec_pure ?_
    simp only [tally]
    omega
  | case2 x y =>
    refine spec_bind (half_adder _ _) fun r hr => spec_pure ?_
    simp only [tally]
    omega
  | case3 x => exact spec_pure (by simp [tally])
  | case4 => exact spec_pure (by simp [tally])

/-- One round of carry-save compression with the carries from the column below. -/
def layer : List (List Nat) → List Nat → Reader (List (List Nat))
  | [], carries => pure (if carries.isEmpty then [] else [carries])
  | c :: cs, carries => do
    let (s, k) ← column c
    let rest ← layer cs k
    pure ((carries ++ s) :: rest)

theorem layer_spec {v : Nat → Bool} (cs : List (List Nat)) (carries : List Nat) :
    Spec v (layer cs carries) fun out => total v out = total v cs + tally v carries := by
  induction cs generalizing carries with
  | nil => cases carries <;> exact spec_pure (by simp [total, tally])
  | cons c cs ih =>
    refine spec_bind (column_spec _) fun r hr => spec_bind (ih _) fun rest h => spec_pure ?_
    simp only [total, tally_append]
    omega

def rippleStep : List Nat → Option Nat → Reader (Nat × Option Nat)
  | [], none => pure (0, none)
  | [], some c => pure (c, none)
  | [x], none => pure (x, none)
  | [x], some c => do
    let (s, k) ← halfAdder x c
    pure (s, some k)
  | [x, y], none => do
    let (s, k) ← halfAdder x y
    pure (s, some k)
  | [x, y], some c => do
    let (s, k) ← fullAdder x y c
    pure (s, some k)
  | _, _ => fail

theorem ripple_step {v : Nat → Bool} (h0 : v 0 = false) (c : List Nat) (carry : Option Nat) :
    Spec v (rippleStep c carry) fun r =>
      bit v r.1 + 2 * obit v r.2 = tally v c + obit v carry := by
  match c, carry with
  | [], none => exact spec_pure (by simp [bit, obit, tally, h0])
  | [], some c => exact spec_pure (by simp [obit, tally])
  | [x], none => exact spec_pure (by simp [obit, tally])
  | [x], some c =>
    exact spec_bind (half_adder _ _) fun r hr => spec_pure (by simpa [obit, tally] using hr)
  | [x, y], none =>
    exact spec_bind (half_adder _ _) fun r hr => spec_pure (by simpa [obit, tally] using hr)
  | [x, y], some c =>
    exact spec_bind (full_adder _ _ _) fun r hr =>
      spec_pure (by simpa [obit, tally, Nat.add_assoc] using hr)
  | _ :: _ :: _ :: _, none => exact spec_fail
  | _ :: _ :: _ :: _, some _ => exact spec_fail

def ripple : List (List Nat) → Option Nat → Reader (List Nat)
  | [], none => pure []
  | [], some c => pure [c]
  | c :: cs, carry => do
    let (s, k) ← rippleStep c carry
    let rest ← ripple cs k
    pure (s :: rest)

theorem ripple_spec {v : Nat → Bool} (h0 : v 0 = false) (cs : List (List Nat)) (carry : Option Nat) :
    Spec v (ripple cs carry) fun out => word v out = total v cs + obit v carry := by
  induction cs generalizing carry with
  | nil => cases carry <;> exact spec_pure (by simp [word, total, obit, bit])
  | cons c cs ih =>
    refine spec_bind (ripple_step h0 _ _) fun r hr => spec_bind (ih _) fun rest h => spec_pure ?_
    change bit v r.1 + 2 * word v rest = _
    simp only [total]
    omega

def compress : Nat → List (List Nat) → Reader (List Nat)
  | 0, _ => fail
  | n+1, cs =>
    if cs.all (·.length ≤ 2) then ripple cs none else do
      let next ← layer cs []
      compress n next

theorem compress_spec {v : Nat → Bool} (h0 : v 0 = false) (n : Nat) (cs : List (List Nat)) :
    Spec v (compress n cs) fun out => word v out = total v cs := by
  induction n generalizing cs with
  | zero => exact spec_fail
  | succ n ih =>
    simp only [compress]
    split
    · exact ripple_spec h0 cs none
    · refine spec_bind (layer_spec _ _) fun next hn => spec_mono (ih _) fun out ho => ?_
      rw [ho, hn]; rfl

/-! ### Tests and one-step reductions -/

/-- The KoalaBear prime as evaluated by the readers. -/
def prime : Nat := 2130706433

/-- One conditional subtraction, returning both the test and the result. -/
def subtractIf (x : List Nat) (c n : Nat) : Reader (List Nat) := do
  let (d, ok) ← subConst x c n
  mux ok x d

theorem subtract_if {v : Nat → Bool} (h0 : v 0 = false) (h1 : v 1 = true)
    {x : List Nat} {c n : Nat} (hx : word v x < 2^n) :
    Spec v (subtractIf x c n) fun out =>
      word v out = if c ≤ word v x then word v x - c else word v x := by
  refine spec_bind (sub_const h0 h1 hx) fun r ⟨_, hs, hd⟩ => spec_mono (mux_spec _ _ _) fun out ho => ?_
  rw [ho, hs]
  by_cases h : c ≤ word v x <;> simp [h, hd]

def canonical (x : List Nat) : Reader (List Nat) := do
  let (_, ge) ← subConst x prime 31
  let out ← emit .xor ge 1
  pure [out]

def pairs : List Nat → Reader (List Nat)
  | x :: y :: rest => do
    let w ← emit .or x y
    let ws ← pairs rest
    pure (w :: ws)
  | ws => pure ws

def orAll : Nat → List Nat → Reader Nat
  | _, [] => pure 0
  | _, [w] => pure w
  | 0, _ => fail
  | n+1, ws => do
    let next ← pairs ws
    orAll n next

def zero (xs : List Nat) : Reader (List Nat) := do
  let o ← orAll xs.length xs
  let out ← emit .xor o 1
  pure [out]

theorem pairs_spec {v : Nat → Bool} (ws : List Nat) :
    Spec v (pairs ws) fun out => (∃ w ∈ out, v w = true) ↔ ∃ w ∈ ws, v w = true := by
  induction ws using pairs.induct with
  | case1 x y rest ih =>
    refine spec_bind spec_emit fun w hw => spec_bind ih fun ws h => spec_pure ?_
    simp only [List.exists_mem_cons_iff, h, hw, Op.eval, Bool.or_eq_true, or_assoc]
  | case2 ws h =>
    rw [pairs.eq_2 _ h]
    exact spec_pure Iff.rfl

theorem or_all {v : Nat → Bool} (h0 : v 0 = false) (n : Nat) (ws : List Nat) :
    Spec v (orAll n ws) fun o => v o = true ↔ ∃ w ∈ ws, v w = true := by
  induction n generalizing ws with
  | zero =>
    match ws with
    | [] => exact spec_pure (by simp [h0])
    | [w] => exact spec_pure (by simp)
    | _ :: _ :: _ => exact spec_fail
  | succ n ih =>
    match ws with
    | [] => exact spec_pure (by simp [h0])
    | [w] => exact spec_pure (by simp)
    | _ :: _ :: _ =>
      exact spec_bind (pairs_spec _) fun next hn => spec_mono (ih _) fun o ho => ho.trans hn

theorem word_zero (v : Nat → Bool) (ws : List Nat) : word v ws = 0 ↔ ¬ ∃ w ∈ ws, v w = true := by
  induction ws with
  | nil => simp [word]
  | cons w ws ih =>
    simp only [word, List.exists_mem_cons_iff, not_or, ← ih]
    cases v w <;> simp

/-! ### Modular reduction -/

/-- Partial products of one bit of the left operand. -/
def partials (x : Nat) : List Nat → Nat → List (List Nat) → Reader (List (List Nat))
  | [], _, cs => pure cs
  | y :: ys, k, cs => do
    let w ← emit .and x y
    partials x ys (k+1) (push cs k w)

theorem partials_spec {v : Nat → Bool} (x : Nat) (ys : List Nat) (k : Nat) (cs : List (List Nat)) :
    Spec v (partials x ys k cs) fun out =>
      total v out = total v cs + 2^k * (bit v x * word v ys) := by
  induction ys generalizing k cs with
  | nil => exact spec_pure (by simp [word])
  | cons y ys ih =>
    refine spec_bind spec_emit fun w hw => spec_mono (ih _ _) fun out ho => ?_
    have hb : bit v w = bit v x * bit v y := by
      simp only [bit, hw, Op.eval]
      cases v x <;> cases v y <;> rfl
    rw [ho, total_push, hb, word, ← bit, Nat.pow_succ]
    ring

def products : List Nat → List Nat → Nat → List (List Nat) → Reader (List (List Nat))
  | [], _, _, cs => pure cs
  | x :: xs, ys, k, cs => do
    let next ← partials x ys k cs
    products xs ys (k+1) next

theorem products_spec {v : Nat → Bool} (xs ys : List Nat) (k : Nat) (cs : List (List Nat)) :
    Spec v (products xs ys k cs) fun out =>
      total v out = total v cs + 2^k * (word v xs * word v ys) := by
  induction xs generalizing k cs with
  | nil => exact spec_pure (by simp [word])
  | cons x xs ih =>
    refine spec_bind (partials_spec _ _ _ _) fun next hn => spec_mono (ih _ _) fun out ho => ?_
    rw [ho, hn, word, ← bit, Nat.pow_succ]
    ring

/-- Move each wire of weight `31 + k` to weight `24 + k` on its own side and
weight `k` on the other side. -/
def spillColumn : List Nat → Nat → List (List Nat) × List (List Nat) →
    List (List Nat) × List (List Nat)
  | [], _, s => s
  | w :: ws, k, (a, b) => spillColumn ws k (push a (24+k) w, push b k w)

def spill : List (List Nat) → Nat → List (List Nat) × List (List Nat) →
    List (List Nat) × List (List Nat)
  | [], _, s => s
  | c :: cs, k, s => spill cs (k+1) (spillColumn c k s)

def foldSide (a b : List (List Nat)) : List (List Nat) × List (List Nat) :=
  spill (a.drop 31) 0 (a.take 31, b)

abbrev F := ZMod prime

/-- The residue represented by positive and negative columns. -/
def residue (v : Nat → Bool) (s : List (List Nat) × List (List Nat)) : F :=
  (total v s.1 : F) - total v s.2

private theorem radix : (2 : F)^31 = 2^24 - 1 := by
  have h : ((2^31 + 1 : ℕ) : F) = ((2^24 : ℕ) : F) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by decide)
  push_cast at h
  linear_combination h

theorem spill_column (v : Nat → Bool) (ws : List Nat) (k : Nat)
    (s : List (List Nat) × List (List Nat)) :
    residue v (spillColumn ws k s) = residue v s + 2^31 * (2^k * (tally v ws : F)) := by
  induction ws generalizing s with
  | nil => simp [spillColumn, tally]
  | cons w ws ih =>
    obtain ⟨a, b⟩ := s
    rw [spillColumn, ih]
    simp only [residue, total_push, tally]
    push_cast
    rw [pow_add]
    linear_combination (-(2:F)^k * (bit v w : F)) * radix

theorem spill_spec (v : Nat → Bool) (cs : List (List Nat)) (k : Nat)
    (s : List (List Nat) × List (List Nat)) :
    residue v (spill cs k s) = residue v s + 2^31 * (2^k * (total v cs : F)) := by
  induction cs generalizing k s with
  | nil => simp [spill, total]
  | cons c cs ih =>
    simp only [spill, ih, spill_column, total]
    push_cast
    ring

theorem total_split (v : Nat → Bool) (n : Nat) (cs : List (List Nat)) :
    total v cs = total v (cs.take n) + 2^n * total v (cs.drop n) := by
  induction n generalizing cs with
  | zero => simp [total]
  | succ n ih =>
    cases cs with
    | nil => simp [total]
    | cons c cs =>
      simp only [total, List.take_succ_cons, List.drop_succ_cons]
      rw [ih cs, Nat.pow_succ]
      ring

theorem fold_side (v : Nat → Bool) (a b : List (List Nat)) :
    residue v (foldSide a b) = residue v (a, b) := by
  have h := congrArg (Nat.cast (R := F)) (total_split v 31 a)
  push_cast at h
  rw [foldSide, spill_spec]
  simp only [residue, h]
  ring

def foldAll : Nat → List (List Nat) → List (List Nat) → Reader (List (List Nat) × List (List Nat))
  | 0, _, _ => fail
  | n+1, pos, neg =>
    if (pos.drop 31).all (·.isEmpty) && (neg.drop 31).all (·.isEmpty) then pure (pos, neg) else
      let a := foldSide pos neg
      let b := foldSide a.2 a.1
      foldAll n b.2 b.1

theorem fold_all {v : Nat → Bool} (n : Nat) (pos neg : List (List Nat)) :
    Spec v (foldAll n pos neg) fun r => residue v r = residue v (pos, neg) := by
  induction n generalizing pos neg with
  | zero => exact spec_fail
  | succ n ih =>
    simp only [foldAll]
    split
    · exact spec_pure rfl
    · refine spec_mono (ih _ _) fun r hr => ?_
      have h1 := fold_side v pos neg
      have h2 := fold_side v (foldSide pos neg).2 (foldSide pos neg).1
      simp only [residue] at hr h1 h2 ⊢
      linear_combination hr - h2 + h1

def bound : List (List Nat) → Nat
  | [] => 0
  | c :: cs => c.length + 2 * bound cs

theorem total_le (v : Nat → Bool) (cs : List (List Nat)) : total v cs ≤ bound cs := by
  have ht : ∀ ws, tally v ws ≤ ws.length := by
    intro ws
    induction ws with
    | nil => simp [tally]
    | cons w ws ih =>
      have := bit_lt v w
      simp only [tally, List.length_cons]
      omega
  induction cs with
  | nil => simp [total, bound]
  | cons c cs ih =>
    have := ht c
    simp only [total, bound]
    omega

/-- One conditional subtraction together with the bound of its result. -/
def lower (n c : Nat) (r : List Nat) (b : Nat) : Reader (List Nat × Nat) :=
  if c ≤ b then do
    let next ← subtractIf r c n
    pure (next, max (b - c) (c - 1))
  else pure (r, b)

theorem lower_spec {v : Nat → Bool} (h0 : v 0 = false) (h1 : v 1 = true) {n i b : Nat}
    {r : List Nat} (hr : word v r ≤ b) (hb : b < 2^n) :
    Spec v (lower n (prime * 2^i) r b) fun q =>
      word v q.1 ≤ q.2 ∧ q.2 < 2^n ∧ (word v q.1 : F) = word v r := by
  have hp : 0 < prime * 2^i := Nat.mul_pos (by decide) (Nat.two_pow_pos i)
  have hz : ((prime * 2^i : ℕ) : F) = 0 := by
    rw [Nat.cast_mul, show ((prime : ℕ) : F) = 0 from ZMod.natCast_self prime, zero_mul]
  generalize prime * 2^i = c at hp hz ⊢
  unfold lower
  split
  · refine spec_bind (subtract_if h0 h1 (lt_of_le_of_lt hr hb)) fun next hn => spec_pure ?_
    refine ⟨?_, by simp only [Nat.max_lt]; omega, ?_⟩
    · simp only [hn, le_max_iff]
      split <;> omega
    · simp only [hn]
      split
      · rename_i h
        rw [Nat.cast_sub h, hz, sub_zero]
      · rfl
  · exact spec_pure ⟨hr, hb, rfl⟩

/-- Conditional subtractions of `2^i * p` for decreasing `i`. -/
def descend (n : Nat) : Nat → List Nat → Nat → Reader (List Nat)
  | 0, r, b => do
    let (r, b) ← lower n (prime * 2^0) r b
    need (decide (b < prime))
    pure r
  | i+1, r, b =>
    if b < prime then pure r else do
      let (r, b) ← lower n (prime * 2^(i+1)) r b
      descend n i r b

theorem descend_spec {v : Nat → Bool} (h0 : v 0 = false) (h1 : v 1 = true) (n : Nat) (i : Nat)
    (r : List Nat) (b : Nat) (hr : word v r ≤ b) (hb : b < 2^n) :
    Spec v (descend n i r b) fun out => word v out < prime ∧ (word v out : F) = word v r := by
  induction i generalizing r b with
  | zero =>
    exact spec_bind (lower_spec h0 h1 hr hb) fun q ⟨h, _, he⟩ => spec_bind spec_need fun _ hq =>
      spec_pure ⟨lt_of_le_of_lt h (of_decide_eq_true hq), he⟩
  | succ i ih =>
    rw [descend]
    split
    · rename_i h
      exact spec_pure ⟨lt_of_le_of_lt hr h, rfl⟩
    · exact spec_bind (lower_spec h0 h1 hr hb) fun q ⟨h, hb', he⟩ =>
        spec_mono (ih _ _ h hb') fun out ⟨ho, hf⟩ => ⟨ho, hf.trans he⟩

/-- The multiple of the prime added to cover a negative part of at most `n`. -/
def cover (n : Nat) : Nat := (n + (prime - 1)) / prime * prime

theorem cover_spec (n : Nat) : n ≤ cover n ∧ ((cover n : ℕ) : F) = 0 := by
  constructor
  · have h := Nat.div_add_mod (n + (prime - 1)) prime
    have h' := Nat.mod_lt (n + (prime - 1)) (show 0 < prime by decide)
    rw [Nat.mul_comm] at h
    simp only [cover]
    omega
  · rw [cover, Nat.cast_mul, show ((prime : ℕ) : F) = 0 from ZMod.natCast_self prime, mul_zero]

/-- The difference of two words offset by `m`, reduced from the bound `b` on `n` bits. -/
def settle (sp sn : List Nat) (m b n : Nat) : Reader (List Nat) := do
  let shifted ← addConst sp m n none
  let r ← subWords shifted sn n
  let out ← descend n (b / prime).log2 r b
  pure (out.take 31)

theorem settle_spec {v : Nat → Bool} (h0 : v 0 = false) (h1 : v 1 = true) {sp sn : List Nat}
    {m b n : Nat} (hb : b < 2^n) (hp : word v sp + m ≤ b) (hn : word v sn ≤ m)
    (hm : (m : F) = 0) :
    Spec v (settle sp sn m b n) fun out =>
      word v out < prime ∧ (word v out : F) = (word v sp : F) - word v sn := by
  refine spec_bind (add_const h0 h1 _ _ _ _) fun sh ⟨_, hs⟩ => ?_
  rw [obit, Nat.add_zero, Nat.mod_eq_of_lt (by omega)] at hs
  refine spec_bind (sub_words h0 h1 (by omega) (by omega)) fun r ⟨_, hr⟩ => ?_
  refine spec_bind (descend_spec h0 h1 _ _ _ _ (by omega) hb) fun out ⟨ho, he⟩ => spec_pure ?_
  rw [word_take v (lt_trans ho (by decide))]
  refine ⟨ho, ?_⟩
  rw [he, hr, Nat.cast_sub (by omega), hs, Nat.cast_add, hm, add_zero]

/-- `reduce` in the Rust source. The fuel bounds its two loops. -/
def reduce (pos neg : List (List Nat)) : Reader (List Nat) := do
  let s ← foldAll 8 pos neg
  let sp ← compress 16 s.1
  let sn ← compress 16 s.2
  let b := bound s.1 + cover (bound s.2)
  settle sp sn (cover (bound s.2)) b (b.log2 + 1)

theorem reduce_spec {v : Nat → Bool} (h0 : v 0 = false) (h1 : v 1 = true)
    (pos neg : List (List Nat)) :
    Spec v (reduce pos neg) fun out =>
      word v out < prime ∧ (word v out : F) = residue v (pos, neg) := by
  refine spec_bind (fold_all _ _ _) fun s hf => spec_bind (compress_spec h0 _ _) fun sp hsp =>
    spec_bind (compress_spec h0 _ _) fun sn hsn => ?_
  have hp := total_le v s.1
  have hn := total_le v s.2
  obtain ⟨hk, hz⟩ := cover_spec (bound s.2)
  refine spec_mono (settle_spec h0 h1 Nat.lt_log2_self (by omega) (by omega) hz) ?_
  intro out ⟨ho, he⟩
  exact ⟨ho, by rw [he, hsp, hsn, ← hf, residue]⟩

/-! ### Field operations -/

def add (x y : List Nat) : Reader (List Nat) := do
  let s ← compress 1 (List.zipWith (fun a b => [a, b]) x y)
  let r ← subtractIf s prime 32
  pure (r.take 31)

def sub (x y : List Nat) : Reader (List Nat) := do
  let xp ← addConst x prime 32 none
  let d ← subWords xp y 32
  let r ← subtractIf d prime 32
  pure (r.take 31)

def mul (x y : List Nat) : Reader (List Nat) := do
  let cs ← products x y 0 []
  reduce cs []

theorem total_pair (v : Nat → Bool) {x y : List Nat} (h : x.length = y.length) :
    total v (List.zipWith (fun a b => [a, b]) x y) = word v x + word v y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [total, word]
  | cons a x ih =>
    cases y with
    | nil => cases h
    | cons b y =>
      simp only [List.zipWith_cons_cons, total, tally, word, ih (by simpa using h), bit]
      omega

private theorem finish {v : Nat → Bool} {r : List Nat} {s n : Nat}
    (hr : word v r = if prime ≤ s then s - prime else s) (hs : s < 2 * prime)
    (hn : s % prime = n) : word v (r.take 31) = n := by
  have hp : prime = 2130706433 := rfl
  have : word v r = n := by
    rw [hr, ← hn]
    split
    · rename_i h
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    · exact (Nat.mod_eq_of_lt (by omega)).symm
  have hlt : n < prime := hn ▸ Nat.mod_lt _ (by decide)
  rw [word_take v (by omega), this]

theorem add_spec {v : Nat → Bool} (h0 : v 0 = false) (h1 : v 1 = true) {x y : List Nat}
    (h : x.length = y.length) (hx : word v x < prime) (hy : word v y < prime) :
    Spec v (add x y) fun out => word v out = (word v x + word v y) % prime := by
  have hp : prime = 2130706433 := rfl
  refine spec_bind (compress_spec h0 _ _) fun s hs => ?_
  rw [total_pair v h] at hs
  refine spec_bind (subtract_if h0 h1 (by omega)) fun r hr => spec_pure ?_
  exact finish hr (by omega) (by rw [hs])

theorem sub_spec {v : Nat → Bool} (h0 : v 0 = false) (h1 : v 1 = true) {x y : List Nat}
    (hx : word v x < prime) (hy : word v y < prime) :
    Spec v (sub x y) fun out => word v out = (word v x + prime - word v y) % prime := by
  have hp : prime = 2130706433 := rfl
  refine spec_bind (add_const h0 h1 _ _ _ _) fun s ⟨_, hs⟩ => ?_
  rw [Nat.mod_eq_of_lt (by simp only [obit]; omega)] at hs
  simp only [obit, Nat.add_zero] at hs
  refine spec_bind (sub_words h0 h1 (by omega) (by omega)) fun d ⟨_, hd⟩ => ?_
  refine spec_bind (subtract_if h0 h1 (by omega)) fun r hr => spec_pure ?_
  exact finish hr (by omega) (by rw [hd, hs])

theorem mul_spec {v : Nat → Bool} (h0 : v 0 = false) (h1 : v 1 = true) (x y : List Nat) :
    Spec v (mul x y) fun out => word v out = word v x * word v y % prime := by
  refine spec_bind (products_spec _ _ _ _) fun cs hc => spec_mono (reduce_spec h0 h1 _ _) ?_
  intro out ⟨ho, he⟩
  have : (word v out : F) = ((word v x * word v y : ℕ) : F) := by
    rw [he, residue, hc]
    simp [total]
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp this
  rwa [Nat.mod_eq_of_lt ho] at this

theorem canonical_spec {v : Nat → Bool} (h0 : v 0 = false) (h1 : v 1 = true) {x : List Nat}
    (hx : word v x < 2^31) :
    Spec v (canonical x) fun out => word v out = 1 ↔ word v x < prime := by
  refine spec_bind (sub_const h0 h1 hx) fun r ⟨_, hs, _⟩ => spec_bind spec_emit fun w hw =>
    spec_pure ?_
  simp only [word, hw, hs, Op.eval, h1]
  by_cases h : prime ≤ word v x
  · simp [h]
  · simp [h, Nat.lt_of_not_le h]

theorem zero_spec {v : Nat → Bool} (h0 : v 0 = false) (h1 : v 1 = true) (xs : List Nat) :
    Spec v (zero xs) fun out => word v out = 1 ↔ word v xs = 0 := by
  refine spec_bind (or_all h0 _ _) fun o ho => spec_bind spec_emit fun w hw => spec_pure ?_
  rw [word_zero, ← ho]
  simp only [word, hw, Op.eval, h1]
  cases v o <;> simp

/-! ### The recorded lists -/

theorem zero_match : Matches (zero high) zeroTest = true := by decide +kernel
theorem canonical_match : Matches (canonical lhs) canonicalTest = true := by decide +kernel
theorem add_match : Matches (add lhs rhs) adder = true := by decide +kernel
theorem sub_match : Matches (sub lhs rhs) subtractor = true := by decide +kernel
theorem mul_match : Matches (mul lhs rhs) multiplier = true := by decide +kernel

end Proofs.BitcoinStarkVerifier.WhirGc.Gates
