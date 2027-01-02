module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Shard
public import Projects.Ziren.ZkmRecursionCircuit.Spec.Reduction
public import Projects.Ziren.ZkmRecursionCore.Model.Fraction

@[expose] public section

/-!
The equations of the shard verifier as a computation on numbered values.

`zerocheck` and `logup` follow the arithmetic of the pinned recursive
[zerocheck](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/circuit/src/zerocheck.rs#L296-L632)
and
[LogUp](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/circuit/src/logup_gkr.rs#L515-L693)
verifiers on entries of a table in place of registers. An instance of `Arith` says what an
operation and an assertion on entries are. The [checker](Checker.lean) looks each of them up in
an extracted program, and the [generator](../../extractor/Equations.lean) finds the places to
look at. The order of the steps is that of the reader and not of the program. Nothing is trusted
about these functions: [`Proofs.Equations`](../../Proofs/Equations/Zerocheck.lean) relates
what they compute to the equations of the verifier.
-/
namespace zkm_recursion_core.equations
open Spec.Ziren fraction

/-- Operations and assertions on entries. The codes are those of `Lib.StraightLine`: 2 to 5 for
the sum, difference, product and negation. `limb` is the first coordinate of an element. -/
class Arith (m : Type → Type) extends Monad m where
  op (o x y : Nat) : m Nat
  con (k : Nat) : m Nat
  eq (x y : Nat) : m Unit
  ne (x y : Nat) : m Unit
  quot (x y : Nat) : m Nat
  limb (x : Nat) : m Nat
  guard (b : Bool) : m Unit

variable {m : Type → Type} [Arith m]
open Arith

/-- The openings of a chip: the bits of its height, its columns at the zerocheck point and its
columns at the last LogUp point. -/
structure Openings (A : Type) where
  degree : List A
  prep : List A
  main : List A
  fullPrep : List A
  fullMain : List A

/-! Polynomials and points -/

def total : Nat → List Nat → m Nat
  | acc, [] => pure acc
  | acc, x :: xs => do
    let a ← op 2 acc x
    total a xs

def hornerFrom (x : Nat) : Nat → List Nat → m Nat
  | acc, [] => pure acc
  | acc, c :: cs => do
    let t ← op 4 acc x
    let a ← op 2 t c
    hornerFrom x a cs

def evalAt (x : Nat) (cs : List Nat) : m Nat := do
  let z ← con 0
  hornerFrom x z cs.reverse

/-- The value at zero plus the value at one. -/
def ends (cs : List Nat) : m Nat := do
  let z ← con 0
  let s ← total z cs
  op 2 (cs.headD z) s

/-- The round equations of a sumcheck. -/
def rounds (y : Nat) : Nat → List (Round Nat) → m Unit
  | claim, [] => eq claim y
  | claim, r :: rs => do
    let e ← ends r.coeffs
    eq e claim
    let c ← evalAt r.alpha r.coeffs
    rounds y c rs

def equal : List Nat → List Nat → m Unit
  | x :: xs, y :: ys => do
    eq x y
    equal xs ys
  | [], [] => pure ()
  | _, _ => guard false

/-- The equality polynomial on two points. -/
def eqFrom (one : Nat) : Nat → List Nat → List Nat → m Nat
  | acc, x :: xs, y :: ys => do
    let a ← op 3 one x
    let b ← op 3 one y
    let ab ← op 4 a b
    let xy ← op 4 x y
    let f ← op 2 ab xy
    let acc ← op 4 acc f
    eqFrom one acc xs ys
  | acc, _, _ => pure acc

/-- The indicator that the second point is at least the first. Both are given from the last coordinate. -/
def geqFrom (one : Nat) : Nat → List Nat → List Nat → m Nat
  | acc, h :: hs, x :: xs => do
    let a ← op 3 one x
    let b ← op 3 one h
    let ab ← op 4 a b
    let xh ← op 4 x h
    let f ← op 2 ab xh
    let fa ← op 4 f acc
    let xb ← op 4 x b
    let acc ← op 2 fa xb
    geqFrom one acc hs xs
  | acc, _, _ => pure acc

/-! The univariate skip -/

def squares : Nat → Nat → m Nat
  | z, 0 => pure z
  | z, n + 1 => do
    let y ← op 4 z z
    squares y n

/-- The Lagrange weights, for the pairs of a point of the subgroup and its sixteenth. -/
def weights (z vanish : Nat) : List (Nat × Nat) → m (List Nat)
  | [] => pure []
  | (w, c) :: ws => do
    let k ← con c
    let n ← op 4 vanish k
    let p ← con w
    let d ← op 3 z p
    let q ← quot n d
    let qs ← weights z vanish ws
    pure (q :: qs)

def suffixes : List Nat → m (List Nat)
  | [] => pure []
  | w :: ws => do
    let s ← suffixes ws
    match s with
    | [] => pure [w]
    | h :: t => do
      let a ← op 2 w h
      pure (a :: h :: t)

def halve (b : Nat) : List Nat → m (List Nat)
  | x :: y :: t => do
    let d ← op 3 y x
    let p ← op 4 b d
    let a ← op 2 x p
    let s ← halve b t
    pure (a :: s)
  | _ => pure []

def select : List Nat → List Nat → m Nat
  | [], t => do
    let z ← con 0
    pure (t.headD z)
  | b :: bs, t => do
    let t ← halve b t
    select bs t

/-- A coordinate or its complement. -/
def factor (one : Nat) (b : Bool) (x : Nat) : m Nat := if b then pure x else op 3 one x

/-- The product of the coordinates or their complements that the bits of `j` from bit `i` select. -/
def vertex (one j : Nat) : Nat → Nat → List Nat → m Nat
  | _, acc, [] => pure acc
  | i, acc, x :: xs => do
    let f ← factor one (j.testBit i) x
    let a ← op 4 acc f
    vertex one j (i + 1) a xs

def sharp (one : Nat) (xs : List Nat) : Nat → Nat → List Nat → m Nat
  | _, acc, [] => pure acc
  | j, acc, w :: ws => do
    let e ← vertex one j 0 one xs
    let t ← op 4 e w
    let a ← op 2 acc t
    sharp one xs (j + 1) a ws

/-! The zerocheck -/

/-- The sum of the values with the powers of `b` from `pow`. -/
def batch (b : Nat) : Nat → Nat → List Nat → m Nat
  | _, acc, [] => pure acc
  | pow, acc, x :: xs => do
    let t ← op 4 x pow
    let acc ← op 2 acc t
    let pow ← op 4 pow b
    batch b pow acc xs

def bits (nul one : Nat) : List Nat → m Unit
  | [] => pure ()
  | x :: xs => do
    let t ← op 3 x one
    let u ← op 4 x t
    eq u nul
    bits nul one xs

def top (nul head : Nat) : List Nat → m Unit
  | [] => pure ()
  | x :: xs => do
    let u ← op 4 x head
    eq u nul
    top nul head xs

/-- The shape check of a chip and the constraints on the bits of its height. -/
def chip (height : Nat) (c : Zero.Chip Nat) : m Unit := do
  guard (c.prep.length == c.prepWidth && c.main.length == c.mainWidth && c.degree.length == height + 1)
  let nul ← con 0
  let one ← con 1
  bits nul one c.degree
  top nul (c.degree.headD nul) c.degree.tail

/-- The contribution of a chip to the final value. -/
def contribution (cap weight : Nat) (suffix hi : List Nat) (b : Nat) (c : Zero.Chip Nat) : m Nat := do
  let nul ← con 0
  let one ← con 1
  let hs := c.degree.take (c.degree.length - 4)
  let ls := c.degree.drop (c.degree.length - 4)
  let ρ ← select ls.reverse suffix
  let g ← geqFrom one one hs.reverse (nul :: hi).reverse
  let e ← eqFrom one one hs (nul :: hi)
  let r ← op 3 one ρ
  let re ← op 4 r e
  let mask ← op 3 g re
  let pad ← op 4 c.padding mask
  let air ← op 3 c.air pad
  let open' ← batch b b nul ((c.main ++ c.prep).take cap)
  let s ← op 2 air open'
  op 4 weight s

def contributions (cap weight : Nat) (suffix hi : List Nat) (b mix : Nat) :
    Nat → List (Zero.Chip Nat) → m Nat
  | acc, [] => pure acc
  | acc, c :: cs => do
    let t ← contribution cap weight suffix hi b c
    let a ← op 4 acc mix
    let a ← op 2 a t
    contributions cap weight suffix hi b mix a cs

def claims (cap b mix nul : Nat) : Nat → List (Zero.Chip Nat) → m Nat
  | acc, [] => pure acc
  | acc, c :: cs => do
    let t ← batch b b nul ((c.fullMain ++ c.fullPrep).take cap)
    let a ← op 4 acc mix
    let a ← op 2 a t
    claims cap b mix nul a cs

def chips (height : Nat) : List (Zero.Chip Nat) → m Unit
  | [] => pure ()
  | c :: cs => do
    chip height c
    chips height cs

/-- Every sixteenth coefficient of the first message. -/
def every (i : Nat) : List Nat → List Nat
  | [] => []
  | c :: cs => if 16 ∣ i then c :: every (i + 1) cs else every (i + 1) cs

/-- The sumcheck of the zerocheck with its first message of sixty-one coefficients. -/
def skip (claim y : Nat) (point : List Nat) (s : Round Nat) (rs : List (Round Nat)) : m Unit := do
  guard (decide (point.length > 4) && rs.length == point.length - 4 && s.coeffs.length == 61 &&
    rs.all fun r => r.coeffs.length == 5)
  let nul ← con 0
  let t ← total nul (every 0 s.coeffs)
  let k ← con 16
  let d ← op 4 t k
  eq d claim
  let c ← evalAt s.alpha s.coeffs
  rounds y c rs
  equal ((rs.map Round.alpha).reverse ++ List.replicate 4 s.alpha) point

/-- The zerocheck for chips whose constraint evaluations are the entries `air` and `padding`.
`domain` lists the subgroup of sixteen elements and their sixteenths. -/
def zerocheck (domain : List (Nat × Nat)) (height : Nat) (row : List Nat) (cs : List (Zero.Chip Nat))
    (p : Zero.Proof Nat) : m Unit := do
  guard (row.length == height && p.point.length == height && p.extra.isNone &&
    decide (4 < height))
  let nul ← con 0
  let one ← con 1
  let cap := Zero.capacity cs
  let z := p.point.getLastD nul
  let hi := p.point.take (p.point.length - 4)
  let s ← squares z 4
  ne s one
  let vanish ← op 3 s one
  let ws ← weights z vanish domain
  let ss ← suffixes ws
  let sh ← sharp one (row.take 4) 0 nul ws
  let e ← eqFrom one one (row.drop 4).reverse hi
  let weight ← op 4 sh e
  chips height cs
  let value ← contributions cap weight ss hi p.batch p.mix nul cs
  eq value p.value
  let claim ← claims cap p.batch p.mix nul nul cs
  eq p.claim claim
  skip p.claim p.value p.point p.first p.rounds

/-! LogUp -/

/-- Split each weight by the next coordinate. The two halves are collected in reverse. -/
def expand (x : Nat) : List Nat → List Nat → List Nat → m (List Nat)
  | lo, hi, [] => pure (lo.reverse ++ hi.reverse)
  | lo, hi, w :: ws => do
    let p ← op 4 w x
    let l ← op 3 w p
    expand x (l :: lo) (p :: hi) ws

def table : List Nat → List Nat → m (List Nat)
  | ws, [] => pure ws
  | ws, x :: xs => do
    let ws ← expand x [] [] ws
    table ws xs

def dot : Nat → List Nat → List Nat → m Nat
  | acc, v :: vs, w :: ws => do
    let t ← op 4 v w
    let a ← op 2 acc t
    dot a vs ws
  | acc, _, _ => pure acc

/-- The sum of the fractions of the output. Every denominator is asserted nonzero. -/
def fractions (nul : Nat) : Nat → List Nat → List Nat → m Nat
  | acc, n :: ns, d :: ds => do
    ne d nul
    let q ← quot n d
    let a ← op 2 acc q
    fractions nul a ns ds
  | acc, _, _ => pure acc

/-- The layers of the reduction, to the last claims and the last point. -/
def layers (k one : Nat) : Logup.State Nat → List (Logup.Layer Nat) → m (Logup.State Nat)
  | s, [] => pure s
  | s, r :: rs => do
    guard (!r.rounds.isEmpty && r.rounds.length == r.point.length &&
      r.point.length == s.point.length && decide (k ≤ r.point.length))
    let t ← op 4 s.num r.mix
    let c ← op 2 t s.den
    eq r.claim c
    rounds r.value r.claim r.rounds
    equal (r.rounds.map Round.alpha).reverse r.point
    let e ← eqFrom one one r.point s.point
    let a ← op 4 r.n₀ r.d₁
    let b ← op 4 r.n₁ r.d₀
    let n ← op 2 a b
    let n ← op 4 n r.mix
    let d ← op 4 r.d₀ r.d₁
    let s ← op 2 n d
    let v ← op 4 e s
    eq r.value v
    let n ← op 3 r.n₁ r.n₀
    let n ← op 4 n r.t
    let n ← op 2 r.n₀ n
    let d ← op 3 r.d₁ r.d₀
    let d ← op 4 d r.t
    let d ← op 2 r.d₀ d
    layers k one ⟨n, d, r.point.take k ++ (r.t :: r.point.drop k)⟩ rs

/-- A constant and weighted columns, added in order. -/
def formFrom (read : Col → Nat) : Nat → List (Col × Nat) → m Nat
  | acc, [] => pure acc
  | acc, (c, w) :: ts => do
    let k ← con w
    let t ← op 4 (read c) k
    let a ← op 2 acc t
    formFrom read a ts

def form (read : Col → Nat) (x : Form Col) : m Nat := do
  let k ← con x.const
  formFrom read k x.terms

/-- The values of a message with their weights. -/
def message (read : Col → Nat) : Nat → List (Form Col) → List Nat → m Nat
  | acc, x :: xs, b :: bs => do
    let v ← form read x
    let t ← op 4 v b
    let a ← op 2 acc t
    message read a xs bs
  | acc, [], _ => pure acc
  | _, _, [] => do
    guard false
    pure 0

/-- The multiplicity and the denominator of a lookup. -/
def fraction (α : Nat) (βs : List Nat) (read : Col → Nat) (x : fraction.Lookup Col) :
    m (Nat × Nat) := do
  let n ← form read x.mult
  match βs with
  | [] => do
    guard false
    pure (0, 0)
  | b :: bs => do
    let k ← con x.kind
    let t ← op 4 b k
    let a ← op 2 α t
    let d ← message read a x.values bs
    pure (n, d)

/-- The sign of a sent or a received lookup. -/
def signed (send : Bool) (n : Nat) : m Nat := if send then pure n else op 5 n n

/-- The leaves of the lookups of one chip, added to those found so far in reverse. -/
def chipLeaves (α : Nat) (βs : List Nat) (one geq : Nat) (read padded : Col → Nat) :
    List Nat → List Nat → List (fraction.Lookup Col) → m (List Nat × List Nat)
  | ns, ds, [] => pure (ns, ds)
  | ns, ds, x :: xs => do
    let (n, d) ← fraction α βs read x
    let (pn, pd) ← fraction α βs padded x
    let t ← op 4 pn geq
    let n ← op 3 n t
    let n ← signed x.send n
    let r ← op 3 one pd
    let r ← op 4 r geq
    let d ← op 2 d r
    chipLeaves α βs one geq read padded (n :: ns) (d :: ds) xs

/-- A chip at the leaves: the bits of its height, its openings and its lookups. -/
structure Source where
  degree : List Nat
  prep : List Nat
  main : List Nat
  lookups : List (fraction.Lookup Col)

/-- The entry of a column. A column outside the row has the entry `none`. -/
def Source.read (none : Nat) (s : Source) : Col → Nat
  | .prep i => s.prep.getD i none
  | .main i => s.main.getD i none

def leaves (α : Nat) (βs : List Nat) (nul one : Nat) (point : List Nat) :
    List Nat → List Nat → List Source → m (List Nat × List Nat)
  | ns, ds, [] => pure (ns, ds)
  | ns, ds, s :: ss => do
    guard (s.degree.length == point.length)
    let g ← geqFrom one one s.degree.reverse point
    let (ns, ds) ← chipLeaves α βs one g (s.read nul) (fun _ => nul) ns ds s.lookups
    leaves α βs nul one point ns ds ss

/-- The signed fractions of the lookups of the public values. Each denominator is asserted nonzero. -/
def publics (α : Nat) (βs : List Nat) (nul : Nat) (read : Col → Nat) :
    Nat → List (fraction.Lookup Col) → m Nat
  | acc, [] => pure acc
  | acc, x :: xs => do
    let (n, d) ← fraction α βs read x
    ne d nul
    let q ← quot n d
    let a ← op (if x.send then 2 else 3) acc q
    publics α βs nul read a xs

/-- The digest of the public values `values` is the entry `digest`. -/
def digest (α : Nat) (seeds values : List Nat) (xs : List (fraction.Lookup Col)) (digest : Nat) :
    m Unit := do
  let nul ← con 0
  let one ← con 1
  let βs ← table [one] seeds
  let d ← publics α βs nul (Source.read nul ⟨[], [], values, []⟩) nul xs
  guard (d == digest)

/-- LogUp for a shard without global lookups. -/
def logup (k height : Nat) (α : Nat) (seeds : List Nat) (t : Logup.Table Nat)
    (rs : List (Logup.Layer Nat)) (row : List Nat) (ss : List Source) : m Unit := do
  let count := (ss.map fun s => s.lookups.length).sum
  guard (rs.length + 1 == height && !t.globalChallenge && t.flags == List.replicate count false &&
    t.point.length == k + 1 && t.nums.length == 2 ^ (k + 1) && t.dens.length == 2 ^ (k + 1) &&
    decide (count ≤ 2 ^ k))
  let nul ← con 0
  let one ← con 1
  let f ← fractions nul nul t.nums t.dens
  let d ← op 5 t.digest t.digest
  eq f d
  let ws ← table [one] t.point
  let n ← dot nul t.nums ws
  let d ← dot nul t.dens ws
  let s ← layers k one ⟨n, d, t.point⟩ rs
  let p := s.point.take k
  let trace := s.point.drop k
  guard (trace.length == height && row.length == height && p.length == k)
  equal row trace
  let βs ← table [one] seeds
  let (ns, ds) ← leaves α βs nul one (trace ++ [nul]) [] [] ss
  let ws ← table [one] p
  let n ← dot nul (ns.reverse ++ List.replicate (2 ^ k - count) nul) ws
  let d ← dot nul (ds.reverse ++ List.replicate (2 ^ k - count) one) ws
  eq s.num n
  eq s.den d

/-! The heights -/

/-- The value of digits in base two, most significant first. -/
def base2 (two : Nat) : Nat → List Nat → m Nat
  | acc, [] => pure acc
  | acc, d :: ds => do
    let t ← op 4 acc two
    let a ← op 2 t d
    base2 two a ds

/-- The sum of the bits with their powers of two, least significant first. -/
def powers2 : Nat → Nat → List Nat → m Nat
  | _, acc, [] => pure acc
  | i, acc, b :: bs => do
    let k ← con (2 ^ i)
    let t ← op 4 b k
    let a ← op 2 acc t
    powers2 (i + 1) a bs

/-- The height that the verifier observes for a chip: the degree bits are recomposed in the
extension, the first coordinate is split into the bits `bs`, most significant first, and their
value is the entry `h`. -/
def height (degree bs : List Nat) (h : Nat) : m Unit := do
  let nul ← con 0
  let two ← con 2
  let x ← base2 two nul degree
  let f ← limb x
  let s ← powers2 0 nul bs.reverse
  eq s f
  let o ← base2 two nul bs
  guard (o == h)

def heights : List (Openings Nat) → List (List Nat) → List Nat → m Unit
  | o :: os, b :: bs, h :: hs => do
    height o.degree b h
    heights os bs hs
  | [], [], [] => pure ()
  | _, _, _ => guard false

/-! The jagged reduction -/

/-- A sumcheck whose point is in the order of the samples, or in the opposite one. -/
def sumcheck (reversed : Bool) (s : Jagged.Sum Nat) : m Unit := do
  guard (!s.rounds.isEmpty && s.rounds.length == s.point.length)
  rounds s.value s.claim s.rounds
  let αs := s.rounds.map Round.alpha
  equal (if reversed then αs.reverse else αs) s.point

/-- The reduction of the column claims, up to the final evaluation of its inner sumcheck. -/
def reduction (rs : List (Jagged.Columns Nat)) (p : Jagged.Reduction Nat) : m Unit := do
  let nul ← con 0
  let one ← con 1
  let vs := rs.flatMap fun r => r.cells ++ List.replicate r.pad nul
  guard (decide (vs.length ≤ 2 ^ p.cols.length) &&
    (p.cols.length == 0 || decide (2 ^ (p.cols.length - 1) < vs.length)))
  let ws ← table [one] p.cols
  let c ← dot nul (vs ++ List.replicate (2 ^ p.cols.length - vs.length) nul) ws
  eq c p.outer.claim
  sumcheck false p.outer
  sumcheck true p.inner
  let v ← op 4 p.inner.claim p.expected
  eq v p.outer.value

end zkm_recursion_core.equations
