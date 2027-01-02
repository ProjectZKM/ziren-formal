import Projects.Ziren.ZkmCoreMachine.Syscall.Model

/-! A reviewed model of the Linux calls of the pinned executor: the value that a call returns in
`$v0`, the value that it leaves in `$a3`, and its accesses to `$a2` and to the executor registers
BRK and HEAP. Sources at the pinned revision, all under `crates/core/executor/src`:

* `syscalls/mod.rs`, lines 247 to 271: the handler of each call.
* `syscalls/precompiles/sys_linux`: the handlers.
* `program.rs`, lines 16 to 32: the ceiling of the heap.
* `register.rs`: the numbers of the registers, `$a2` is 6, `$a3` is 7, BRK is 34 and HEAP is 35. -/

namespace ZirenDet.Receivers
open ZirenDet

/-- What a Linux call leaves behind. `others` lists its register accesses besides `$a3`, each with
the number of the register and the value that the register has after the call. -/
structure Outcome where
  v0 : Isa.W
  a3 : Isa.W
  others : List (ℕ × Isa.W)
  deriving DecidableEq

/-- Every register access of a call. -/
def Outcome.accesses (e : Outcome) : List (ℕ × Isa.W) := e.others ++ [(7, e.a3)]

/-- The ceiling of the heap, `INPUT_FLOOR`. -/
def inputFloor : ℕ := 0x6B000000

/-- A size rounded up to a page of 4096 bytes. -/
def pages (n : ℕ) : ℕ := (n + 4095) / 4096 * 4096

/-- A failed call returns `0xFFFFFFFF` and leaves the error number EBADF in `$a3`. -/
def badDescriptor : Outcome := ⟨0xFFFFFFFF, 9, []⟩

/-- `mmap` and `mmap2`. The mapping starts at the heap register when `a0` is zero, which then
moves past it, and at `a0` otherwise. The executor refuses a mapping whose start, size or end is
not below the ceiling. -/
def mmap (a0 a1 : Isa.W) (r : ℕ → Isa.W) : Option Outcome :=
  let start := if a0 = 0 then r 35 else a0
  let size := pages a1.toNat
  if start.toNat < inputFloor ∧ size < inputFloor ∧ start.toNat + size < inputFloor then
    some ⟨start, 0, if a0 = 0 then [(35, BitVec.ofNat 32 (start.toNat + size))] else []⟩
  else none

/-- `brk` returns the larger of the request and the break register, which it only reads. A break
that is not below the ceiling is refused. The executor also refuses a break more than
`MAX_HEAP_SIZE` above the initial one. That limit is not part of this model. -/
def brk (a0 : Isa.W) (r : ℕ → Isa.W) : Option Outcome :=
  let v := if (r 34).toNat < a0.toNat then a0 else r 34
  if v.toNat < inputFloor then some ⟨v, 0, [(34, r 34)]⟩ else none

/-- `fcntl` answers the commands 1 and 3 for the three standard descriptors. -/
def fcntl (a0 a1 : Isa.W) : Outcome :=
  if a1 = 3 then
    if a0 = 0 then ⟨0, 0, []⟩ else if a0 = 1 ∨ a0 = 2 then ⟨1, 0, []⟩ else badDescriptor
  else if a1 = 1 then
    if a0 = 0 ∨ a0 = 1 ∨ a0 = 2 then ⟨a0, 0, []⟩ else badDescriptor
  else badDescriptor

/-- `read` returns zero for the standard input and fails for every other descriptor. -/
def read (a0 : Isa.W) : Outcome := if a0 = 0 then ⟨0, 0, []⟩ else badDescriptor

/-- `write` returns the length in `$a2`. The bytes go to the host and leave no trace in the
registers or the memory. -/
def write (r : ℕ → Isa.W) : Outcome := ⟨r 6, 0, [(6, r 6)]⟩

/-- The calls that do nothing: open, close, nanosleep, munmap, uname, prctl, rt_sigaction,
rt_sigprocmask, sigaltstack, fstat64, madvise, gettid, sched_getaffinity, clock_gettime, openat,
prlimit64 and futex_time64. -/
def nops : List ℕ :=
  [4005, 4006, 4091, 4122, 4166, 4192, 4194, 4195, 4206, 4215, 4218, 4222, 4240, 4263, 4288, 4338,
    4422]

/-- The Linux call with the identifier `id` and the arguments `a0` and `a1` when the register
with the number `n` holds `r n`. `none` stands for a call that the executor refuses. -/
def call (id : ℕ) (a0 a1 : Isa.W) (r : ℕ → Isa.W) : Option Outcome :=
  if id = 4210 ∨ id = 4090 then mmap a0 a1 r
  else if id = 4045 then brk a0 r
  else if id = 4120 then some ⟨1, 0, []⟩
  else if id = 4246 then some ⟨0, 0, []⟩
  else if id = 4055 then some (fcntl a0 a1)
  else if id = 4003 then some (read a0)
  else if id = 4004 then some (write r)
  else if id ∈ nops then some ⟨0, 0, []⟩
  else none

/-- The identifier of an accepted Linux call has a nonzero second byte. -/
theorem call_linux {id : ℕ} {a0 a1 : Isa.W} {r : ℕ → Isa.W} {e : Outcome}
    (h : call id a0 a1 r = some e) : 256 ≤ id := by
  by_contra small
  have out : id ∉ nops := by
    unfold nops
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  rw [call, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right out] at h
  exact absurd h (by simp)

/-- The tuples that rows put on a bus: every tuple as often as its multiplicity says. -/
def bus (xs : List (F × List F)) : List (List F) := xs.flatMap fun m => List.replicate m.1.val m.2

/-- The tuples with a nonzero multiplicity. -/
def active (xs : List (F × List F)) : List (F × List F) := xs.filter fun m => m.1 ≠ 0

/-- The active Memory tuples are the register accesses `acc`, in order. Each access takes the
value that the register has in `r` and returns the value listed in `acc` with the shard and the
clock `at_` of the call. -/
def Accesses (at_ : List F) (r : ℕ → Isa.W) (acc : List (ℕ × Isa.W))
    (sends receives : List (F × List F)) : Prop :=
  List.Forall₂ (fun a m => ∃ sh t : F, ∃ old, m = (1, sh :: t :: ((a.1 : ℕ) : F) :: old) ∧
    Bridge.Alu.Encodes old (r a.1)) acc (active sends) ∧
  List.Forall₂ (fun a m => ∃ new, m = (1, at_ ++ ((a.1 : ℕ) : F) :: new) ∧
    Bridge.Alu.Encodes new a.2) acc (active receives)

/-- The tuple of a call with both arguments as field elements. -/
def message (at_ : List F) (id : ℕ) (a0 a1 : Isa.W) : List F :=
  at_ ++ [((id : ℕ) : F), ((a0.toNat : ℕ) : F), ((a1.toNat : ℕ) : F)]

end ZirenDet.Receivers
