import Projects.Ziren.ZkmCoreMachine.Receivers.Bus
import Projects.Ziren.ZkmCoreMachine.Receivers.Linux
import Projects.Ziren.ZkmCoreMachine.Syscall.Shard

/-! The path of a call from its SYSCALL row to the row that receives it. -/

namespace ZirenDet.Receivers
open ZirenDet ZirenDet.Syscall
open ZirenDet.Step (natCast_inj)
open Ziren.Lookup (Balanced exact_budget)

/-- A SYSCALL row with the state in which it executes. -/
abbrev Call := Row × Isa.State

/-- The shard and the clock of a SYSCALL row, the first two values of every tuple of its call. -/
def moment (c : Call) : List F := (stateReceive c.1).take 2

/-- The call is sent on the Syscall bus. -/
def sent (c : Call) : Bool := decide (Linux (c.2.reg 2) ∨ tableByte (c.2.reg 2) = 1)

/-- The call as it reaches the row that performs it. -/
def asked (c : Call) : List F :=
  message (moment c) (lookupId (c.2.reg 2)) (c.2.reg 4) (c.2.reg 5)

/-- The real rows of one shard that use the Syscall and SyscallResult buses. `words` are the tuples
that the 256-bit word chips receive, and `chips` those that the chips of the other calls
receive. -/
structure Shard where
  calls : List Call
  core : List CoreRow
  words : List (List F)
  tables : List TableRow
  linux : List LinuxRow
  chips : List (List F)

namespace Shard

def sent8 (s : Shard) : List (List F) := bus (s.calls.map fun c => syscallSend c.1)
def received8 (s : Shard) : List (List F) := bus (s.core.map coreCall) ++ s.words
def sent5 (s : Shard) : List (List F) := bus (s.tables.map tableCall)
def received5 (s : Shard) : List (List F) := bus (s.linux.map linuxCall) ++ s.chips
def resultsSent (s : Shard) : List (List F) :=
  bus (s.calls.map fun c => resultSend c.1) ++ bus (s.tables.map tableResult)
def resultsReceived (s : Shard) : List (List F) :=
  bus (s.core.map coreResult) ++ bus (s.linux.map linuxResult)

/-- The premises on the rows of a shard. Every row satisfies the constraints of its chip, every
SYSCALL row has the premises of its row theorem, and the Memory tuples that a SysLinux row
consumes carry the values `regs`. The word chips receive a zero Linux flag and the other chips
receive an identifier whose second byte is zero. -/
structure Sound (T : List (List F)) (regs : LinuxRow → ℕ → Isa.W) (s : Shard) : Prop where
  calls : ∀ c ∈ s.calls, Premises T c.2 c.1
  core : ∀ q ∈ s.core, Chips.SyscallCore.SyscallCore.constraints q
  tables : ∀ p ∈ s.tables, Chips.SyscallPrecompile.SyscallPrecompile.constraints p
  linux : ∀ l ∈ s.linux, Chips.SysLinux.SysLinux.constraints l ∧ Registers (regs l) l
  words : ∀ m ∈ s.words, m.length = 8 ∧ m.getD 7 0 = 0
  chips : ∀ m ∈ s.chips, m.length = 5 ∧ (m.getD 2 0).val % 65536 < 256

/-- The local buses of a shard balance, each format of the Syscall bus for itself. -/
structure Local (s : Shard) : Prop where
  calls : Balanced s.sent8 s.received8
  tables : Balanced s.sent5 s.received5
  results : Balanced s.resultsSent s.resultsReceived

end Shard

/-- The rows of all shards together. -/
def gather (shards : List Shard) : Shard :=
  ⟨shards.flatMap (·.calls), shards.flatMap (·.core), shards.flatMap (·.words),
    shards.flatMap (·.tables), shards.flatMap (·.linux), shards.flatMap (·.chips)⟩

/-- The buses between the shards balance over the rows of all shards. -/
structure Global (shards : List Shard) : Prop where
  forward : Balanced (bus ((gather shards).core.map coreForward))
    (bus ((gather shards).tables.map tableForward))
  returns : Balanced (bus ((gather shards).core.map coreReturn))
    (bus ((gather shards).tables.map tableReturn))

theorem gather_sound {T : List (List F)} {regs : LinuxRow → ℕ → Isa.W} {shards : List Shard}
    (h : ∀ s ∈ shards, s.Sound T regs) : (gather shards).Sound T regs := by
  constructor <;> intro x hx <;> obtain ⟨s, hs, member⟩ := List.mem_flatMap.mp hx
  · exact (h s hs).calls x member
  · exact (h s hs).core x member
  · exact (h s hs).tables x member
  · exact (h s hs).linux x member
  · exact (h s hs).words x member
  · exact (h s hs).chips x member

/-- The tuples of all shards on the local buses, format by format. -/
theorem gather_local {shards : List Shard} (h : ∀ s ∈ shards, s.Local) :
    (gather shards).sent8.Perm (gather shards).received8 ∧
      (gather shards).sent5.Perm (gather shards).received5 ∧
      (gather shards).resultsSent.Perm (gather shards).resultsReceived := by
  refine ⟨?_, ?_, ?_⟩
  · have e : (gather shards).sent8 = shards.flatMap Shard.sent8 := bus_shards shards _ _
    have r : (gather shards).received8.Perm (shards.flatMap Shard.received8) := by
      have b : bus ((gather shards).core.map coreCall) =
        shards.flatMap fun s => bus (s.core.map coreCall) := bus_shards shards _ _
      rw [Shard.received8, b]
      exact List.flatMap_append_perm shards _ _
    rw [e]
    exact (List.Perm.flatMap_left shards fun s hs => exact_budget (h s hs).calls).trans r.symm
  · have e : (gather shards).sent5 = shards.flatMap Shard.sent5 := bus_shards shards _ _
    have r : (gather shards).received5.Perm (shards.flatMap Shard.received5) := by
      have b : bus ((gather shards).linux.map linuxCall) =
        shards.flatMap fun s => bus (s.linux.map linuxCall) := bus_shards shards _ _
      rw [Shard.received5, b]
      exact List.flatMap_append_perm shards _ _
    rw [e]
    exact (List.Perm.flatMap_left shards fun s hs => exact_budget (h s hs).tables).trans r.symm
  · have l : (gather shards).resultsSent.Perm (shards.flatMap Shard.resultsSent) := by
      have b : bus ((gather shards).calls.map fun c => resultSend c.1) =
        shards.flatMap fun s => bus (s.calls.map fun c => resultSend c.1) := bus_shards shards _ _
      have b' : bus ((gather shards).tables.map tableResult) =
        shards.flatMap fun s => bus (s.tables.map tableResult) := bus_shards shards _ _
      rw [Shard.resultsSent, b, b']
      exact List.flatMap_append_perm shards _ _
    have r : (gather shards).resultsReceived.Perm (shards.flatMap Shard.resultsReceived) := by
      have b : bus ((gather shards).core.map coreResult) =
        shards.flatMap fun s => bus (s.core.map coreResult) := bus_shards shards _ _
      have b' : bus ((gather shards).linux.map linuxResult) =
        shards.flatMap fun s => bus (s.linux.map linuxResult) := bus_shards shards _ _
      rw [Shard.resultsReceived, b, b']
      exact List.flatMap_append_perm shards _ _
    exact l.trans ((List.Perm.flatMap_left shards fun s hs =>
      exact_budget (h s hs).results).trans r.symm)

/-- Joins the halves of both arguments of a tuple with seven or eight values. -/
def join : List F → List F
  | sh :: clk :: id :: l0 :: h0 :: l1 :: h1 :: _ =>
    [sh, clk, id, l0 + h0 * 65536, l1 + h1 * 65536]
  | m => m

/-- The tuple that a row sends or receives on the SyscallResult bus of its shard, from its two
tuples on the buses between the shards. -/
def combine (forward back : List F) : List F := forward.take 2 ++ back.drop 3 ++ forward.drop 3

theorem join_halves (at_ : List F) (two : at_.length = 2) (id : ℕ) (a0 a1 : Isa.W) (flag : F) :
    join (at_ ++ (((id : ℕ) : F) :: (halves a0 ++ halves a1 ++ [flag]))) =
      message at_ id a0 a1 := by
  have whole : ∀ x : Isa.W, ((x.toNat % 65536 : ℕ) : F) + ((x.toNat / 65536 : ℕ) : F) * 65536 =
      ((x.toNat : ℕ) : F) := fun x => by
    have e : x.toNat = x.toNat % 65536 + x.toNat / 65536 * 65536 := by omega
    conv_rhs => rw [e]
    push_cast
    ring
  match at_, two with
  | [sh, clk], _ =>
    show [sh, clk, _, _, _] = [sh, clk, _, _, _]
    rw [whole, whole]

section Routes
variable {T : List (List F)} {regs : LinuxRow → ℕ → Isa.W} {shards : List Shard}

/-- What a SYSCALL row puts on the two buses. -/
theorem sent_tuples {c : Call} (h : Premises T c.2 c.1) :
    (syscallSend c.1).1 = (if sent c then 1 else 0) ∧
      (syscallSend c.1).2 = moment c ++ (((lookupId (c.2.reg 2) : ℕ) : F) ::
        (halves (c.2.reg 4) ++ halves (c.2.reg 5) ++ [if Linux (c.2.reg 2) then 1 else 0])) ∧
      join (syscallSend c.1).2 = asked c := by
  obtain ⟨-, -, e⟩ := dispatch_row h
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    simp only [sent, decide_eq_true_eq]
  · rw [e]
    rfl
  · rw [e]
    exact join_halves _ rfl _ _ _ _

/-- The value of a code fits below the field modulus. -/
theorem lookup_small (c : Isa.W) :
    ident c < 65536 ∧ cycles c < 256 ∧ lookupId c = ident c + 65536 * cycles c := by
  have small := c.isLt
  refine ⟨?_, ?_, rfl⟩
  · unfold ident
    omega
  · unfold cycles
    omega

/-- The value of the code of a Linux call is its identifier. -/
theorem linux_plain {c : Call} (h : Premises T c.2 c.1) (linux : Linux (c.2.reg 2)) :
    lookupId (c.2.reg 2) = ident (c.2.reg 2) := by
  obtain ⟨bound, both, -⟩ := dispatch_row h
  have nt : tableByte (c.2.reg 2) = 0 := by
    have : tableByte (c.2.reg 2) ≠ 1 := fun e => both ⟨linux, e⟩
    omega
  rw [lookupId, (plain_code h nt).1, Nat.mul_zero, Nat.add_zero]

/-- Each call reaches one row. The Syscall tuples that the word chips, the SysLinux chip and the
other chips of all shards receive are the calls that the SYSCALL rows send, each as often as it is
sent, with the shard, the clock, the identifier and both arguments of the call. -/
theorem delivered (sound : ∀ s ∈ shards, s.Sound T regs) (locals : ∀ s ∈ shards, s.Local)
    (between : Global shards) :
    ((gather shards).words.map join ++ ((gather shards).linux.map (fun l => (linuxCall l).2) ++
      (gather shards).chips)).Perm (((gather shards).calls.filter sent).map asked) := by
  have ok := gather_sound sound
  obtain ⟨p8, p5, -⟩ := gather_local locals
  have p7 := exact_budget between.forward
  generalize gather shards = u at *
  unfold Shard.sent8 Shard.received8 at p8
  unfold Shard.sent5 Shard.received5 at p5
  rw [bus_flags sent fun c hc => (sent_tuples (ok.calls c hc)).1, bus_ones fun _ _ => rfl] at p8
  rw [bus_ones fun _ _ => rfl, bus_ones fun _ _ => rfl] at p5 p7
  have a : ((u.calls.filter sent).map fun c => (syscallSend c.1).2).map join =
      (u.calls.filter sent).map asked := by
    rw [List.map_map]
    exact List.map_congr_left fun c hc =>
      (sent_tuples (ok.calls c (List.mem_of_mem_filter hc))).2.2
  have b : u.tables.map (fun p => (tableCall p).2) =
      (u.tables.map fun p => (tableForward p).2).map join := by
    rw [List.map_map]
    rfl
  have d : (u.core.map fun q => (coreForward q).2).map join =
      (u.core.map fun q => (coreCall q).2).map join := by
    rw [List.map_map, List.map_map]
    rfl
  rw [b] at p5
  have step := p8.map join
  rw [a, List.map_append, ← d] at step
  have mid := (p7.map join).trans p5
  exact (List.perm_append_comm.trans (mid.symm.append_right _)).trans step.symm

/-- The first two values of a tuple of a received call. -/
theorem moment_asked (c : Call) : (asked c).take 2 = moment c := rfl

/-- The rows on the path of a call. Let the SYSCALL rows have distinct pairs of a shard and a
clock. Then two SyscallCore rows, two SyscallPrecompile rows or two SysLinux rows with the same
pair do not exist, and the pairs of the received calls are distinct. -/
theorem distinct_rows (sound : ∀ s ∈ shards, s.Sound T regs) (locals : ∀ s ∈ shards, s.Local)
    (between : Global shards) (distinct : ((gather shards).calls.map moment).Nodup) :
    ((gather shards).core.map fun q => (coreForward q).2.take 2).Nodup ∧
      ((gather shards).tables.map fun p => (tableForward p).2.take 2).Nodup ∧
      (((gather shards).words.map join ++ ((gather shards).linux.map (fun l => (linuxCall l).2) ++
        (gather shards).chips)).map (·.take 2)).Nodup := by
  have ok := gather_sound sound
  have all := delivered sound locals between
  obtain ⟨p8, -, -⟩ := gather_local locals
  have p7 := exact_budget between.forward
  generalize gather shards = u at *
  unfold Shard.sent8 Shard.received8 at p8
  rw [bus_flags sent fun c hc => (sent_tuples (ok.calls c hc)).1, bus_ones fun _ _ => rfl] at p8
  rw [bus_ones fun _ _ => rfl, bus_ones fun _ _ => rfl] at p7
  have some : ((u.calls.filter sent).map moment).Nodup :=
    distinct.sublist (List.filter_sublist.map _)
  have core : (u.core.map fun q => (coreForward q).2.take 2).Nodup := by
    have k := p8.map (·.take 2)
    have e : ((u.calls.filter sent).map fun c => (syscallSend c.1).2).map (·.take 2) =
        (u.calls.filter sent).map moment := by
      rw [List.map_map]
      rfl
    rw [e, List.map_append, List.map_map] at k
    exact (k.nodup_iff.mp some).sublist (List.sublist_append_left _ _)
  refine ⟨core, ?_, ?_⟩
  · have k := p7.map (·.take 2)
    rw [List.map_map, List.map_map] at k
    exact k.nodup_iff.mp core
  · have k := all.map (·.take 2)
    rw [List.map_map] at k
    exact k.nodup_iff.mpr some

theorem same_row {ρ κ : Type} {f : ρ → κ} {l : List ρ} (h : (l.map f).Nodup) {x y : ρ}
    (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y :=
  List.inj_on_of_nodup_map h hx hy e

/-- A Linux call. Let every row satisfy its constraints, let the local buses of every shard and
the buses between the shards balance, and let no two SYSCALL rows have the same shard and clock.
Then the call of a SYSCALL row is performed by exactly one SysLinux row. The model accepts the
call with the identifier and the arguments of the SYSCALL row, the SYSCALL row leaves in `$v0` the
value that the model returns, and the SysLinux row leaves in `$a3` the value of the model and
makes the other register accesses of the model at the shard and the clock of the call. -/
theorem linux_call (sound : ∀ s ∈ shards, s.Sound T regs) (locals : ∀ s ∈ shards, s.Local)
    (between : Global shards) (distinct : ((gather shards).calls.map moment).Nodup) {c : Call}
    (member : c ∈ (gather shards).calls) (linux : Linux (c.2.reg 2)) :
    ∃ l ∈ (gather shards).linux, ∃ e : Outcome,
      call (ident (c.2.reg 2)) (c.2.reg 4) (c.2.reg 5) (regs l) = some e ∧
      Performs c.2 (after c.2 e.v0) (stateSend c.1) (memorySends c.1) (memoryReceives c.1) ∧
      linuxCall l = (1, asked c) ∧
      Accesses (moment c) (regs l) e.accesses (linuxSends l) (linuxReceives l) ∧
      List.count (moment c) ((gather shards).linux.map fun l => (linuxCall l).2.take 2) = 1 ∧
      ∀ l' ∈ (gather shards).linux, (linuxCall l').2.take 2 = moment c → l' = l := by
  have ok := gather_sound sound
  obtain ⟨nc, nt, nr⟩ := distinct_rows sound locals between distinct
  obtain ⟨p8, p5, pr⟩ := gather_local locals
  have p7 := exact_budget between.forward
  have pg := exact_budget between.returns
  generalize gather shards = u at *
  have nl : (u.linux.map fun l => (linuxCall l).2.take 2).Nodup := by
    rw [List.map_append, List.map_append] at nr
    have k := (List.nodup_append.mp (List.nodup_append.mp nr).2.1).1
    rwa [List.map_map] at k
  unfold Shard.sent8 Shard.received8 at p8
  unfold Shard.sent5 Shard.received5 at p5
  unfold Shard.resultsSent Shard.resultsReceived at pr
  have results : ∀ c ∈ u.calls, (resultSend c.1).1 =
      if decide (Linux (c.2.reg 2)) then 1 else 0 := fun c hc => by
    obtain ⟨_, -, -, e⟩ := syscall_row (ok.calls c hc)
    rw [e]
    simp only [decide_eq_true_eq]
  have coreFlag : ∀ q ∈ u.core, (coreResult q).1 = if decide (q.v9 = 1) then 1 else 0 :=
    fun q hq => by
      have h := ok.core q hq
      unfold Chips.SyscallCore.SyscallCore.constraints
        Chips.SyscallCore.SyscallCore.constraints_0 at h
      show q.v9 = _
      rcases Bridge.Alu.bit h.1 with f | f <;> rw [f] <;> decide
  have tableFlag : ∀ p ∈ u.tables, (tableResult p).1 = if decide (p.v9 = 1) then 1 else 0 :=
    fun p hp => by
      have h := ok.tables p hp
      unfold Chips.SyscallPrecompile.SyscallPrecompile.constraints
        Chips.SyscallPrecompile.SyscallPrecompile.constraints_0 at h
      show p.v9 = _
      rcases Bridge.Alu.bit h.1 with f | f <;> rw [f] <;> decide
  rw [bus_flags sent fun c hc => (sent_tuples (ok.calls c hc)).1, bus_ones fun _ _ => rfl] at p8
  rw [bus_ones fun _ _ => rfl, bus_ones fun _ _ => rfl] at p5 p7 pg
  rw [bus_flags (fun c : Call => decide (Linux (c.2.reg 2))) results,
    bus_flags (fun p : TableRow => decide (p.v9 = 1)) tableFlag,
    bus_flags (fun q : CoreRow => decide (q.v9 = 1)) coreFlag, bus_ones fun _ _ => rfl] at pr
  have premises := ok.calls c member
  obtain ⟨-, tuple, joined⟩ := sent_tuples premises
  -- The SyscallCore row that receives the call.
  have onBus : (syscallSend c.1).2 ∈ (u.calls.filter sent).map fun c => (syscallSend c.1).2 :=
    List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨member, decide_eq_true (Or.inl linux)⟩, rfl⟩
  have flag : (syscallSend c.1).2.getD 7 0 = 1 := by
    rw [tuple, ite_eq_left linux]
    rfl
  obtain ⟨q, hq, eq⟩ : ∃ q ∈ u.core, (coreCall q).2 = (syscallSend c.1).2 := by
    rcases List.mem_append.mp (p8.subset onBus) with m | m
    · exact List.mem_map.mp m
    · rw [(ok.words _ m).2] at flag
      exact absurd flag (by decide)
  have qFlag : q.v9 = 1 := by
    rw [← eq] at flag
    exact flag
  have qKey : (coreForward q).2.take 2 = moment c := congrArg (·.take 2) eq
  -- The SyscallPrecompile row that receives the call and the result.
  obtain ⟨p, hp, ep⟩ := List.mem_map.mp (p7.subset (List.mem_map.mpr ⟨q, hq, rfl⟩))
  obtain ⟨p', hp', ep'⟩ := List.mem_map.mp (pg.subset (List.mem_map.mpr ⟨q, hq, rfl⟩))
  have pKey : (tableForward p).2.take 2 = moment c := (congrArg (·.take 2) ep).trans qKey
  obtain rfl : p' = p := same_row nt hp' hp
    ((congrArg (·.take 2) ep').trans (qKey.trans pKey.symm))
  have through : (tableResult p').2 = (coreResult q).2 := by
    show combine (tableForward p').2 (tableReturn p').2 = combine (coreForward q).2 (coreReturn q).2
    rw [ep, ep']
  have sentOn : (tableCall p').2 = asked c := by
    have h : (tableCall p').2 = join (tableForward p').2 := rfl
    rw [h, ep, ← joined, ← eq]
    rfl
  -- The SysLinux row that receives the call.
  have idLt := (lookup_small (c.2.reg 2)).1
  have plain := linux_plain premises linux
  obtain ⟨l, hl, el⟩ : ∃ l ∈ u.linux, (linuxCall l).2 = asked c := by
    have m := p5.subset (List.mem_map.mpr ⟨p', hp, rfl⟩)
    rw [sentOn] at m
    rcases List.mem_append.mp m with m | m
    · exact List.mem_map.mp m
    · have k := (ok.chips _ m).2
      have v : (asked c).getD 2 0 = ((ident (c.2.reg 2) : ℕ) : F) := by
        rw [← plain]
        rfl
      rw [v, ZMod.val_natCast_of_lt (show _ < 2130706433 by omega)] at k
      unfold Linux at linux
      omega
  have lKey : (linuxCall l).2.take 2 = moment c := congrArg (·.take 2) el
  -- The result of the SYSCALL row is the result of the SysLinux row.
  have same : (resultSend c.1).2 = (linuxResult l).2 := by
    have back := pr.symm.subset (List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩))
    rcases List.mem_append.mp back with m | m
    · obtain ⟨c', hc', e⟩ := List.mem_map.mp m
      obtain rfl : c' = c := same_row distinct (List.mem_of_mem_filter hc') member
        ((congrArg (·.take 2) e).trans lKey)
      exact e
    · obtain ⟨p'', hp'', e⟩ := List.mem_map.mp m
      obtain rfl : p'' = p' := same_row nt (List.mem_of_mem_filter hp'') hp
        ((congrArg (·.take 2) e).trans (lKey.trans pKey.symm))
      have mine := pr.subset (List.mem_append_left _ (List.mem_map.mpr
        ⟨c, List.mem_filter.mpr ⟨member, decide_eq_true linux⟩, rfl⟩))
      rcases List.mem_append.mp mine with m | m
      · obtain ⟨q', hq', e'⟩ := List.mem_map.mp m
        obtain rfl : q' = q := same_row nc (List.mem_of_mem_filter hq') hq
          ((congrArg (·.take 2) e').trans qKey.symm)
        exact e'.symm.trans (through.symm.trans e)
      · obtain ⟨l', hl', e'⟩ := List.mem_map.mp m
        obtain rfl : l' = l := same_row nl hl' hl ((congrArg (·.take 2) e').trans lKey.symm)
        exact e'.symm
  -- Both tuples of the SysLinux row name the call of the model.
  obtain ⟨sh, clk, id, a0, a1, e, idSmall, he, hc, hr, acc⟩ := linux_row (ok.linux l hl).1
    (ok.linux l hl).2
  obtain ⟨result, performs, -, out⟩ := syscall_row premises
  rw [hr, out] at same
  rw [hc] at el
  have at_ : [sh, clk] = moment c := congrArg (·.take 2) el
  have fields : halves result ++ halves (c.2.reg 4) ++ halves (c.2.reg 5) =
      halves e.v0 ++ halves a0 ++ halves a1 := congrArg (·.drop 2) same
  have r0 : result = e.v0 := halves_inj (congrArg (·.take 2) fields)
  have r1 : c.2.reg 4 = a0 := halves_inj (congrArg (fun m => (m.drop 2).take 2) fields)
  have r2 : c.2.reg 5 = a1 := halves_inj (congrArg (fun m => m.drop 4) fields)
  have i : id = ident (c.2.reg 2) := by
    have v : ((id : ℕ) : F) = ((ident (c.2.reg 2) : ℕ) : F) := by
      rw [← plain]
      exact congrArg (fun m => m.getD 2 0) el
    exact natCast_inj (by omega) (by omega) v
  subst r0 i
  rw [← r1, ← r2] at he
  rw [at_] at acc
  refine ⟨l, hl, e, he, performs, ?_, acc,
    List.count_eq_one_of_mem nl (List.mem_map.mpr ⟨l, hl, lKey⟩),
    fun l' hl' key => same_row nl hl' hl (key.trans lKey.symm)⟩
  rw [hc, ← el]

/-- A call that is sent and is not a Linux call. It is received exactly once, by a 256-bit word
chip or by the chip of another call, no SysLinux row receives it, and no other received call has
its shard and clock. -/
theorem table_call (sound : ∀ s ∈ shards, s.Sound T regs) (locals : ∀ s ∈ shards, s.Local)
    (between : Global shards) (distinct : ((gather shards).calls.map moment).Nodup) {c : Call}
    (member : c ∈ (gather shards).calls) (table : tableByte (c.2.reg 2) = 1)
    (other : ¬ Linux (c.2.reg 2)) :
    List.count (asked c) ((gather shards).words.map join ++ (gather shards).chips) = 1 ∧
      (∀ m ∈ (gather shards).words.map join ++ (gather shards).chips, m.take 2 = moment c →
        m = asked c) ∧
      ∀ l ∈ (gather shards).linux, (linuxCall l).2.take 2 ≠ moment c := by
  have ok := gather_sound sound
  have all := delivered sound locals between
  obtain ⟨-, -, nr⟩ := distinct_rows sound locals between distinct
  generalize gather shards = u at *
  have inside : asked c ∈ u.words.map join ++ (u.linux.map (fun l => (linuxCall l).2) ++ u.chips) :=
    all.symm.subset (List.mem_map.mpr
      ⟨c, List.mem_filter.mpr ⟨member, decide_eq_true (Or.inr table)⟩, rfl⟩)
  have only : ∀ m ∈ u.words.map join ++ (u.linux.map (fun l => (linuxCall l).2) ++ u.chips),
      m.take 2 = moment c → m = asked c := fun m hm key => same_row nr hm inside key
  have none : ∀ l ∈ u.linux, (linuxCall l).2.take 2 ≠ moment c := by
    intro l hl key
    have e := only _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.mpr ⟨l, hl, rfl⟩))) key
    obtain ⟨sh, clk, id, a0, a1, o, idSmall, he, hc, -⟩ := linux_row (ok.linux l hl).1
      (ok.linux l hl).2
    rw [hc] at e
    have v : ((id : ℕ) : F) = ((lookupId (c.2.reg 2) : ℕ) : F) :=
      congrArg (fun m => m.getD 2 0) e
    obtain ⟨idLt, cycLt, sum⟩ := lookup_small (c.2.reg 2)
    have i := natCast_inj (by omega) (by omega) v
    have large := call_linux he
    unfold Linux at other
    omega
  have rearranged : (u.words.map join ++ (u.linux.map (fun l => (linuxCall l).2) ++ u.chips)).Perm
      (u.linux.map (fun l => (linuxCall l).2) ++ (u.words.map join ++ u.chips)) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  have outside : asked c ∉ u.linux.map fun l => (linuxCall l).2 := by
    intro m
    obtain ⟨l, hl, e⟩ := List.mem_map.mp m
    exact none l hl (congrArg (·.take 2) e)
  refine ⟨?_, fun m hm => only m (rearranged.symm.subset (List.mem_append_right _ hm)), none⟩
  have once := List.count_eq_one_of_mem (List.Nodup.of_map _ nr) inside
  rwa [rearranged.count_eq, List.count_append, List.count_eq_zero.mpr outside, Nat.zero_add] at once

/-- The value that the Syscall tuple carries for the code `n`. -/
def lookupOf (n : ℕ) : ℕ := n % 65536 + 65536 * (n / 16777216)

/-- **The codes of a run.** Under the premises of `linux_call` and `table_call`, let the word chips
and the chips of the other calls receive the values of `tableCodes` only. Then the 32-bit code of
every SYSCALL row is one that the executor accepts: one of the ten codes that the SyscallInstrs
chip handles, a Linux call that the model accepts, or a code with a table. -/
theorem accepted_code (sound : ∀ s ∈ shards, s.Sound T regs) (locals : ∀ s ∈ shards, s.Local)
    (between : Global shards) (distinct : ((gather shards).calls.map moment).Nodup)
    (values : ∀ m ∈ (gather shards).words ++ (gather shards).chips,
      ∃ n ∈ tableCodes, m.getD 2 0 = ((lookupOf n : ℕ) : F)) {c : Call}
    (member : c ∈ (gather shards).calls) :
    (c.2.reg 2).toNat ∈ localCodes ∨
      (Linux (c.2.reg 2) ∧ ∃ l ∈ (gather shards).linux, ∃ e : Outcome,
        call (c.2.reg 2).toNat (c.2.reg 4) (c.2.reg 5) (regs l) = some e) ∨
      (c.2.reg 2).toNat ∈ tableCodes := by
  have ok := gather_sound sound
  rcases code_row (ok.calls c member) with here | ⟨linux, whole⟩ | ⟨table, other, -⟩
  · exact Or.inl here
  · obtain ⟨l, hl, e, he, -⟩ := linux_call sound locals between distinct member linux
    exact Or.inr (Or.inl ⟨linux, l, hl, e, by rw [whole]; exact he⟩)
  · refine Or.inr (Or.inr ?_)
    have once := (table_call sound locals between distinct member table other).1
    have inside : asked c ∈ (gather shards).words.map join ++ (gather shards).chips :=
      List.count_pos_iff.mp (by omega)
    obtain ⟨n, hn, value⟩ : ∃ n ∈ tableCodes, (asked c).getD 2 0 = ((lookupOf n : ℕ) : F) := by
      rcases List.mem_append.mp inside with m | m
      · obtain ⟨x, hx, e⟩ := List.mem_map.mp m
        obtain ⟨n, hn, v⟩ := values x (List.mem_append_left _ hx)
        refine ⟨n, hn, ?_⟩
        rw [← e, ← v]
        have len := (ok.words x hx).1
        match x, len with
        | [_, _, _, _, _, _, _, _], _ => rfl
      · exact values _ (List.mem_append_right _ m)
    have shape : ∀ n ∈ tableCodes, n = n % 65536 + 65536 + 16777216 * (n / 16777216) ∧
        n / 16777216 < 256 := by decide
    obtain ⟨form, high⟩ := shape n hn
    obtain ⟨idLt, cycLt, sum⟩ := lookup_small (c.2.reg 2)
    have v : ((lookupId (c.2.reg 2) : ℕ) : F) = ((lookupOf n : ℕ) : F) := value
    have same := natCast_inj (by omega) (by unfold lookupOf; omega) v
    have parts := code_parts (c.2.reg 2)
    unfold lookupOf at same
    have e : (c.2.reg 2).toNat = n := by omega
    rw [e]
    exact hn

end Routes

section Clocks
variable {ρ ι : Type}

/-- The instruction rows of one shard receive distinct pairs of a shard and a clock. The premises
are those of `shard_run` on the State bus. -/
theorem shard_moments (pv : ℕ → F) (receive send : ρ → List F) (rows : List ρ)
    (balanced : Balanced (initial pv :: rows.map send) (final pv :: rows.map receive))
    (grows : ∀ row ∈ rows, timestamp (receive row) < timestamp (send row)) :
    (rows.map fun row => (receive row).take 2).Nodup := by
  obtain ⟨order, perm, linked⟩ := Lib.Chain.ordered timestamp receive send rows (initial pv)
    (final pv) (exact_budget balanced) grows
  have grows' : ∀ row ∈ order, timestamp (receive row) < timestamp (send row) :=
    fun row hr => grows row (perm.subset hr)
  have later : ∀ (order : List ρ) (first last : List F),
      (∀ row ∈ order, timestamp (receive row) < timestamp (send row)) →
      Lib.Chain.Linked receive send first order last →
      (∀ row ∈ order, timestamp first ≤ timestamp (receive row)) ∧
        order.Pairwise fun a b => timestamp (receive a) < timestamp (receive b) := by
    intro order
    induction order with
    | nil => exact fun _ _ _ _ => ⟨fun _ h => absurd h (by simp), List.Pairwise.nil⟩
    | cons row rest ih =>
      intro first last up link
      obtain ⟨here, next⟩ := link
      obtain ⟨low, pair⟩ := ih (send row) last
        (fun r hr => up r (List.mem_cons_of_mem _ hr)) next
      have step := up row List.mem_cons_self
      refine ⟨fun r hr => ?_, List.Pairwise.cons
        (fun r hr => lt_of_lt_of_le step (low r hr)) pair⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · rw [here]
      · rw [← here]
        exact le_of_lt (lt_of_lt_of_le step (low r hr))
  have clock : ∀ m m' : List F, m.take 2 = m'.take 2 → timestamp m = timestamp m' := by
    intro m m' e
    have k : ∀ m : List F, (m.take 2).getD 1 0 = m.getD 1 0 := by
      intro m
      match m with
      | [] => rfl
      | [_] => rfl
      | _ :: _ :: _ => rfl
    rw [timestamp, timestamp, ← k m, ← k m', e]
  have nodup : (order.map fun row => (receive row).take 2).Nodup :=
    List.pairwise_map.mpr ((later order _ _ grows' linked).2.imp
      fun {a b} lt e => absurd (clock _ _ e) (Nat.ne_of_lt lt))
  exact (perm.map _).nodup_iff.mp nodup

/-- The premise of `linux_call` and `table_call` on distinct clocks. Let the State bus of every
shard balance, let every instruction row send the shard that it receives with a larger timestamp,
and let two shards that have instruction rows have different execution shards. Then no two
instruction rows receive the same shard and clock. -/
theorem distinct_moments (shards : List ι) (pv : ι → ℕ → F) (rows : ι → List ρ)
    (receive send : ρ → List F)
    (balanced : ∀ s ∈ shards, Balanced (initial (pv s) :: (rows s).map send)
      (final (pv s) :: (rows s).map receive))
    (grows : ∀ s ∈ shards, ∀ row ∈ rows s, timestamp (receive row) < timestamp (send row))
    (keeps : ∀ s ∈ shards, ∀ row ∈ rows s, (send row).head? = (receive row).head?)
    (different : shards.Pairwise fun s t => rows s ≠ [] → rows t ≠ [] →
      pv s executionShard ≠ pv t executionShard) :
    ((shards.flatMap rows).map fun row => (receive row).take 2).Nodup := by
  rw [List.map_flatMap]
  refine List.nodup_flatMap.mpr ⟨fun s hs =>
    shard_moments (pv s) receive send (rows s) (balanced s hs) (grows s hs), ?_⟩
  refine List.Pairwise.imp_of_mem (fun {s t} hs ht diff => ?_) different
  intro m ms mt
  obtain ⟨a, ha, ea⟩ := List.mem_map.mp ms
  obtain ⟨b, hb, eb⟩ := List.mem_map.mp mt
  have sa := ((shard_rows (pv s) receive send (rows s) (balanced s hs) (grows s hs)
    (keeps s hs)).2 a ha).1
  have sb := ((shard_rows (pv t) receive send (rows t) (balanced t ht) (grows t ht)
    (keeps t ht)).2 b hb).1
  have head : ∀ m : List F, (m.take 2).head? = m.head? := fun m => by cases m <;> rfl
  have e : (receive a).head? = (receive b).head? := by rw [← head, ← head (receive b), ea, eb]
  exact diff (List.ne_nil_of_mem ha) (List.ne_nil_of_mem hb)
    (Option.some.inj (sa.symm.trans (e.trans sb)))

/-- `distinct_moments` for the SYSCALL rows. `embed` places a SYSCALL row among the instruction rows
of its shard. -/
theorem distinct_calls (shards : List ι) (shard : ι → Shard) (pv : ι → ℕ → F) (rows : ι → List ρ)
    (receive send : ρ → List F) (embed : Call → ρ)
    (row : ∀ c, receive (embed c) = stateReceive c.1)
    (part : ∀ s ∈ shards, ((shard s).calls.map embed).Sublist (rows s))
    (balanced : ∀ s ∈ shards, Balanced (initial (pv s) :: (rows s).map send)
      (final (pv s) :: (rows s).map receive))
    (grows : ∀ s ∈ shards, ∀ r ∈ rows s, timestamp (receive r) < timestamp (send r))
    (keeps : ∀ s ∈ shards, ∀ r ∈ rows s, (send r).head? = (receive r).head?)
    (different : shards.Pairwise fun s t => rows s ≠ [] → rows t ≠ [] →
      pv s executionShard ≠ pv t executionShard) :
    ((gather (shards.map shard)).calls.map moment).Nodup := by
  have all := distinct_moments shards pv rows receive send balanced grows keeps different
  have sub : ∀ l : List ι, (∀ s ∈ l, ((shard s).calls.map embed).Sublist (rows s)) →
      ((l.flatMap fun s => (shard s).calls).map embed).Sublist (l.flatMap rows) := by
    intro l
    induction l with
    | nil => exact fun _ => List.Sublist.refl _
    | cons s l ih =>
      intro h
      rw [List.flatMap_cons, List.flatMap_cons, List.map_append]
      exact (h s List.mem_cons_self).append (ih fun t ht => h t (List.mem_cons_of_mem _ ht))
  have k := all.sublist ((sub shards part).map fun r => (receive r).take 2)
  rw [List.map_map] at k
  have e : (gather (shards.map shard)).calls = shards.flatMap fun s => (shard s).calls :=
    List.flatMap_map ..
  rw [e]
  refine (List.map_congr_left fun c _ => ?_) ▸ k
  show (receive (embed c)).take 2 = moment c
  rw [row c]
  rfl

end Clocks

end ZirenDet.Receivers
