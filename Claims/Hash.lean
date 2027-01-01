import Projects.Ziren.ZkmCoreMachine.Hash.SpongeCall
import Projects.Ziren.ZkmCoreMachine.Hash.Order

/-! Claims about the SHA-256 and Keccak precompile chips of the core machine. A `Shard`
holds the rows of the six chips, `Valid` says that they satisfy the extracted constraints
and that their active byte lookups are rows of the byte table, `Balanced` is the balance of
the PrecompileChain bus, and `Consistent` says that the accesses `xs` are a history of one
memory. `Stored xs init t a x` says that the word at byte address `a` is `x` just before
time `t`. The model and its limits are in `Projects/Ziren/ZkmCoreMachine/Hash/README.md`. -/
open Spec.Ziren.Core Ziren.Hash Lib.Memory

namespace Formal

/-- The Memory, Syscall and PrecompileChain messages of a row of each hash chip. -/
theorem hash_messages (c : Chip) (m : Row) :
    ((c.sends m).filter fun l => decide (l.bus = .memory)) = (c.accesses m).map (fun x => x.2.sent x.1) ∧
    ((c.receives m).filter fun l => decide (l.bus = .memory)) =
      (c.accesses m).map (fun x => x.2.received x.1) ∧
    ((c.sends m).filter fun l => decide (l.bus = .syscall)) = [] ∧
    ((c.receives m).filter fun l => decide (l.bus = .syscall)) = c.syscalls m ∧
    ((c.sends m).filter fun l => decide (l.bus = .precompileChain)) = c.chainSends m ∧
    ((c.receives m).filter fun l => decide (l.bus = .precompileChain)) = c.chainReceives m :=
  ⟨memory_sends c m, memory_receives c m, syscall_sends c m, syscall_receives c m, chain_sends c m,
    chain_receives c m⟩

/-- The pointers of the SHA-256 calls are multiples of four, and the words that they name
lie in the user range. -/
theorem hash_pointers {s : Shard} (v : s.Valid) :
    (∀ c ∈ s.rows .shaExtendControl, c 3 = 1 →
      4 ∣ (c 2).val ∧ 65536 ≤ (c 2).val ∧ (c 2).val + 256 ≤ 2130706432) ∧
    ∀ c ∈ s.rows .shaCompressControl, c 4 = 1 →
      (4 ∣ (c 2).val ∧ 65536 ≤ (c 2).val ∧ (c 2).val + 256 ≤ 2130706432) ∧
        4 ∣ (c 3).val ∧ 65536 ≤ (c 3).val ∧ (c 3).val + 32 ≤ 2130706432 :=
  ⟨fun _ hc real => extend_pointer v hc real, fun _ hc real => compress_pointers v hc real⟩

/-- A balanced Memory bus gives the history that the calls assume. The accesses of the
hash chips are ordered by their constraints, and those of the other chips by assumption. -/
theorem hash_history {s : Shard} (v : s.Valid) {xs : List (Access Base (List Base) Time)}
    {init final : List (Cell Base (List Base) Time)} (balanced : Balanced xs init final)
    (once : (init.map Cell.addr).Nodup)
    (range : ∀ x ∈ xs.map Access.produced ++ init, InRange x.time)
    (others : ∀ x ∈ xs, InRange x.prevTime → x.prevTime < x.time ∨
      ∃ c, ∃ m ∈ s.rows c, ∃ t ∈ c.accesses m, t.1 = 1 ∧ t.2.access = x) :
    Consistent xs init final :=
  balanced_history v balanced once range others

/-- The word stored at an address is unique. -/
theorem hash_stored {xs : List (Access Base (List Base) Time)}
    {init final : List (Cell Base (List Base) Time)} (history : Consistent xs init final)
    (once : (init.map Cell.addr).Nodup) {t : Time} {a x y : Nat} (hx : Stored xs init t a x)
    (hy : Stored xs init t a y) : x = y :=
  stored_unique history once hx hy

/-- A real ShaExtend row writes the word of the message schedule for the words 16, 15, 7
and 2 places earlier, which it reads. -/
theorem sha_extend_row {s : Shard} (v : s.Valid) {m : Row} (hm : m ∈ s.rows .shaExtend)
    (real : m 165 = 1) :
    word m 156 = expand (word m 110) (word m 4) (word m 119) (word m 57) :=
  (extend_row (v.zero _ m hm) (v.bytes _ m hm) real).2.2.2.2.2

/-- After a SHA_EXTEND call the 64 words at its pointer are the message schedule of the 16
words that they start with. -/
theorem sha_extend_call {s : Shard} (v : s.Valid) (b : s.Balanced)
    {xs : List (Access Base (List Base) Time)} {init final : List (Cell Base (List Base) Time)}
    (history : Consistent xs init final) (once : (init.map Cell.addr).Nodup)
    (recorded : s.Recorded xs) {c : Row} (hc : c ∈ s.rows .shaExtendControl) (real : c 3 = 1)
    (clock : (c 1).val + 48 < 2130706433) (quiet : ExtendQuiet s c xs) :
    ∃ W : Nat → Nat,
      (∀ j < 16, Stored xs init (time (c 0).val (c 1).val) (wordAddr (c 2) j) (W j)) ∧
      ∀ j < 64, Stored xs init (time (c 0).val ((c 1).val + 48)) (wordAddr (c 2) j)
        ((schedule ((List.range 16).map W)).getD j 0) :=
  extend_call v b history once recorded hc real clock quiet

/-- After a SHA_COMPRESS call the eight words at its state pointer are the compression of
the words that they start with and the 64 words at its schedule pointer. -/
theorem sha_compress_call {s : Shard} (v : s.Valid) (b : s.Balanced)
    {xs : List (Access Base (List Base) Time)} {init final : List (Cell Base (List Base) Time)}
    (history : Consistent xs init final) (once : (init.map Cell.addr).Nodup)
    (recorded : s.Recorded xs) {c : Row} (hc : c ∈ s.rows .shaCompressControl) (real : c 4 = 1)
    (clock : (c 1).val + 1 < 2130706433) :
    ∃ H W : Nat → Nat,
      (∀ j < 8, Stored xs init (time (c 0).val (c 1).val) (wordAddr (c 3) j) (H j)) ∧
      (∀ n < 64, Stored xs init (time (c 0).val (c 1).val) (wordAddr (c 2) n) (W n)) ∧
      ∀ j < 8, Stored xs init (time (c 0).val ((c 1).val + 2)) (wordAddr (c 3) j)
        (Ziren.Hash.stateWord (compressWords (stateOf H) ((List.range 64).map W)) j) :=
  compress_call v b history once recorded hc real clock

/-- The compression of FIPS 180-4 is the function of the two calls: the schedule of the
16 big-endian words of a block, then the compression with the 64 words. -/
theorem sha_compress_block (h : BitVM.Circuits.Sha256.State) (block : BitVM.Circuits.Sha256.Bytes) :
    BitVM.Circuits.Sha256.compress h block =
      compressWords h (schedule (BitVM.Circuits.Sha256.words 16 block)) :=
  compress_block h block

/-- After a KECCAK_SPONGE call the 16 output words are the first 16 words of the sponge
over the blocks of 36 words at its input pointer. The number of blocks is the length word
over 36. That a worker row performs four rounds is the premise `layered`. -/
theorem keccak_sponge_call {s : Shard} (v : s.Valid) (b : s.Balanced) (layered : s.Layered)
    (calls : s.OneCall) {xs : List (Access Base (List Base) Time)}
    {init final : List (Cell Base (List Base) Time)} (history : Consistent xs init final)
    (recorded : s.Recorded xs) {c : Row} (hc : c ∈ s.rows .keccakSpongeControl) (first : c 4 = 1)
    (clock : (c 1).val + 1 < 2130706433) :
    ∃ (n : Nat) (M : Nat → Nat), 0 < n ∧ (c 8).val + 144 * n ≤ 2130706432 ∧
      Stored xs init (time (c 0).val (c 1).val) (wordAddr (c 9) 16) (36 * n) ∧
      (∀ i < 36 * n, Stored xs init (time (c 0).val (c 1).val) (wordAddr (c 8) i) (M i)) ∧
      ∀ j < 16, Stored xs init (time (c 0).val ((c 1).val + 2)) (wordAddr (c 9) j)
        (Keccak.stateWord (Keccak.sponge ((List.range n).map fun k =>
          (List.range 36).map fun w => M (36 * k + w))) j) :=
  sponge_call v b layered calls history recorded hc first clock

end Formal
