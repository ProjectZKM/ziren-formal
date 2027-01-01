import Projects.Ziren.ZkmRecursionCore.Proofs.Fast

/-! Run the compiler model on a whole program. The arguments are a file with
one builder operation per line and a file with one instruction per line, as the
probe `extractor/programs.rs` writes them. The run succeeds if the implementation
with tables, which `fast_sound` relates to the model, returns these
instructions, and it prints the number of counted reads. This file is
interpreted and is not checked by the kernel. -/
open zkm_recursion_core.compiler Spec.Ziren.Machine

inductive Item where
  | name (s : String)
  | n (x : Nat)
  | g (xs : Array Nat)

structure Scan where
  items : Array Item := #[]
  group : Array Nat := #[]
  depth : Nat := 0
  word : String := ""
  number : Option Nat := none

def Scan.flush (s : Scan) : Scan :=
  let s := if s.word.isEmpty then s else { s with items := s.items.push (.name s.word), word := "" }
  match s.number with
  | none => s
  | some x =>
    if s.depth = 0 then { s with items := s.items.push (.n x), number := none }
    else { s with group := s.group.push x, number := none }

def Scan.step (s : Scan) (c : Char) : Scan :=
  if c.isDigit && s.word.isEmpty then
    { s with number := some ((s.number.getD 0) * 10 + (c.toNat - 48)) }
  else if c.isAlphanum then { s with word := s.word.push c }
  else
    let s := s.flush
    if c = '[' || c = '(' || c = '⟨' then { s with depth := s.depth + 1 }
    else if c = ']' || c = ')' || c = '⟩' then
      if s.depth = 1 then { s with items := s.items.push (.g s.group), group := #[], depth := 0 }
      else { s with depth := s.depth - 1 }
    else s

def scan (line : String) : List Item := (line.foldl Scan.step {}).flush.items.toList

def ext (c : Array Nat) : Ext := ⟨c[0]!, c[1]!, c[2]!, c[3]!, c[4]!⟩

def pairs (xs : Array Nat) (i : Nat) : Nat × Nat := (xs[2 * i]!, xs[2 * i + 1]!)

def arith : String → Option Arith
  | "add" => some .add
  | "sub" => some .sub
  | "mul" => some .mul
  | "div" => some .div
  | "assert" => some .assert
  | _ => none

def ir : List Item → Option Ir
  | .name kind :: args =>
    match kind, args with
    | "ImmV", [.n d, .n c] => some (.ImmV d c)
    | "ImmF", [.n d, .n c] => some (.ImmF d c)
    | "ImmE", [.n d, .g c] => some (.ImmE d (ext c))
    | "AddV", [.n d, .n l, .n r] => some (.AddV d l r)
    | "AddVI", [.n d, .n l, .n c] => some (.AddVI d l c)
    | "AddF", [.n d, .n l, .n r] => some (.AddF d l r)
    | "AddFI", [.n d, .n l, .n c] => some (.AddFI d l c)
    | "AddE", [.n d, .n l, .n r] => some (.AddE d l r)
    | "AddEI", [.n d, .n l, .g c] => some (.AddEI d l (ext c))
    | "AddEF", [.n d, .n l, .n r] => some (.AddEF d l r)
    | "AddEFI", [.n d, .n l, .n c] => some (.AddEFI d l c)
    | "AddEFFI", [.n d, .n l, .g c] => some (.AddEFFI d l (ext c))
    | "SubV", [.n d, .n l, .n r] => some (.SubV d l r)
    | "SubVI", [.n d, .n l, .n c] => some (.SubVI d l c)
    | "SubVIN", [.n d, .n c, .n r] => some (.SubVIN d c r)
    | "SubF", [.n d, .n l, .n r] => some (.SubF d l r)
    | "SubFI", [.n d, .n l, .n c] => some (.SubFI d l c)
    | "SubFIN", [.n d, .n c, .n r] => some (.SubFIN d c r)
    | "SubE", [.n d, .n l, .n r] => some (.SubE d l r)
    | "SubEI", [.n d, .n l, .g c] => some (.SubEI d l (ext c))
    | "SubEIN", [.n d, .g c, .n r] => some (.SubEIN d (ext c) r)
    | "SubEFI", [.n d, .n l, .n c] => some (.SubEFI d l c)
    | "SubEF", [.n d, .n l, .n r] => some (.SubEF d l r)
    | "MulV", [.n d, .n l, .n r] => some (.MulV d l r)
    | "MulVI", [.n d, .n l, .n c] => some (.MulVI d l c)
    | "MulF", [.n d, .n l, .n r] => some (.MulF d l r)
    | "MulFI", [.n d, .n l, .n c] => some (.MulFI d l c)
    | "MulE", [.n d, .n l, .n r] => some (.MulE d l r)
    | "MulEI", [.n d, .n l, .g c] => some (.MulEI d l (ext c))
    | "MulEFI", [.n d, .n l, .n c] => some (.MulEFI d l c)
    | "MulEF", [.n d, .n l, .n r] => some (.MulEF d l r)
    | "DivF", [.n d, .n l, .n r] => some (.DivF d l r)
    | "DivFI", [.n d, .n l, .n c] => some (.DivFI d l c)
    | "DivFIN", [.n d, .n c, .n r] => some (.DivFIN d c r)
    | "DivE", [.n d, .n l, .n r] => some (.DivE d l r)
    | "DivEI", [.n d, .n l, .g c] => some (.DivEI d l (ext c))
    | "DivEIN", [.n d, .g c, .n r] => some (.DivEIN d (ext c) r)
    | "DivEFI", [.n d, .n l, .n c] => some (.DivEFI d l c)
    | "DivEFIN", [.n d, .n c, .n r] => some (.DivEFIN d c r)
    | "DivEF", [.n d, .n l, .n r] => some (.DivEF d l r)
    | "NegV", [.n d, .n x] => some (.NegV d x)
    | "NegF", [.n d, .n x] => some (.NegF d x)
    | "NegE", [.n d, .n x] => some (.NegE d x)
    | "InvV", [.n d, .n x] => some (.InvV d x)
    | "InvF", [.n d, .n x] => some (.InvF d x)
    | "InvE", [.n d, .n x] => some (.InvE d x)
    | "Select", [.n bit, .n d1, .n d2, .n l, .n r] => some (.Select bit d1 d2 l r)
    | "AssertEqV", [.n l, .n r] => some (.AssertEqV l r)
    | "AssertEqF", [.n l, .n r] => some (.AssertEqF l r)
    | "AssertEqE", [.n l, .n r] => some (.AssertEqE l r)
    | "AssertEqVI", [.n l, .n c] => some (.AssertEqVI l c)
    | "AssertEqFI", [.n l, .n c] => some (.AssertEqFI l c)
    | "AssertEqEI", [.n l, .g c] => some (.AssertEqEI l (ext c))
    | "AssertNeV", [.n l, .n r] => some (.AssertNeV l r)
    | "AssertNeF", [.n l, .n r] => some (.AssertNeF l r)
    | "AssertNeE", [.n l, .n r] => some (.AssertNeE l r)
    | "AssertNeVI", [.n l, .n c] => some (.AssertNeVI l c)
    | "AssertNeFI", [.n l, .n c] => some (.AssertNeFI l c)
    | "AssertNeEI", [.n l, .g c] => some (.AssertNeEI l (ext c))
    | "CircuitV2Poseidon2PermuteKoalaBear", [.g dst, .g src] => some (.CircuitV2Poseidon2PermuteKoalaBear (fun i => dst[i.val]!) (fun i => src[i.val]!))
    | "CircuitV2HintBitsF", [.g out, .n x] => some (.CircuitV2HintBitsF out.toList x)
    | "CircuitV2CommitPublicValues", [.g all] => some (.CircuitV2CommitPublicValues all.toList)
    | "PrintV", [.n x] => some (.PrintV x)
    | "PrintF", [.n x] => some (.PrintF x)
    | "PrintE", [.n x] => some (.PrintE x)
    | "CircuitV2HintFelts", [.g out] => some (.CircuitV2HintFelts out.toList)
    | "CircuitV2HintExts", [.g out] => some (.CircuitV2HintExts out.toList)
    | "CircuitExt2Felt", [.g out, .n x] => some (.CircuitExt2Felt (fun i => out[i.val]!) x)
    | "CircuitV2Ext2Felt", [.g out, .n x] => some (.CircuitV2Ext2Felt (fun i => out[i.val]!) x)
    | "CircuitV2PrefixSumChecks", [.n z, .n u, .g accs, .g fields, .g x1, .g x2] => some (.CircuitV2PrefixSumChecks z u accs.toList fields.toList x1.toList x2.toList)
    | "CycleTrackerV2Enter", [] => some (.CycleTrackerV2Enter)
    | "CycleTrackerV2Exit", [] => some (.CycleTrackerV2Exit)
    | "ReduceE", [.n x] => some (.ReduceE x)
    | _, _ => none
  | _ => none

def op : List Item → Option (Op Nat)
  | [.name "base", .name o, .n a, .n b, .n c, .n m] => (arith o).map (.base · a b c m)
  | [.name "ext", .name o, .n a, .n b, .n c, .n m] => (arith o).map (.ext · a b c m)
  | [.name "select", .n a, .n b, .n c, .n d, .n e, .n f, .n g] => some (.select a b c d e f g)
  | [.name "write", .n a, .g v, .n m] => some (.write a (fun i => v[i.val]!) m)
  | [.name "hint", .n a, .n m] => some (.hint a m)
  | [.name "limbs", .n x, .g out] => some (.limbs x fun i => pairs out i.val)
  | [.name "prefix", .n a, .n b, .n c, .n d, .n e, .n f, .n g, .n h] =>
    some (.prefix a b c d e f g h)
  | [.name "commit", .n i, .n a] => if h : i < 8 then some (.commit ⟨i, h⟩ a) else none
  | [.name "permute", .g input, .g out] =>
    some (.permute (fun i => input[i.val]!) fun i => pairs out i.val)
  | _ => none

def load {α : Type} (path : String) (parse : List Item → Option α) : IO (List α) := do
  let text ← IO.FS.readFile path
  let mut out : Array α := #[]
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    match parse (scan line) with
    | some x => out := out.push x
    | none => throw (IO.userError s!"cannot read {line}")
  return out.toList

def main (args : List String) : IO UInt32 := do
  let [operations, instructions] := args | throw (IO.userError "expected two files")
  let prog ← load operations ir
  let expected ← load instructions op
  match fast.compile prog with
  | none =>
    IO.eprintln "the model rejects the program"
    return 1
  | some (ops, reads) =>
    if !Proofs.Ziren.ZkmRecursionCore.sameAll ops expected then
      IO.eprintln "the model returns other instructions"
      return 1
    if reads ≥ KoalaBear.fieldSize then
      IO.eprintln "too many counted reads"
      return 1
    IO.println s!"{prog.length} {expected.length} {reads}"
    return 0
