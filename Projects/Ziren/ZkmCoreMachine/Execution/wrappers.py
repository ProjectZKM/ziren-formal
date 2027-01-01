"""Specialize the audited Step statements in its temporary Lean environment."""
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
STEP = HERE.parent / "Step"
GROUPS = ("Rows", "MemoryRows", "Branch", "Jump", "AluRows")
IMPORTS = "".join(f"import Projects.Ziren.ZkmCoreMachine.Step.{m}\n" for m in GROUPS)
HEADER = """
namespace ZirenDet.Step
open ZirenDet Lib.Memory
open ZirenDet.Bridge.Alu (Encodes)
variable {p : Isa.Program} {T : List (List F)} {s : Isa.State}
  {xs : List (Access F (List F) ℕ)} {init : List (Cell F (List F) ℕ)}
"""
REGISTERS = """(regs : ∀ m ∈ {stem}_memory_sends w, m.1 = 1 →
      Origin xs init busTime m.2 (fun a v =>
        ∀ n : ℕ, n < 34 → a = (n : F) → Encodes v (register s n)))"""
WORDS = """(mem : ∀ m ∈ {stem}_memory_sends w, m.1 = 1 →
      Origin xs init busTime m.2 (fun a v =>
        ∀ A : Isa.W, A.toNat % 4 = 0 → 35 < A.toNat → A.toNat < 2130706432 →
          a = (A.toNat : F) → Encodes v (s.mem.readWord A)))"""


def wrapper(op, scope, sig):
    # Only reuse the actual postcondition and pre-state side conditions.
    prefix, post = sig.split(") :\n    ", 1)
    prefix = prefix.split("(ctx : Context p T s s') ")[1].split("(regs :")[0]
    if "s'" in prefix or "Isa.step" in sig or "Context" in prefix:
        raise ValueError(f"unexpected predecessor premise for {op}")
    stem = re.search(r"\(lookup : (\w+)_fetch w ∈ T\)", prefix)[1]
    extra = "".join(f"{n} " for n in ("seq", "region") if f"({n} :" in prefix)
    mem = "(mem :" in sig
    args = REGISTERS.format(stem=stem)
    proof = "(fun m hm => register_reads history (regs m hm))"
    if mem:
        args += "\n    " + WORDS.format(stem=stem)
        proof += "\n      (fun m hm => word_reads history (mem m hm))"
    return f"""
open {scope} in
theorem {op}_exists (pre : Ready p T s) (history : Supplies xs init)
    {prefix}{args} :
    ∃ s', Isa.step p s = some s' ∧
      {post} := by
  obtain ⟨t, ctx⟩ := successor pre lookup state rfl (by
    simp only [{stem}_fetch, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some]
    decide)
  exact ⟨t, ctx.step, {op}_step ctx {extra}w hw lookup state
      {proof}⟩
#print axioms ZirenDet.Step.{op}_exists
"""


def render(rows):
    pieces = [IMPORTS]
    for name in ("Operands", "Successor"):
        body = (HERE / f"{name}.lean").read_text()
        pieces.insert(0, "".join(line + "\n" for line in body.splitlines() if line.startswith("import ")))
        pieces.append("\n".join(line for line in body.splitlines()
                                if not line.startswith(("import ", "#print "))) + "\n")
    pieces.extend([HEADER, "#print axioms ZirenDet.Step.successor\n#print axioms ZirenDet.Step.unique_step\n"])
    names = []
    for group in GROUPS:
        text = (STEP / f"{group}.lean").read_text()
        for m in re.finditer(r"^theorem (\w+)_step (.*?) :=", text, re.S | re.M):
            scope = re.findall(r"^open (Chips\.\S+) in$", text[:m.start()], re.M)[-1]
            names.append(m[1])
            pieces.append(wrapper(m[1], scope, m[2]))
    if sorted(names) != sorted(rows) or len(set(rows)) != 63:
        raise ValueError("unexpected instruction inventory")
    return "".join(pieces) + "end ZirenDet.Step\n"
