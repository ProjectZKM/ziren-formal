"""Assemble the finite instruction sum and its proof by cases."""
import re

from wrappers import GROUPS, HERE, REGISTERS, STEP, WORDS, render

NAMES = {"row_successor", "instruction_shard", "run_executes"}


def assemble(rows):
    constructors, receive, send, inputs, branches = [], [], [], [], []
    for group in GROUPS:
        source = (STEP / f"{group}.lean").read_text()
        for m in re.finditer(r"^theorem (\w+)_step (.*?) :=", source, re.S | re.M):
            name, sig = m.groups()
            op = "row_" + name
            scope = re.findall(r"^open (Chips\.\S+) in$", source[:m.start()], re.M)[-1]
            stem = re.search(r"\(lookup : (\w+)_fetch w ∈ T\)", sig)[1]
            binders = sig.split("(ctx : Context p T s s') ")[1].split("(state :")[0]
            binders = binders.replace(" : W)", f" : {scope}.W)").replace(
                "hw : constraints", f"hw : {scope}.constraints")
            binders += REGISTERS.format(stem=stem)
            if "(mem :" in sig:
                binders += " " + WORDS.format(stem=stem)
            args = re.findall(r"\((\w+) :", binders.split("(regs :")[0]) + ["regs"] + (["mem"] if "(mem :" in sig else [])
            before = " ".join(args[:args.index("regs")])
            after = " ".join(args[args.index("regs"):])
            constructors.append(f"  | {op} (w : {scope}.W)")
            receive.append(f"  | .{op} w => {stem}_state_receive w")
            send.append(f"  | .{op} w => {stem}_state_send w")
            inputs.append(f"  | {op} {binders} : RowInputs T xs init s (.{op} w)")
            branches.append(f"""  | {op} {' '.join(args)} =>
      obtain ⟨t, step, result⟩ := {name}_exists pre history {before} state {after}
      exact ⟨t, step, result.1⟩""")
    shard = (HERE / "Shard.lean").read_text()
    imports, body = shard.split("\n", 1)
    lines = [
        imports, render(rows), "namespace ZirenDet.Step", "open ZirenDet Lib.Memory",
        "open ZirenDet.Bridge.Alu (Encodes)",
        "inductive InstructionRow where", *constructors,
        "def InstructionRow.receive : InstructionRow → List F", *receive,
        "def InstructionRow.send : InstructionRow → List F", *send,
        """inductive RowInputs (T : List (List F)) (xs : List (Access F (List F) ℕ))
    (init : List (Cell F (List F) ℕ)) (s : Isa.State) : InstructionRow → Prop where""",
        *inputs,
        """theorem row_successor {p : Isa.Program} {T : List (List F)} {s : Isa.State}
    {xs : List (Access F (List F) ℕ)} {init : List (Cell F (List F) ℕ)}
    {r : InstructionRow} (pre : Ready p T s) (history : Supplies xs init)
    (checks : RowInputs T xs init s r) (state : At s r.receive) :
    ∃ t, Isa.step p s = some t ∧ At t r.send := by
  cases checks with""",
        *branches, "#print axioms ZirenDet.Step.row_successor", "end ZirenDet.Step", body,
    ]
    imp, calls = (HERE / "Calls.lean").read_text().split("\n", 1)
    linux = "\n".join(line for line in (HERE / "Linux.lean").read_text().splitlines()
                      if not line.startswith(("import ", "#print ")))
    return "\n".join([imp, *lines, linux, calls])
