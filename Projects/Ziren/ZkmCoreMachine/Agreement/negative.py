"""Require Lean to reject changes of either export, of the hints and of the messages.

Each change keeps the reasons that were found for the original files. The search of reasons.py
would not find any for most of them, so this tests the kernel check alone."""
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from agreement import (CHIPS, HERE, MACHINE, SHARED, ROOT, WORK, agreement_text, alu, extract, lean,
                       plan, prepare, relation, require, writer)

RAW, EXPORT, HINTS, MESSAGES = "relation", "export", "hints", "messages"
# Chip, changed file, original text, replacement and the theorem that must fail.
CHANGES = [
    # The Picus relation states more than the exported chip gives.
    ("AddSub", RAW, "(w.v8 * (65536 : F))", "(w.v8 * (65535 : F))", "AddSub_is_add.checked"),
    ("AddSub", RAW, "(w.v7).val ≤ 65535", "(w.v7).val ≤ 65534", "AddSub_is_add.checked"),
    ("AddSub", RAW, "  (w.v12 * w.v17) = 0 ∧\n", "  w.v17 = 0 ∧\n", "AddSub_is_add.checked"),
    ("Bitwise", RAW, "byte_and.rel [(w.v23 * w.v2), (w.v28 * w.v2)]",
     "byte_and.rel [w.v23, w.v28]", "Bitwise_is_and.checked"),
    ("LoadWord", RAW, "(35 : F)", "(36 : F)", "LoadWord_is_ll.checked"),
    ("AddSub", RAW, "[w.v0, w.v9, w.v10, w.v11,", "[w.v0, w.v9, w.v11, w.v10,",
     "AddSub_is_add.inputs_link"),
    # The exported chip gives less, or another lookup.
    ("AddSub", EXPORT, "7e8100010000", "7e8100020000", "AddSub_is_add.checked"),
    ("AddSub", EXPORT, "⟨8, []⟩, ⟨0, [(2, 7, 1)]⟩", "⟨8, []⟩, ⟨0, [(2, 6, 1)]⟩", "AddSub_is_add.checked"),
    ("AddSub", EXPORT, "⟨10, []⟩, ⟨0, [(2, 8, 1)]⟩, ⟨0, []⟩, ⟨10, []⟩",
     "⟨10, []⟩, ⟨0, [(2, 8, 1)]⟩, ⟨0, []⟩, ⟨11, []⟩", "AddSub_is_add.checked"),
    ("Bitwise", EXPORT, "false, 4, ⟨0, [(2, 2, 1)]⟩", "false, 4, ⟨0, [(2, 2, 2)]⟩",
     "Bitwise_is_and.checked"),
    ("LoadWord", EXPORT, "true, false, 1,", "true, true, 1,", "LoadWord_is_ll.checked"),
    # Forged hints.
    ("AddSub", HINTS, "List Reason := [(.root 3)", "List Reason := [.identity", "AddSub_is_add.checked"),
    ("AddSub", HINTS, "List Reason := [(.root 3)", "List Reason := [.defined", "AddSub_is_add.checked"),
    ("AddSub", HINTS, "(.memory ", "(.result ", "AddSub_is_add.checked"),
    ("AddSub", HINTS, "env := [(4, 1), (5, 0)]", "env := [(4, 0), (5, 1)]", "AddSub_is_add.checked"),
    ("Bitwise", HINTS, "((.flag 4 0), (.num 1))", "((.flag 4 1), (.num 1))", "Bitwise_is_and.checked"),
    ("Bitwise", HINTS, "zeros := [⟨(.var 2)", "zeros := [⟨(.var 13)", "quiet_checked"),
    ("Bitwise", HINTS, "allowed := [quiet_hints.env,\n      Bitwise_is_and.relation.env,",
     "allowed := [quiet_hints.env,", "cases_checked"),
    # A message of the row theorems names another column.
    ("AddSub", MESSAGES, "[w.v0, 0, w.v9, w.v10,", "[w.v0, 0, w.v9, w.v11,", "AddSub_is_add_fetch_link"),
    ("AddSub", MESSAGES, "[w.v6, w.v26, w.v10,", "[w.v6, w.v21, w.v10,",
     "AddSub_is_add_memory_sends_link"),
]
STEP = MACHINE / "Step/Extraction"


def messages(text, chip):
    """The definitions of the step theorems on one chip."""
    head = f"import ZirenDet.Chips.{chip}\n\nnamespace ZirenDet.Step\nopen ZirenDet\n"
    found = re.findall(rf"^def {chip}_\w+ \(w : .*?(?=^/-- |^end )", text, re.M | re.S)
    require(found, f"No messages of {chip}")
    return head + "\n" + "".join(found) + "\nend ZirenDet.Step\n"


def edit(text, old, new, what):
    require(old in text, f"Update the change of {what}: {old!r} is gone")
    return text.replace(old, new, 1)


def files(name, found, sources, chips, change=(None,) * 3):
    """The modules of a chip in build order, with one change."""
    kind, old, new = change
    target, chip, folder, rows = found[name]
    step = (ROOT / f"{STEP}.lean").read_text()
    text, _ = agreement_text(name, found)
    plans = {(x.chip, x.name): (target, name, p) for x, p in rows}
    out = {CHIPS / name: relation(name, sources[name]),
           Path(f"Exported/{name}"): writer.exported(target, folder, chip),
           Path(f"Agreement/{name}"): text,
           STEP: messages(step, name),
           Path("Agreement/StepExtraction"): writer.messages(
               ".".join(STEP.parts), messages(step, name), plans, chips)[0]}
    changed = {RAW: CHIPS / name, EXPORT: Path(f"Exported/{name}"), HINTS: Path(f"Agreement/{name}"),
               MESSAGES: STEP}.get(kind)
    if changed:
        out[changed] = edit(out[changed], old, new, name)
    return out


def rejected(stage, env, modules, theorem):
    """Compile in order. In the first module that fails, the kernel must reject the theorem."""
    for module, text in modules.items():
        (stage / module).parent.mkdir(parents=True, exist_ok=True)
        (stage / f"{module}.lean").write_text(text)
        result = subprocess.run(["lean", "-o", f"{module}.olean", f"{module}.lean"], cwd=stage, env=env,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            failed = re.findall(r"error: \(kernel\) declaration type mismatch, '([^']*)'", result.stdout)
            require(any(theorem in x for x in failed),
                    f"Expected the kernel to reject {theorem}\n{result.stdout[:2000]}")
            return
    raise SystemExit(f"Lean accepts a change that {theorem} must reject")


def main():
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        stage = Path(directory)
        sources, lookups, core = extract(stage, alu.unpack(stage))
        chips, found = plan(sources, lookups, core)
        env = prepare(stage)
        for name in ("ZirenDet/Spec/Field", "ZirenDet/Basic", *(MACHINE / x for x in SHARED)):
            lean(stage, env, name, 14000)
        shutil.rmtree(stage / STEP.parent, ignore_errors=True)
        for name in sorted({x[0] for x in CHANGES}):
            for module, text in files(name, found, sources, chips).items():
                (stage / module).parent.mkdir(parents=True, exist_ok=True)
                (stage / f"{module}.lean").write_text(text)
                lean(stage, env, module, 14000)
            for chip, kind, old, new, theorem in CHANGES:
                if chip == name:
                    rejected(stage, env, files(name, found, sources, chips, (kind, old, new)), theorem)
                    print(f"PASS {theorem} rejects the {kind} with {new.strip()[:60]!r}", flush=True)
    print(f"PASS {len(CHANGES)} changes of {HERE.name} are rejected")


if __name__ == "__main__":
    main()
