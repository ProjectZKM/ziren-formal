"""Check the execution adapters with freshly regenerated machine relations."""
import os
import shutil
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory
from contextlib import ExitStack

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))
from vm import ROOT, audit

PROOFS = {
    "Memory": ("Bus", {"ZirenDet.Bridge.Memory." + n for n in ("sent_origin", "supplies_reads")}),
    "Step": ("Operands", {"ZirenDet.Step.register_reads", "ZirenDet.Step.word_reads"}),
    "Receivers": ("Linux", {"ZirenDet.Receivers.linux_reads"}),
}


def adapter(component, stage):
    module, expected = PROOFS[component]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(stage), os.environ["LEAN_PATH"])))
    audit(stage, env, HERE / f"{module}.lean", expected)


def history():
    audit(ROOT, os.environ, "tests/Execution/History.lean",
          {"Formal.supplies_reads", "Lib.Memory.read_tuple"})


def main():
    history()
    with ExitStack() as stack:
        stages, runners = {}, {}
        for component in PROOFS:
            path = HERE.parent / component / "check.py"
            # Each staged component owns a different module named interactions.
            sys.modules.pop("interactions", None)
            runner = runners[component] = runpy.run_path(str(path))
            stage = stages[component] = Path(stack.enter_context(TemporaryDirectory(dir=ROOT / ".work")))
            runner["check"](stage, *([] if component == "Memory" else [False]))
            adapter(component, stage)
        step = stages["Step"]
        combine(step, stages["Receivers"], runners["Receivers"]["syscall"])
        successors(step, runners["Step"]["ROWS"])


def combine(step, receivers, syscall):
    """Rebuild the required receiver imports in the Step environment."""
    target = Path("Projects/Ziren/ZkmCoreMachine/Receivers/Compose")
    missing = []
    for module in syscall.closure(receivers, [target]):
        src, dest = (d / f"{module}.lean" for d in (receivers, step))
        if dest.exists():
            if src.read_bytes() != dest.read_bytes():
                raise ValueError(f"Conflicting staged sources for {module}")
        else:
            dest.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(src, dest)
        if not dest.with_suffix(".olean").exists():
            missing.append(module)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(step), os.environ["LEAN_PATH"])))
    syscall.alu.compile(step, env, missing)


def successors(stage, rows):
    from dispatch import assemble, NAMES
    path = stage / "Successors.lean"
    path.write_text(assemble(rows))
    names = {*NAMES, "successor", "unique_step", *(op + "_exists" for op in rows)}
    expected = {"ZirenDet.Step." + name for name in names}
    expected.update("ZirenDet.Receivers." + n for n in ("receiver_sound", "response", "finish_at", "mixed_shard"))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(stage), os.environ["LEAN_PATH"])))
    audit(stage, env, path, expected)


if __name__ == "__main__":
    main()
