"""Check the execution adapters with freshly regenerated machine relations."""
import os
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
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
    for component in PROOFS:
        path = HERE.parent / component / "check.py"
        # Each staged component owns a different module named interactions.
        sys.modules.pop("interactions", None)
        runner = runpy.run_path(str(path))
        with TemporaryDirectory(dir=ROOT / ".work") as directory:
            stage = Path(directory)
            runner["check"](stage, *([] if component == "Memory" else [False]))
            adapter(component, stage)


if __name__ == "__main__":
    main()
