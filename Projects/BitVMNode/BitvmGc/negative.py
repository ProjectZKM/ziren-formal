"""Check that changes in the extracted values invalidate the intended theorems."""
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from source import ROOT, WORK


COMPONENT = Path(__file__).resolve().parent.relative_to(ROOT)


def compiled(stage, component):
    """The staged directory shadows the build, so provide the other modules there."""
    library = ROOT / ".lake/build/lib/lean"
    for olean in (library / component).rglob("*.olean"):
        target = stage / olean.relative_to(library)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(olean, target)


def reject(folder, module, before, after, proof, theorem, components=(COMPONENT,)):
    rel = components[-1] / folder
    source = (ROOT / rel / (module + ".lean")).read_text()
    if source.count(before) != 1:
        raise SystemExit(f"Ambiguous mutation in {module}")
    with TemporaryDirectory(dir=WORK) as stage:
        path = Path(stage) / rel
        for component in components:
            compiled(Path(stage), component)
        path.mkdir(parents=True, exist_ok=True)
        (path / (module + ".lean")).write_text(source.replace(before, after))
        target = rel / (proof + ".lean")
        body = (ROOT / target).read_text()
        (path / target.name).write_text(body)
        start = body.index(f"theorem {theorem} ")
        end = body.find("\ntheorem ", start)
        lo = body[:start].count("\n") + 1
        hi = body[:end].count("\n") + 1
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([stage, os.environ["LEAN_PATH"]]))
        subprocess.run(["lean", "-R", ".", "-o", rel / (module + ".olean"),
                        rel / (module + ".lean")], cwd=stage, env=env, check=True)
        result = subprocess.run(["lean", "-R", ".", target], cwd=stage, env=env,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        lines = re.findall(re.escape(target.name) + r":(\d+):\d+: error", result.stdout)
        if result.returncode == 0 or not any(lo <= int(line) <= hi for line in lines):
            raise SystemExit(f"Expected a failure in {theorem}\n{result.stdout}")
    print(f"PASS mutation rejected by {theorem}")


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    reject("Graph", "Extraction", ".take2 => [(.pegin, 0)", ".take2 => [(.pegin, 1)",
           "Proofs", "take2_inputs")
    reject("Timelocks", "Generated", "BIP68_BLOCKS_MASK : Nat := 65535",
           "BIP68_BLOCKS_MASK : Nat := 32767", "Policy", "height_mask")
