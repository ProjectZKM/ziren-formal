"""Check that reversing children, selecting a different final digest or changing the
stated Normalize conditions loses the proof."""
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / ".work"
WORK.mkdir(exist_ok=True)


def reject(module, before, after, claim):
    path = Path("Composition/Ziren") / (module + ".lean")
    source = (ROOT / path).read_text()
    if source.count(before) != 1:
        raise SystemExit(f"Mutation no longer unique in {path}")
    start = source.index(f"theorem {claim} ")
    end = source.find("\ntheorem ", start)
    lo = source[:start].count("\n") + 1
    hi = source[:end].count("\n") + 1
    with TemporaryDirectory(dir=WORK) as stage:
        (Path(stage) / path.parent).mkdir(parents=True)
        (Path(stage) / path).write_text(source.replace(before, after))
        run = subprocess.run(["lean", "-R", ".", path], cwd=stage, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, text=True)
        lines = re.findall(re.escape(path.name) + r":(\d+):\d+: error", run.stdout)
        if run.returncode == 0 or not any(lo <= int(line) <= hi for line in lines):
            raise SystemExit(f"Expected a failure in {claim}\n{run.stdout}")
    print(f"PASS {claim} rejects the changed interface")


if __name__ == "__main__":
    reject("Segments", "Blocks part (p :: ps) (xs ++ ys)",
           "Blocks part (p :: ps) (ys ++ xs)", "fold_walk")
    reject("Root", "digest : stored out = H (outputWords (expectedMode kind) out)",
           "digest : stored out = H (reduceWords out)", "finish")
    reject("Normalize/Accepted", "x.core 175 = x.core 40 + 4", "x.core 175 = x.core 40 + 8",
           "assertions_iff")
