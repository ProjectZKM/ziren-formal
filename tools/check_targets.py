"""Fail when a component's Python check is unreachable from its Make target."""
from pathlib import Path
import os
import shlex
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def commands(target):
    env = dict(os.environ)
    for key in ("MAKEFLAGS", "MFLAGS", "MAKELEVEL", "GNUMAKEFLAGS"):
        env.pop(key, None)
    plan = subprocess.check_output(["make", "-nB", target], cwd=ROOT, text=True, env=env)
    scripts = set()
    for line in plan.splitlines():
        words = shlex.split(line)
        if "python3" in words:
            scripts.add(Path(words[words.index("python3") + 1]))
    return scripts


# Upstream tools kept byte for byte. Our checks call them. They are not entry points.
VENDORED = ROOT / "Projects/Ziren/ZkmCoreMachine/ZirenDet/lean4"


def discover():
    for directory in ROOT.iterdir():
        if directory.is_dir() and not directory.name.startswith("."):
            for path in directory.rglob("*.py"):
                if path.name in {"check.py", "native.py", "upstream.py", "negative.py"} and \
                        VENDORED not in path.parents:
                    yield path.relative_to(ROOT)


if __name__ == "__main__":
    default, full = commands("check"), commands("check-all")
    registered = set(discover())
    missing = (registered | default) - full
    missing |= {p for p in registered if p.name == "check.py"} - default
    missing |= {p for p in full if not (ROOT / p).is_file()}
    if missing:
        raise SystemExit(f"Missing check entry points or files {sorted(map(str, missing))}")
    if not registered:
        raise SystemExit("No component checks found")
    print(f"PASS {len(registered)} component entry points, {len(default)} default and {len(full)} full scripts")
