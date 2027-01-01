"""Regenerate the precompile row relations and audit their results."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "tools"))
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))
from messages import render
from sources import ROOT, WORK, require
from vm import audit


def sibling(name, module="check"):
    spec = importlib.util.spec_from_file_location(f"{name.lower()}_{module}",
                                                  HERE.parent / name / f"{module}.py")
    loaded = importlib.util.module_from_spec(spec)
    sys.path.insert(0, str(HERE.parent / name))
    spec.loader.exec_module(loaded)
    return loaded


ALU = sibling("Alu")
FORMS = sibling("Forms", "generate")
MACHINE = HERE.parent.relative_to(ROOT)
PROOFS = HERE.relative_to(ROOT)
CHIPS_DIR = Path("ZirenDet/Chips")
# The raw digest of every chip is the one the readable forms pin.
INVENTORY = json.loads((HERE.parent / "Forms/inventory.json").read_text())
# Chips proved on their readable form, with the number of opaque byte relations.
LINKED = {"U256AddSub": 0, "U256Bitwise": 3, "U256Compare": 0, "U256Copy": 0, "U256RevCopy": 0,
          "U256Set": 0, "U256Swap": 0}
ALU_MODULES = ["Word", "Tables", "Bitwise"]
# Proof modules in build order. The check regenerates Extraction.
MODULES = ["Word256", "Borrow256", "U256AddSub", "U256Bitwise", "U256Compare", "U256Move",
           "Extraction", "U256Bus"]
SHARED = ["Word256", "Borrow256"]
# The statements every run must find, by operation.
RESULTS = ["add", "sub", "and", "or", "xor", "not", "lt", "gt", "slt", "sgt", "eq", "iszero",
           "copy", "revcopy", "swap", "set"]


def generate(stage, repo):
    """Run the pinned extractor on the ALU chips the shared lemmas need and on the precompiles,
    then the driver that prints the Syscall and Memory messages."""
    snippets = stage / "empty"
    snippets.mkdir()
    env = dict(os.environ, CARGO_TARGET_DIR=str(WORK / "vm-target"),
               CARGO_PROFILE_DEV_DEBUG="0", PICUS_SNIPPET_DIR=str(snippets))
    names = [*ALU.CHIPS, *LINKED]
    chips = [arg for name in names for arg in ("--chip", name)]
    run = ["cargo", "run", "--locked", "--quiet", "-p", "zkm-picus"]
    subprocess.run([*run, "--", *chips, "--format", "lean", "--lean-out-dir", stage],
                   cwd=repo, env=env, check=True, stdout=subprocess.DEVNULL)
    driver = repo / "crates/fv/picus/examples/precompile.rs"
    driver.parent.mkdir(exist_ok=True)
    shutil.copyfile(HERE / "src/driver.rs", driver)
    messages = subprocess.check_output([*run, "--example", "precompile", "--", *LINKED],
                                       cwd=repo, env=env, text=True)
    return {name: (stage / CHIPS_DIR / f"{name}.lean").read_text() for name in names}, messages


def relation(name, text):
    """The raw declarations the readable form links to, with table meaning for byte helpers."""
    body = FORMS.strip(text)
    body, count = re.subn(r"(?<=^namespace byte_)(and|or|xor)\n\n" + re.escape(ALU.OPAQUE),
                          lambda m: f"{m[1]}\n\n" + ALU.TABLE.format(op=m[1]), body, flags=re.M)
    require(count == LINKED[name], f"Review the byte helpers of {name}")
    require(not re.search(r"\b(theorem|opaque|axiom|sorry|picus_\w+)\b", body),
            f"Unexpected declaration in {name}")
    return body.replace("import ZirenDet.Spec.Field\n",
                        f"import ZirenDet.Spec.Field\nimport {'.'.join(MACHINE.parts)}"
                        ".Lookup.Proofs\n", 1)


def prepare(stage, sources):
    """Stage the relations, both forms of every chip, the shared modules and the proofs."""
    env = ALU.prepare(stage, ALU.relations(sources))
    copied = [MACHINE / "Forms/Word"]
    for name in LINKED:
        (stage / CHIPS_DIR / f"{name}.lean").write_text(relation(name, sources[name]))
        copied += [MACHINE / "Forms" / kind / name for kind in ("Constraints", "Link")]
    copied += [PROOFS / name for name in [*MODULES, "Audit"]]
    for path in copied:
        (stage / path).parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(ROOT / f"{path}.lean", stage / f"{path}.lean")
    return env


def lean(stage, env, module):
    print(f"Building {module}", flush=True)
    subprocess.run(["lean", "-o", f"{module}.olean", f"{module}.lean"],
                   cwd=stage, env=env, check=True)


def compile(stage, env, workers):
    """Build the shared base, then each chip with its forms, then the proofs."""
    ALU.compile(stage, env, [*ALU.BASE, *(ALU.PROOFS / name for name in ALU_MODULES),
                             MACHINE / "Forms/Word", *(PROOFS / name for name in SHARED)])

    def chip(name):
        for module in (CHIPS_DIR / name, MACHINE / "Forms/Constraints" / name,
                       MACHINE / "Forms/Link" / name):
            lean(stage, env, module)

    def proof(name):
        lean(stage, env, PROOFS / name)

    rest = [name for name in MODULES if name not in SHARED]
    with ThreadPoolExecutor(workers) as pool:
        list(pool.map(chip, LINKED))
        list(pool.map(proof, rest[:-2]))
    for name in rest[-2:]:
        proof(name)


def claims():
    """Every public theorem of the component is audited."""
    names = []
    for module in MODULES:
        text = (HERE / f"{module}.lean").read_text()
        require("set_option autoImplicit false" in text or module == "Extraction",
                f"{module} must disable auto-bound implicits")
        require(not re.search(r"\b(sorry|admit|axiom|opaque|native_decide|unsafe)\b", text),
                f"Unexpected declaration in {module}")
        names += re.findall(r"^theorem ([\w.]+)", text, re.M)
    require(len(names) == len(set(names)), "Repeated theorem name")
    for op in RESULTS:
        require({f"u256_{op}", f"u256_{op}_bus"} <= set(names), f"Missing theorem of {op}")
    return {f"ZirenDet.Bridge.Precompile.{name}" for name in names}


def check(stage, workers, write):
    repo = ALU.unpack(stage)
    sources, messages = generate(stage, repo)
    for name, text in sources.items():
        digest = ALU.CHIPS[name][0] if name in ALU.CHIPS else INVENTORY[name]["sha256"]
        actual = sha256(text.encode()).hexdigest()
        require(actual == digest, f"Review the new {name} output, SHA256 {actual}")
    table = ALU.project(HERE.parent / "Lookup", "lookup", repo)
    require(table == (HERE.parent / "Lookup/Extraction.lean").read_text(),
            "Unexpected lookup projection. Review it with Lookup/check.py --write.")
    text = render(messages, {name: sources[name] for name in LINKED})
    path = HERE / "Extraction.lean"
    if write:
        path.write_text(text)
    require(path.read_text() == text, "Unexpected Extraction. Review it with --write.")
    expected = claims()
    print(f"PASS AIR digests of {len(LINKED)} chips, the byte table and the Syscall and "
          "Memory messages", flush=True)
    env = prepare(stage, sources)
    compile(stage, env, workers)
    audit(stage, env, PROOFS / "Audit.lean", expected)
    print(f"PASS {len(RESULTS)} precompile operations on {len(LINKED)} chips, "
          f"{len(expected)} theorems")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=4, help="parallel Lean processes")
    parser.add_argument("--stage", type=Path, help="keep the staged tree in this directory")
    parser.add_argument("--write", action="store_true", help="refresh the generated module")
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    if args.stage:
        shutil.rmtree(args.stage, ignore_errors=True)
        args.stage.mkdir(parents=True)
        check(args.stage.resolve(), args.workers, args.write)
    else:
        with TemporaryDirectory(dir=WORK) as directory:
            check(Path(directory), args.workers, args.write)
