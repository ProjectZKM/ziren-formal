"""Regenerate the precompile row relations and audit their results.

The default run covers the 256-bit word rows. `--fields` covers the base field rows instead,
whose generated proofs take longer to compile."""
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
from fieldop import render as field_proofs, render_extension, render_product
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
INTEGER = sibling("Integer")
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
# Field chips: generated proof module, operations with a selector, words of a base field
# element, modulus, `P::WITNESS_OFFSET` and theorem prefix. A quadratic extension chip has one
# relation, for an addition and a subtraction or for a product.
BN254 = 0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47
BLS12381 = int("1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffff"
               "b9feffffffffaaab", 16)
FIELDS = {
    "Bn254FpOpAssign": ("Bn254Fp", ["add", "mul"], 8, BN254, 1 << 14, "bn254_fp"),
    "Bls12381FpOpAssign": ("Bls12381Fp", ["add", "mul"], 12, BLS12381, 1 << 15, "bls12381_fp"),
    "Bn254Fp2AddSubAssign": ("Bn254Fp2", None, 8, BN254, 1 << 14, "bn254_fp2"),
    "Bls12831Fp2AddSubAssign": ("Bls12381Fp2", None, 12, BLS12381, 1 << 15, "bls12381_fp2"),
    "Bn254Fp2MulAssign": ("Bn254Fp2Mul", "product", 8, BN254, 1 << 14, "bn254_fp2_mul"),
    "Bls12831Fp2MulAssign": ("Bls12381Fp2Mul", "product", 12, BLS12381, 1 << 15,
                             "bls12381_fp2_mul"),
}
FIELD_SHARED = ["Word256", "FieldLimbs", "FieldRange"]
FIELD_MODULES = [*FIELD_SHARED, "FieldOps", "Fp2Ops"]
PRIMES = [Path("ZirenDet/Proof/Pratt"), Path("ZirenDet/Proof/Primes")]


def cargo(stage):
    snippets = stage / "empty"
    snippets.mkdir(exist_ok=True)
    return dict(os.environ, CARGO_TARGET_DIR=str(WORK / "vm-target"),
                CARGO_PROFILE_DEV_DEBUG="0", PICUS_SNIPPET_DIR=str(snippets))


RUN = ["cargo", "run", "--locked", "--quiet", "-p", "zkm-picus"]


def extract(stage, repo, names):
    """Run the pinned extractor and return the source of each chip."""
    chips = [arg for name in names for arg in ("--chip", name)]
    subprocess.run([*RUN, "--", *chips, "--format", "lean", "--lean-out-dir", stage],
                   cwd=repo, env=cargo(stage), check=True, stdout=subprocess.DEVNULL)
    return {name: (stage / CHIPS_DIR / f"{name}.lean").read_text() for name in names}


def generate(stage, repo):
    """Extract the ALU chips the shared lemmas need and the word precompiles, then run the
    driver that prints the Syscall and Memory messages."""
    sources = extract(stage, repo, [*ALU.CHIPS, *LINKED])
    driver = repo / "crates/fv/picus/examples/precompile.rs"
    driver.parent.mkdir(exist_ok=True)
    shutil.copyfile(HERE / "src/driver.rs", driver)
    messages = subprocess.check_output([*RUN, "--example", "precompile", "--", *LINKED],
                                       cwd=repo, env=cargo(stage), text=True)
    return sources, messages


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


def theorems(texts):
    """Every public theorem of the given modules is audited."""
    names = []
    for module, text in texts.items():
        require("set_option autoImplicit false" in text or module == "Extraction",
                f"{module} must disable auto-bound implicits")
        require(not re.search(r"\b(sorry|admit|axiom|opaque|native_decide|unsafe)\b", text),
                f"Unexpected declaration in {module}")
        names += re.findall(r"^theorem ([\w.]+)", text, re.M)
    require(len(names) == len(set(names)), "Repeated theorem name")
    return names


def claims():
    names = theorems({module: (HERE / f"{module}.lean").read_text() for module in MODULES})
    for op in RESULTS:
        require({f"u256_{op}", f"u256_{op}_bus"} <= set(names), f"Missing theorem of {op}")
    return {f"ZirenDet.Bridge.Precompile.{name}" for name in names}


def field_relation(name, text):
    """The raw declarations of a field chip. Its rows are wider than a Lean structure."""
    body = FORMS.strip(text)
    require(not re.search(r"\b(theorem|opaque|axiom|sorry|picus_\w+)\b", body),
            f"Unexpected declaration in {name}")
    return INTEGER.narrow(body)


def field_proof(name, text):
    """The generated proof modules of one chip. The last one imports the others."""
    module, operations, size, prime, offset, label = FIELDS[name]
    if operations == "product":
        return render_product(text, name, size, prime, offset, label, module)
    if operations:
        return {module: field_proofs(text, name, operations, size, prime, offset, label)}
    return {module: render_extension(text, name, size, prime, offset, label)}


def check_fields(stage, workers):
    """Generate and audit the proofs of the field operation rows."""
    repo = ALU.unpack(stage)
    sources = extract(stage, repo, [*ALU.CHIPS, *FIELDS])
    for name, text in sources.items():
        digest = ALU.CHIPS[name][0] if name in ALU.CHIPS else INVENTORY[name]["sha256"]
        actual = sha256(text.encode()).hexdigest()
        require(actual == digest, f"Review the new {name} output, SHA256 {actual}")
    parts = {name: field_proof(name, sources[name]) for name in FIELDS}
    proofs = {module: text for modules in parts.values() for module, text in modules.items()}
    texts = {module: (HERE / f"{module}.lean").read_text() for module in FIELD_MODULES[1:]}
    names = theorems(texts | proofs)
    results = [label if operations == "product" else f"{label}_{operation}"
               for _, operations, _, _, _, label in FIELDS.values()
               for operation in ([None] if operations == "product" else
                                 operations or ["add", "sub"])]
    require(set(results) <= set(names), "Missing field theorem")
    count = len(results)
    expected = {f"ZirenDet.Bridge.Precompile.{name}" for name in names}
    print(f"PASS AIR digests of {len(FIELDS)} field chips and the structure of their relations",
          flush=True)
    env = ALU.prepare(stage, ALU.relations(sources))
    upstream = ALU.zirendet()
    for path in PRIMES:
        (stage / path).parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(upstream / f"{path}.lean", stage / f"{path}.lean")
    for name in FIELDS:
        (stage / CHIPS_DIR / f"{name}.lean").write_text(field_relation(name, sources[name]))
    (stage / PROOFS).mkdir(parents=True)
    for module in [*FIELD_MODULES, "FieldAudit"]:
        shutil.copyfile(HERE / f"{module}.lean", stage / PROOFS / f"{module}.lean")
    for module, text in proofs.items():
        (stage / PROOFS / f"{module}.lean").write_text(text)
    ALU.compile(stage, env, [*ALU.BASE, ALU.PROOFS / "Word",
                             *(PROOFS / name for name in FIELD_SHARED)])

    def primes():
        for path in PRIMES:
            lean(stage, env, path)

    # The relations, then the modules without generated imports, then the ones that import them.
    last = [FIELDS[name][0] for name, modules in parts.items() if len(modules) > 1]
    with ThreadPoolExecutor(workers) as pool:
        jobs = [pool.submit(primes), *(pool.submit(lean, stage, env, CHIPS_DIR / name)
                                       for name in FIELDS)]
        for group in ([module for module in proofs if module not in last], last):
            for job in jobs:
                job.result()
            jobs = [pool.submit(lean, stage, env, PROOFS / module) for module in group]
        for job in jobs:
            job.result()
    lean(stage, env, PROOFS / "FieldOps")
    lean(stage, env, PROOFS / "Fp2Ops")
    audit(stage, env, PROOFS / "FieldAudit.lean", expected)
    print(f"PASS {count} field operations on {len(FIELDS)} chips, {len(expected)} theorems")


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
    parser.add_argument("--fields", action="store_true", help="check the field rows instead")
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)

    def run(stage):
        if args.fields:
            check_fields(stage, args.workers)
        else:
            check(stage, args.workers, args.write)

    if args.stage:
        shutil.rmtree(args.stage, ignore_errors=True)
        args.stage.mkdir(parents=True)
        run(args.stage.resolve())
    else:
        with TemporaryDirectory(dir=WORK) as directory:
            run(Path(directory))
