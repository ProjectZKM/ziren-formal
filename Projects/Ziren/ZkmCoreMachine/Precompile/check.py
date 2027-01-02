"""Regenerate the precompile row relations and audit their results.

The default run covers the 256-bit word rows. `--fields` covers the base field rows instead,
whose generated proofs take longer to compile. `--curves` covers the 256-bit products and the
curve rows. `--tower` covers all field tower rows on their messages, and
`--shifts` the 256-bit shifts."""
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
import curves
import shifts
import tower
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
FIELD_MODULES = [*FIELD_SHARED, "FieldModuli", "FieldOps", "Fp2Ops"]
# Product and curve rows: the messages of each group of chips are committed and regenerated. Each
# generated row module belongs to one chip.
CURVE_MESSAGES = {
    "UintMessages": ["Uint256MulMod", "U256XU2048Mul"],
    "WeierstrassMessages": [*(f"{curve}{kind}Assign" for curve in curves.CURVES
                              for kind in ("Add", "Double")),
                            *(f"{curve}Decompress" for curve in curves.COMPRESSED)],
    "EdwardsMessages": ["EdAddAssign", "EdDecompress"],
}
CURVE_CHIPS = [name for names in CURVE_MESSAGES.values() for name in names]
CURVE_SHARED = ["RowCheck", "RowData", "CurveRow", "CurveFormula"]
# The statements on the messages and the generated modules each of them imports.
CURVE_RESULTS = {
    "Uint256Bus": ["Uint256Row", "Uint2048Row"],
    "WeierstrassBus": [*(f"{curve}{kind}Row" for curve in curves.CURVES
                         for kind in ("Double", "Add")),
                       *(f"{curve}DecompressRow" for curve in curves.COMPRESSED)],
    "EdwardsBus": ["EdAddRow", "EdDecompressRow"],
}
CURVE_CLAIMS = ["uint256_mulmod", "u256x2048_mul", "ed_add", "ed_decompress",
                *(f"{curve.lower()}_{kind}" for curve in curves.CURVES
                  for kind in ("add", "double")),
                *(f"{curve.lower()}_decompress" for curve in curves.COMPRESSED)]
# Field tower rows on their messages. The extractor writes no relation for the unmarked
# subtraction flag of a base field chip. src/subtraction.rs extracts it, with this digest.
TOWER_SUBTRACTION = {
    "Bn254FpOpAssign": "baeb35164ad879dec5208382cb88bf868b254c8e4145e04778c0ff130dbfdf7f",
    "Bls12381FpOpAssign": "69c0a91948b8b35583f64d6d31652d2f9df9b43bb69c9c4e77be6d1a76c00fe0",
}
TOWER_SHARED = ["RowCheck", "RowData", "CurveRow", "FieldModuli", "TowerRow"]
TOWER_CLAIMS = [f"{field.lower()}_{name}" for field in tower.FIELDS for name in (
    "fp_add_bus", "fp_sub_bus", "fp_sub_operands", "fp_mul_bus", "fp2_add_bus", "fp2_sub_bus",
    "fp2_sub_operands", "fp2_mul_bus",
    *(f"{row}_{kind}" for row in ("fp_add", "fp_sub", "fp_mul", "fp2_add_sub", "fp2_mul")
      for kind in ("slots", "deterministic")))]
# The 256-bit shift rows, whose relations are too wide for a readable form.
SHIFT_SHARED = ["RowCheck", "RowData", "CurveRow", "ShiftDigits", "ShiftCheck"]
SHIFT_CLAIMS = ["u256_shl_bus", "u256_shr_bus", "u256_sar_bus", "u256_shift_slots"]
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


def bus_messages(stage, repo, names):
    """Run the driver that prints the Syscall and Memory messages of the chips."""
    driver = repo / "crates/fv/picus/examples/precompile.rs"
    driver.parent.mkdir(exist_ok=True)
    shutil.copyfile(HERE / "src/driver.rs", driver)
    return subprocess.check_output([*RUN, "--example", "precompile", "--", *names],
                                   cwd=repo, env=cargo(stage), text=True)


def generate(stage, repo):
    """Extract the ALU chips the shared lemmas need and the word precompiles with their
    messages."""
    sources = extract(stage, repo, [*ALU.CHIPS, *LINKED])
    return sources, bus_messages(stage, repo, LINKED)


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
                             *(PROOFS / name for name in [*FIELD_SHARED, "FieldModuli"])])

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


def row_relation(name, text):
    """The raw declarations of a product or curve chip. The row is a function from column
    numbers to the field instead of a structure with thousands of fields, and `w.vN` is its
    value at `N`. The constraints are unchanged."""
    body = FORMS.strip(text)
    require(not re.search(r"\b(theorem|opaque|axiom|sorry|picus_\w+)\b", body),
            f"Unexpected declaration in {name}")
    field = r"(?:  /-- `[^`]*` -/\n)?  v\d+ : F\n"

    def columns(match):
        numbers = re.findall(r"^  v(\d+) : F$", match[2], re.M)
        return (f"{match[1]}  /-- The value of every column. -/\n  row : ℕ → F\n\n" +
                "".join(f"abbrev W.v{n} (w : W) : F := w.row {n}\n" for n in numbers))

    body, count = re.subn(rf"(structure W where\n)((?:{field})+)", columns, body)
    require(count == body.count("\nstructure W where\n") >= 1,
            f"Unexpected row structure in {name}")
    return body


def curve_messages(messages, sources):
    """The message module of each group of chips."""
    lines = messages.splitlines()
    numbers = [line for line in lines if line.startswith("ID ")]
    out = {}
    for module, names in CURVE_MESSAGES.items():
        own = [line for line in lines if line.startswith("BUS ") and line.split()[1] in names]
        out[module] = render("\n".join(numbers + own), {name: sources[name] for name in names})
    return out


def declared(texts):
    """The full name of every public theorem of the given modules."""
    names = []
    theorems(texts)
    for text in texts.values():
        scopes = []
        for line in text.splitlines():
            if found := re.match(r"namespace ([\w.]+)$", line):
                scopes.append(found[1])
            elif scopes and line == f"end {scopes[-1]}":
                scopes.pop()
            elif found := re.match(r"theorem ([^\s:({\[]+)", line):
                names.append(".".join([*scopes, found[1]]))
    return set(names)


def curve_base(stage):
    """Stage the modules that no extracted curve relation enters, and the prime proofs."""
    upstream = ALU.zirendet()
    for path in PRIMES:
        (stage / path).parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(upstream / f"{path}.lean", stage / f"{path}.lean")
    (stage / PROOFS).mkdir(parents=True)
    for module in [*FIELD_SHARED, *CURVE_SHARED, *CURVE_MESSAGES, *CURVE_RESULTS, "CurveAudit"]:
        shutil.copyfile(HERE / f"{module}.lean", stage / PROOFS / f"{module}.lean")


def compile_curves(stage, env, workers, rows):
    """Build the shared modules, the relations, the messages, the rows and the statements."""
    ALU.compile(stage, env, [*ALU.BASE, ALU.PROOFS / "Word",
                             *(PROOFS / name for name in [*FIELD_SHARED, *CURVE_SHARED])])

    def batch(modules):
        with ThreadPoolExecutor(workers) as pool:
            list(pool.map(lambda module: lean(stage, env, module), modules))

    with ThreadPoolExecutor(1) as side:
        primes = side.submit(lambda: [lean(stage, env, path) for path in PRIMES])
        batch([CHIPS_DIR / name for name in CURVE_CHIPS])
        batch([PROOFS / name for name in CURVE_MESSAGES])
        # The BLS12-381 rows take longest, so they start first.
        batch([PROOFS / name for name in sorted(rows, key=lambda name: "Bls" not in name)])
        primes.result()
    batch([PROOFS / name for name in CURVE_RESULTS])


def check_curves(stage, workers, write):
    """Generate and audit the proofs of the 256-bit product and curve rows."""
    repo = ALU.unpack(stage)
    sources = extract(stage, repo, [*ALU.CHIPS, *CURVE_CHIPS])
    for name, text in sources.items():
        digest = ALU.CHIPS[name][0] if name in ALU.CHIPS else INVENTORY[name]["sha256"]
        actual = sha256(text.encode()).hexdigest()
        require(actual == digest, f"Review the new {name} output, SHA256 {actual}")
    for module, text in curve_messages(bus_messages(stage, repo, CURVE_CHIPS), sources).items():
        path = HERE / f"{module}.lean"
        if write:
            path.write_text(text)
        require(path.read_text() == text, f"Unexpected {module}. Review it with --curves --write.")
    rows = curves.modules(sources)
    require(set(rows) == {name for names in CURVE_RESULTS.values() for name in names},
            "Unexpected row modules")
    expected = declared({name: (HERE / f"{name}.lean").read_text()
                         for name in [*CURVE_SHARED, *CURVE_RESULTS]})
    for claim in CURVE_CLAIMS:
        require({f"ZirenDet.Bridge.Precompile.{claim}_{kind}" for kind in ("bus", "slots")} <=
                expected, f"Missing theorem of {claim}")
    print(f"PASS AIR digests and messages of {len(CURVE_CHIPS)} product and curve chips, and "
          "certificates for their operations", flush=True)
    env = ALU.prepare(stage, ALU.relations(sources))
    curve_base(stage)
    for name in CURVE_CHIPS:
        (stage / CHIPS_DIR / f"{name}.lean").write_text(row_relation(name, sources[name]))
    for module, text in rows.items():
        require(not re.search(r"\b(sorry|admit|axiom|opaque|native_decide|unsafe)\b", text),
                f"Unexpected declaration in {module}")
        (stage / PROOFS / f"{module}.lean").write_text(text)
    compile_curves(stage, env, workers, rows)
    audit(stage, env, PROOFS / "CurveAudit.lean", expected)
    print(f"PASS {len(CURVE_CLAIMS)} product and curve operations, {len(expected)} theorems")


def subtractions(stage, repo):
    """The relations of the base field chips under the subtraction flag."""
    driver = repo / "crates/fv/picus/examples/subtraction.rs"
    driver.parent.mkdir(exist_ok=True)
    shutil.copyfile(HERE / "src/subtraction.rs", driver)
    out = stage / "subtraction"
    out.mkdir()
    subprocess.run([*RUN, "--example", "subtraction", "--", out, *tower.SUBTRACTION], cwd=repo,
                   env=cargo(stage), check=True)
    return {name: (out / CHIPS_DIR / f"{name}.lean").read_text() for name in tower.SUBTRACTION}


def tower_messages(messages, sources, subtraction):
    """The message module of the field tower chips."""
    both = {name: sources[name] + subtraction.get(name, "") for name in tower.CHIPS}
    return render(messages, both, [f"{name}Sub" for name in subtraction])


def prepare_tower(stage, sources, subtraction, rows):
    """Stage the relations, the shared modules, the messages, the rows and the statements."""
    env = ALU.prepare(stage, ALU.relations(sources))
    for name in tower.CHIPS:
        (stage / CHIPS_DIR / f"{name}.lean").write_text(row_relation(name, sources[name]))
    for name, text in subtraction.items():
        (stage / CHIPS_DIR / f"{name}Sub.lean").write_text(row_relation(name, text))
    (stage / PROOFS).mkdir(parents=True, exist_ok=True)
    for module in [*FIELD_SHARED, *TOWER_SHARED, "TowerMessages", "TowerBus", "TowerAudit"]:
        shutil.copyfile(HERE / f"{module}.lean", stage / PROOFS / f"{module}.lean")
    for module, text in rows.items():
        require(not re.search(r"\b(sorry|admit|axiom|opaque|native_decide|unsafe)\b", text),
                f"Unexpected declaration in {module}")
        (stage / PROOFS / f"{module}.lean").write_text(text)
    return env


def compile_tower(stage, env, workers, rows):
    """Build the shared modules, the relations, the messages, the rows and the statements."""
    ALU.compile(stage, env, [*ALU.BASE, ALU.PROOFS / "Word",
                             *(PROOFS / name for name in [*FIELD_SHARED, *TOWER_SHARED])])
    for batch in ([CHIPS_DIR / name for name in
                   [*tower.CHIPS, *(f"{name}Sub" for name in tower.SUBTRACTION)]],
                  [PROOFS / "TowerMessages"], [PROOFS / name for name in rows],
                  [PROOFS / "TowerBus"]):
        with ThreadPoolExecutor(workers) as pool:
            list(pool.map(lambda module: lean(stage, env, module), batch))


def check_tower(stage, workers, write):
    """Generate and audit the proofs of the field tower rows on their messages."""
    repo = ALU.unpack(stage)
    sources = extract(stage, repo, [*ALU.CHIPS, *tower.CHIPS])
    subtraction = subtractions(stage, repo)
    for name, text in sources.items():
        digest = ALU.CHIPS[name][0] if name in ALU.CHIPS else INVENTORY[name]["sha256"]
        actual = sha256(text.encode()).hexdigest()
        require(actual == digest, f"Review the new {name} output, SHA256 {actual}")
    for name, text in subtraction.items():
        actual = sha256(text.encode()).hexdigest()
        require(actual == TOWER_SUBTRACTION[name],
                f"Review the new subtraction relation of {name}, SHA256 {actual}")
    text = tower_messages(bus_messages(stage, repo, tower.CHIPS), sources, subtraction)
    path = HERE / "TowerMessages.lean"
    if write:
        path.write_text(text)
    require(path.read_text() == text, "Unexpected TowerMessages. Review it with --tower --write.")
    rows = tower.modules(sources, subtraction)
    expected = declared({name: (HERE / f"{name}.lean").read_text()
                         for name in [*TOWER_SHARED, "TowerBus"]})
    for claim in TOWER_CLAIMS:
        require(f"ZirenDet.Bridge.Precompile.{claim}" in expected, f"Missing theorem {claim}")
    print(f"PASS AIR digests and messages of {len(tower.CHIPS)} field tower chips, and "
          "certificates for their operations", flush=True)
    env = prepare_tower(stage, sources, subtraction, rows)
    compile_tower(stage, env, workers, rows)
    audit(stage, env, PROOFS / "TowerAudit.lean", expected)
    print(f"PASS {len(rows)} field tower rows, {len(expected)} theorems")


def prepare_shifts(stage, sources, rows):
    """Stage the relations, the shared modules, the messages, the rows and the statements."""
    env = ALU.prepare(stage, ALU.relations(sources))
    for name in shifts.CHIPS:
        (stage / CHIPS_DIR / f"{name}.lean").write_text(row_relation(name, sources[name]))
    (stage / PROOFS).mkdir(parents=True, exist_ok=True)
    for module in [*FIELD_SHARED, *SHIFT_SHARED, "ShiftMessages", "ShiftBus", "ShiftAudit"]:
        shutil.copyfile(HERE / f"{module}.lean", stage / PROOFS / f"{module}.lean")
    for module, text in rows.items():
        require(not re.search(r"\b(sorry|admit|axiom|opaque|native_decide|unsafe)\b", text),
                f"Unexpected declaration in {module}")
        (stage / PROOFS / f"{module}.lean").write_text(text)
    return env


def compile_shifts(stage, env, rows):
    """Build the shared modules, the relations, the messages, the rows and the statements."""
    ALU.compile(stage, env, [*ALU.BASE, ALU.PROOFS / "Word",
                             *(PROOFS / name for name in [*FIELD_SHARED, *SHIFT_SHARED]),
                             *(CHIPS_DIR / name for name in shifts.CHIPS),
                             *(PROOFS / name for name in ["ShiftMessages", *rows, "ShiftBus"])])


def check_shifts(stage, write):
    """Generate and audit the proofs of the 256-bit shift rows."""
    repo = ALU.unpack(stage)
    sources = extract(stage, repo, [*ALU.CHIPS, *shifts.CHIPS])
    for name, text in sources.items():
        digest = ALU.CHIPS[name][0] if name in ALU.CHIPS else INVENTORY[name]["sha256"]
        actual = sha256(text.encode()).hexdigest()
        require(actual == digest, f"Review the new {name} output, SHA256 {actual}")
    text = render(bus_messages(stage, repo, shifts.CHIPS),
                  {name: sources[name] for name in shifts.CHIPS})
    path = HERE / "ShiftMessages.lean"
    if write:
        path.write_text(text)
    require(path.read_text() == text, "Unexpected ShiftMessages. Review it with --shifts --write.")
    rows = shifts.modules(sources)
    expected = declared({name: (HERE / f"{name}.lean").read_text()
                         for name in [*SHIFT_SHARED, "ShiftBus"]})
    for claim in SHIFT_CLAIMS:
        require(f"ZirenDet.Bridge.Precompile.{claim}" in expected, f"Missing theorem {claim}")
    print(f"PASS AIR digests and messages of {len(shifts.CHIPS)} shift chips, and certificates "
          "for their equations", flush=True)
    env = prepare_shifts(stage, sources, rows)
    compile_shifts(stage, env, rows)
    audit(stage, env, PROOFS / "ShiftAudit.lean", expected)
    print(f"PASS {len(rows)} shift operations, {len(expected)} theorems")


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
    parser.add_argument("--curves", action="store_true",
                        help="check the 256-bit product and curve rows instead")
    parser.add_argument("--tower", action="store_true",
                        help="check the field tower rows on their messages instead")
    parser.add_argument("--shifts", action="store_true",
                        help="check the 256-bit shift rows instead")
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)

    def run(stage):
        if args.fields:
            check_fields(stage, args.workers)
        elif args.curves:
            check_curves(stage, args.workers, args.write)
        elif args.tower:
            check_tower(stage, args.workers, args.write)
        elif args.shifts:
            check_shifts(stage, args.write)
        else:
            check(stage, args.workers, args.write)

    if args.stage:
        shutil.rmtree(args.stage, ignore_errors=True)
        args.stage.mkdir(parents=True)
        run(args.stage.resolve())
    else:
        with TemporaryDirectory(dir=WORK) as directory:
            run(Path(directory))
