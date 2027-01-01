"""Replay Ziren's ISA vectors and decoder dump through the vendored Lean model."""
from concurrent.futures import ThreadPoolExecutor
import copy
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory
import tomllib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "tools"))
sys.path.insert(0, str(HERE.parent))
from sources import PINS, ROOT, SOURCES, WORK, download, require
from vm import UPSTREAM, zirendet

REPOSITORY = "ProjectZKM/Ziren"
VECTORS = "crates/core/executor/tests/spec_vectors"
# The four pinned inputs. A new digest means a new vector set, decoder dump or generator.
INPUTS = {
    "vectors.json": "c356c9ec276e0aaad35ddf238f053b68e75a8bb160285d0cb77bb17bd5a38463",
    "decoded.json": "8fa8cdf106c21f50fecd07a25aabd3311dee40cd85641a3ba2ccba2890eef3ae",
    "gen_lean.py": "d467d4b0ab9c5a1950e4ca9c1ca9a48c7bf914540caecf03e81f8565a0d6689f",
    "gen_decode.py": "7ec7fcd4fedaee44cc78773221f6a56a9962a0f00069fbc0f090c17a524dc502",
}
# Generated module, its generator and its number of examples.
FILES = {
    "IsaVectors": ("gen_lean.py", 770),
    "IsaDecode": ("gen_decode.py", 2275),
}
# The two generated files. They are not committed anywhere, so their digests are kept here.
OUTPUTS = {
    "IsaVectors": "9acb90f5d623dbc638d2112f790e924061744cc909aa92c9b07a303fb90f4069",
    "IsaDecode": "ca4bc4891b577fe95c440f3228d7bd25e5d4ce6b3274320c16cbf73a9e4cb085",
}
PER_INSTRUCTION = 10
PROOF = "  decide +kernel"
REFUTED = "error: Tactic `decide` proved that the proposition"


def unpack(stage):
    """Extract only the vector directory of the pinned archive and check its four inputs."""
    pin = PINS[REPOSITORY]
    rev = pin["rev"]
    archive = SOURCES / f"{rev}.tgz"
    download(f"https://codeload.github.com/{REPOSITORY}/tar.gz/{rev}", archive,
             pin["archive_sha256"])
    prefix = f"Ziren-{rev}/{VECTORS}/"
    with tarfile.open(archive) as tar:
        tar.extractall(stage, members=[m for m in tar if m.name.startswith(prefix)],
                       filter="data")
    repo = stage / f"Ziren-{rev}"
    for name, digest in INPUTS.items():
        actual = sha256((repo / VECTORS / name).read_bytes()).hexdigest()
        require(actual == digest, f"Review the new {name}, SHA256 {actual}")
    return repo


def inputs(directory):
    vectors = json.loads((directory / "vectors.json").read_text())
    decoded = json.loads((directory / "decoded.json").read_text())
    return vectors, decoded


def consistent(vectors, decoded):
    """The generators skip silently. Check that nothing in the pinned inputs is skipped."""
    rows = vectors["vectors"]
    count = {}
    for row in rows:
        count[row["mnemonic"]] = count.get(row["mnemonic"], 0) + 1
    require(set(count) == set(vectors["spec_instructions"]) and not vectors["no_template"],
            "An instruction of the ISA table has no vector")
    require(max(count.values()) <= PER_INSTRUCTION, "The generator would drop vectors")
    require(len(rows) == FILES["IsaVectors"][1], f"Review the vector count {len(rows)}")
    words = {f"{int(word, 16):08x}" for row in rows for word in row["words"]}
    require(words == set(decoded), "The decoder dump does not cover the vector words exactly")
    require(not any("error" in entry for entry in decoded.values()),
            "The executor rejected a vector word")
    require(len(decoded) == FILES["IsaDecode"][1], f"Review the word count {len(decoded)}")
    return len(count)


def generate(repo, out):
    """Run the pinned generators on the inputs below `repo` and return both Lean files.

    The generators of the pinned revision write to `crates/fv/lean4/ZirenDet` of the
    checkout that holds them and ignore their arguments. Later revisions take the output
    path instead. The archive's own `crates/fv/lean4` is never extracted or read.
    """
    directory = repo / VECTORS
    legacy = repo / UPSTREAM / "ZirenDet"
    legacy.mkdir(parents=True, exist_ok=True)
    out.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, SPEC_LEAN_PER_INSTRUCTION=str(PER_INSTRUCTION))
    sources = {}
    for name, (script, _) in FILES.items():
        for old in (legacy / f"{name}.lean", out / f"{name}.lean"):
            old.unlink(missing_ok=True)
        subprocess.run([sys.executable, "-I", directory / script, out / f"{name}.lean"],
                       env=env, check=True, stdout=subprocess.DEVNULL)
        written = [path for path in (out / f"{name}.lean", legacy / f"{name}.lean")
                   if path.exists()]
        require(len(written) == 1, f"{script} wrote {len(written)} files")
        sources[name] = written[0].read_text()
    return sources


def named(name, source, expected):
    """Give each generated `example` a name so that its axioms can be printed.

    Statements and proofs stay as generated. Every declaration must be an `example` closed
    by `decide +kernel`, so compiled evaluation and admitted goals cannot enter.
    """
    lines = source.splitlines()
    names = []
    for index, line in enumerate(lines):
        if line.startswith("example : "):
            require(lines[index + 1] == PROOF and line.endswith(" := by"),
                    f"Unexpected proof in {name} line {index + 2}")
            names.append(f"ZirenDet.{name}.t{len(names)}")
            lines[index] = f"theorem t{len(names) - 1} : " + line.removeprefix("example : ")
    require(len(names) == expected, f"{name} has {len(names)} examples, expected {expected}")
    body = "\n".join(lines)
    require(body.count(PROOF) == expected and
            not re.search(r"\b(native_decide|sorry|axiom|unsafe|opaque|instance)\b", body),
            f"Unexpected declaration in {name}")
    require(lines[0] == "import ZirenDet.Spec.Isa" and
            sum(line.startswith("import ") for line in lines) == 1,
            f"Unexpected imports in {name}")
    return body + "\n", names


def printed(output):
    entries = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", output, re.MULTILINE)
    entries += [(name, "") for name in
                re.findall(r"^'([^']+)' does not depend on any axioms$", output, re.MULTILINE)]
    return entries


def audit(stage, env, name, body, names):
    """Compile one named file and require the project axiom list for every example."""
    path = stage / f"{name}.lean"
    path.write_text(body + "".join(f"#print axioms {n}\n" for n in names))
    result = subprocess.run(["lean", path], cwd=stage, env=env, text=True,
                            stdout=subprocess.PIPE)
    entries = printed(result.stdout)
    if result.returncode or len(entries) != len(names):
        print(result.stdout[-4000:], end="")
    result.check_returncode()
    allowed = set(tomllib.loads((ROOT / "claims.toml").read_text())["allowed_axioms"])
    require(len(entries) == len(names) and set(dict(entries)) == set(names),
            f"Incomplete audit of {name}")
    used = set()
    for theorem, axioms in entries:
        found = {a.strip() for a in axioms.split(",") if axioms}
        require(found <= allowed, f"Unexpected axioms in {theorem} {sorted(found - allowed)}")
        used |= found
    return sorted(used)


# One altered input per control: the file, the example it must refute and the edit.
def alterations(vectors, decoded):
    rows = vectors["vectors"]

    def vector(predicate):
        return next(i for i, row in enumerate(rows) if predicate(row))

    def result(row):
        return next(i for i, value in enumerate(row["regs"]) if value)

    register = vector(lambda row: not row["expect_trap"] and any(row["regs"]))
    product = vector(lambda row: row["mnemonic"] == "MULT" and row["hi"] != row["lo"])
    store = vector(lambda row: row["mnemonic"] == "SW" and any(row["mem"].values()))
    trap = vector(lambda row: row["expect_trap"])
    quiet = vector(lambda row: row["mnemonic"] == "TEQ" and not row["expect_trap"])
    order = sorted(decoded)
    opcode, operand, immediate = order[1], order[len(order) // 2], order[-1]

    def cell(row):
        return next(address for address, value in row["mem"].items() if value)

    return [
        ("a result register", "IsaVectors", register,
         lambda v, d: v["vectors"][register]["regs"].__setitem__(
             result(rows[register]), rows[register]["regs"][result(rows[register])] ^ 1)),
        ("HI and LO exchanged", "IsaVectors", product,
         lambda v, d: v["vectors"][product].update(hi=rows[product]["lo"], lo=rows[product]["hi"])),
        ("a stored memory word", "IsaVectors", store,
         lambda v, d: v["vectors"][store]["mem"].__setitem__(
             cell(rows[store]), rows[store]["mem"][cell(rows[store])] ^ 0x100)),
        ("a trap expected not to trap", "IsaVectors", trap,
         lambda v, d: v["vectors"][trap].update(expect_trap=False)),
        ("a completed program expected to trap", "IsaVectors", quiet,
         lambda v, d: v["vectors"][quiet].update(expect_trap=True)),
        ("a decoded opcode", "IsaDecode", order.index(opcode),
         lambda v, d: d[opcode].update(opcode=d[opcode]["opcode"] + 1)),
        ("a decoded operand", "IsaDecode", order.index(operand),
         lambda v, d: d[operand].update(op_b=d[operand]["op_b"] + 1)),
        ("a decoded immediate flag", "IsaDecode", order.index(immediate),
         lambda v, d: d[immediate].update(imm_c=not d[immediate]["imm_c"])),
    ]


def statement(body, index):
    """The statement and proof lines of example `index` of a named file."""
    lines = body.splitlines()
    start = next(i for i, line in enumerate(lines) if line.startswith(f"theorem t{index} : "))
    return lines[start:start + 2]


def controls(stage, env, repo, honest):
    """Alter the pinned inputs, rerun the pinned generators and require Lean to refuse."""
    directory = repo / VECTORS
    vectors, decoded = inputs(directory)
    cases = alterations(vectors, decoded)
    altered_inputs = copy.deepcopy(vectors), copy.deepcopy(decoded)
    for _, _, _, edit in cases:
        edit(*altered_inputs)
    mutant = stage / "altered" / VECTORS
    mutant.mkdir(parents=True)
    (mutant / "vectors.json").write_text(json.dumps(altered_inputs[0]))
    (mutant / "decoded.json").write_text(json.dumps(altered_inputs[1]))
    for script, _ in FILES.values():
        (mutant / script).write_bytes((directory / script).read_bytes())
    sources = generate(stage / "altered", stage / "altered-out")
    altered = {name: named(name, sources[name], FILES[name][1])[0] for name in FILES}
    for name in FILES:
        differing = {int(a.split()[1][1:]) for a, b in zip(
            honest[name].splitlines(), altered[name].splitlines()) if a != b}
        require(differing == {index for _, file, index, _ in cases if file == name},
                f"The alterations of {name} changed examples {sorted(differing)}")
    # Each control file holds the generated example and its altered copy. Lean must accept
    # the first and report the second as false, and nothing else.
    lines = ["import ZirenDet.Spec.Isa", "open ZirenDet.Isa"]
    kept, refuted = [], {}
    for number, (_, name, index, _) in enumerate(cases):
        good, bad = statement(honest[name], index), statement(altered[name], index)
        require(good[0] != bad[0], "An alteration left its example unchanged")
        lines += [good[0].replace(f"theorem t{index} :", f"theorem kept{number} :"), good[1]]
        refuted[len(lines) + 2] = number
        lines += [bad[0].replace(f"theorem t{index} :", f"theorem altered{number} :"), bad[1]]
        kept.append(f"kept{number}")
    lines += [f"#print axioms {name}" for name in kept]
    path = stage / "Controls.lean"
    path.write_text("\n".join(lines) + "\n")
    result = subprocess.run(["lean", path], cwd=stage, env=env, text=True,
                            stdout=subprocess.PIPE)
    errors = re.findall(r"^\S*Controls\.lean:(\d+):\d+: (error: .*)$", result.stdout,
                        re.MULTILINE)
    verdict = (result.returncode == 1 and
               {int(line): message for line, message in errors} ==
               {line: REFUTED for line in refuted} and len(errors) == len(cases) and
               {name for name, _ in printed(result.stdout)} == set(kept))
    if not verdict:
        print(result.stdout[-4000:], end="")
    require(verdict, "A negative control was not refuted as expected")
    for label, name, index, _ in cases:
        print(f"PASS rejected {label} in {name} example {index}")
    return len(cases)


def check(stage):
    repo = unpack(stage)
    vectors, decoded = inputs(repo / VECTORS)
    instructions = consistent(vectors, decoded)
    sources = generate(repo, stage / "generated")
    for name, digest in OUTPUTS.items():
        actual = sha256(sources[name].encode()).hexdigest()
        require(actual == digest, f"Review the new {name} output, SHA256 {actual}")
    model = stage / "ZirenDet/Spec/Isa.lean"
    model.parent.mkdir(parents=True)
    model.write_bytes((zirendet() / "ZirenDet/Spec/Isa.lean").read_bytes())
    require(not re.search(r"^import ", model.read_text(), re.MULTILINE),
            "The ISA model gained an import")
    # The model imports nothing, so the search path holds the stage and the Lean core only.
    env = dict(os.environ, LEAN_PATH=str(stage))
    subprocess.run(["lean", "-o", model.with_suffix(".olean"), model], cwd=stage, env=env,
                   check=True)
    bodies = {name: named(name, sources[name], FILES[name][1]) for name in FILES}
    print(f"Evaluating {sum(count for _, count in FILES.values())} examples in the kernel",
          flush=True)
    with ThreadPoolExecutor(max_workers=len(FILES)) as pool:
        axioms = dict(zip(FILES, pool.map(
            lambda name: audit(stage, env, name, *bodies[name]), FILES)))
    print(f"PASS {FILES['IsaVectors'][1]} programs of {instructions} instructions reach the "
          f"recorded registers, HI, LO, memory words and traps, axioms {axioms['IsaVectors']}")
    print(f"PASS {FILES['IsaDecode'][1]} instruction words decode to the recorded executor "
          f"fields, axioms {axioms['IsaDecode']}")
    count = controls(stage, env, repo, {name: body for name, (body, _) in bodies.items()})
    print(f"PASS ISA conformance test with {count} negative controls. It proves no theorem "
          "about other programs or words.")


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        check(Path(directory))
