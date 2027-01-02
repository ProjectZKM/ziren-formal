"""Build the whole outer circuit on a dummy wrap proof, and prove that its operations contain the
equations of the native shard verifier for the wrap proof.

The pinned Rust builds the circuit as `build_outer_circuit` does. The probe writes every builder operation, the opcodes of the pinned backend, and the
registers of the proof. tools/OuterCircuit.lean runs the backend model on the operations and
compares the opcodes. tools/Equations.lean finds the steps of LogUp, of the zerocheck and of the
jagged reduction in the operations and writes a certificate, and the Lean kernel checks it. Then
tools/OuterCircuit.lean checks that the circuit carries every operation of the certificate and has the
parts of Spec/Wrap.lean for the key, the commitment, the heights and the public values. The operations take tens of megabytes and are not committed. Generated/Circuit.json pins their digests."""
import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CORE = HERE.parent / "ZkmRecursionCore"
sys.path[:0] = [str(HERE.parents[2] / "tools"), str(CORE), str(CORE / "extractor"),
                str(HERE.parent / "ZkmRecursionCircuit/extractor")]
import equations
from probe import unpack_ziren
from sources import CIRCUIT, ROOT, WORK, require

PINS = HERE / "Generated/Circuit.json"
OUT = WORK / "outer-circuit"
NAME, PROOF = "formal-outer", "wrap.1"
FILES = ["outer.ops", "outer.constraints", "outer.regions", "outer.roles", "outer.next"]
REGIONS = ["verify_logup_gkr", "verify_zerocheck", "verify_trusted_evaluations", "whir_open"]
# Operations with an image in the recursion compiler, as `Ir.core` of Spec/Recursion.lean. The
# tool checks each operation of the certificate against that definition.
CORE_OPS = set("""ImmF ImmE AddF AddFI AddE AddEF AddEFI AddEI AddEFFI SubF SubFI SubFIN SubE SubEF SubEI
SubEIN MulF MulFI MulE MulEI MulEF DivE DivEIN NegE CircuitExt2Felt AssertEqF AssertEqFI AssertEqE AssertEqEI
AssertNeE AssertNeEI""".split())
# The challenger of this circuit samples an extension element here.
SAMPLE = ("challenger.rs",
          "        let samples: Vec<Felt<C::F>> = (0..dim).map(|_| self.sample(builder)).collect();\n"
          "        builder.felts2ext(&samples)\n",
          "        let samples: Vec<Felt<C::F>> = (0..dim).map(|_| self.sample(builder)).collect();\n"
          "        let sample = builder.felts2ext(&samples);\n"
          f"        {equations.LOG}exts(\"sample\", [&sample]);\n        sample\n")


OBSERVED = "    for limb in main_commitment.iter() {\n        challenger.observe(builder, *limb);\n    }\n"
# The places of `RecursionPublicValues` that the end of the circuit reads.
PUBLICS = dict(values=0, key=190, root=198, complete=237, exit=239, digest=240)
# `build_outer_circuit` compares the key with the template by this text. The probe repeats it.
BUILD = "crates/prover/src/build.rs"
KEY = """        let vk = &vks_and_proofs.first().unwrap().0;
        let cap: &[_] = template_vk.commit.as_ref();
        let expected_commitment = [builder.eval(cap[0][0])];
        OuterSC::assert_digest_eq(&mut builder, expected_commitment, vk.commitment);
        builder.assert_felt_eq(vk.pc_start, template_vk.pc_start);
"""


def install(repo):
    require((repo / BUILD).read_text().count(KEY) == 1, "The comparison of the template key changed")
    flat = lambda text: "".join(line.strip() for line in text.splitlines())
    require(flat(KEY) in flat((HERE / "extractor/outer.rs").read_text()), "The probe does not repeat that comparison")
    equations.install(repo)
    path = repo / equations.SOURCE / "shard.rs"
    text = path.read_text()
    require(text.count(OBSERVED) == 1, "Cannot place the record of the observed commitment")
    path.write_text(text.replace(OBSERVED, f'    {equations.LOG}felts("observed", main_commitment);\n' + OBSERVED))
    file, before, after = SAMPLE
    path = repo / CIRCUIT.directory / "src" / file
    text = path.read_text()
    require(text.count(before) == 1, "Cannot place the record of the samples")
    path.write_text(text.replace(before, after))
    source = repo / CIRCUIT.directory / "src/bin"
    folder = source / NAME
    shutil.copytree(source / equations.NAME, folder)
    shutil.rmtree(source / equations.NAME)
    driver = (CORE / "extractor/equations.rs").read_text()
    start = driver.index("/// A constant and weighted columns as numbers")
    shared = driver[start:driver.index("/// Records the public lookups", start)]
    (folder / "lookups.rs").write_text(
        "use p3_air::{PairCol, VirtualPairCol};\nuse p3_field::PrimeField32;\n"
        "use zkm_pcs::{air::MachineAir, Chip, Lookup};\n\nuse crate::print::F;\n\n"
        + shared.replace("\nfn lookups<", "\npub fn lookups<"))
    for name, target in [("outer.rs", "main.rs"), ("print.rs", "print.rs")]:
        shutil.copyfile(HERE / "extractor" / name, folder / target)


def extract(repo):
    shutil.rmtree(OUT, ignore_errors=True)
    OUT.mkdir(parents=True)
    log = WORK / f"{NAME}.log"
    env = dict(os.environ, CARGO_TARGET_DIR=str(WORK / "outer-target"), CARGO_PROFILE_DEV_DEBUG="0")
    with log.open("w") as stream:
        code = subprocess.run(["cargo", "run", "--locked", "-p", CIRCUIT.package, "--no-default-features",
                               "--bin", NAME, "--", str(OUT)], cwd=repo, env=env, stderr=stream).returncode
    require(code == 0, f"Ziren extraction failed. See {log}")
    for line in log.read_text().splitlines():
        if line.startswith("PASS "):
            print(line, flush=True)


def image(line):
    """An operation in the names of the recursion compiler, or nothing."""
    kind, _, rest = line[1:].partition(" ")
    if kind not in CORE_OPS:
        return None
    if kind == "CircuitExt2Felt":
        *felts, element = rest.split(" ")
        return f".CircuitV2Ext2Felt ![{', '.join(felts)}] {element}"
    return line


def split():
    """Write the phases of the proof in the names of the recursion compiler, without the operations on
    a variable that is assigned more than once. Returns, for each line, the number of its operation."""
    lines = equations.lines(OUT / "outer.ops")
    images = [image(line) for line in lines]
    assigned = Counter(op.split(" ")[1] for op in images if op and not op.startswith((".Assert", ".CircuitV2")))
    several = {name for name, count in assigned.items() if count > 1}
    marks = dict(line.split(" ", 1) for line in equations.lines(OUT / "outer.regions"))
    parts, stack, seen = {k: [] for k in equations.PARTS[:4]}, [], False
    for i in range(len(lines)):
        name = marks.get(str(i))
        if name == "end":
            stack.pop()
        elif name is not None:
            stack.append(name)
            seen |= name == REGIONS[0]
        elif (op := images[i]) and not op.startswith(".CircuitV2") and several.isdisjoint(re.findall(r"\d+", op.split("⟨")[0])):
            inside = [REGIONS.index(name) for name in stack if name in REGIONS]
            if inside and inside[-1] < 3:
                parts[["logup", "zero", "jagged"][inside[-1]]].append((i, op))
            elif not inside and not seen:
                parts["start"].append((i, op))
    require(not stack, "Unbalanced regions")
    for part, ops in parts.items():
        (OUT / f"{PROOF}.{part}").write_text("".join(op + "\n" for _, op in ops))
    shutil.copyfile(OUT / "outer.roles", OUT / f"{PROOF}.roles")
    return [entry for part in equations.PARTS[:4] for entry in parts[part]]


def tool(*args):
    result = subprocess.run(["lake", "env", "lean", "--run", "tools/OuterCircuit.lean", *map(str, args)], cwd=ROOT,
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(result.returncode == 0, result.stdout)
    print(result.stdout, end="", flush=True)


def layout(height):
    try:
        find_layout(height)
    except (KeyError, IndexError, StopIteration, ValueError) as error:
        raise SystemExit(f"The circuit lacks a part of the layout: {error!r}")


def find_layout(height):
    """Find the names and positions of the parts. tools/OuterCircuit.lean compares the operations.

    The names come from the places where the verifier uses the values, and not from the assertions that are
    checked: otherwise a verifier without an assertion could pass with another name in its place."""
    lines = equations.lines(OUT / "outer.ops")
    numbers = lambda i: [int(x) for x in re.findall(r"(?<![A-Za-z0-9])\d+", lines[i])]
    kind = lambda i: lines[i].split(" ")[0]

    def find(start, *kinds):
        for i in range(start, len(lines) - len(kinds)):
            if all(kind(i + k) == name for k, name in enumerate(kinds)):
                return i
        raise SystemExit(f"The circuit lacks a part of the layout: {kinds}")
    roles = [line.split() for line in equations.lines(OUT / "outer.roles")]
    record = lambda tag: [[int(x) for x in r[1:]] for r in roles if r[0] == tag]
    (commitment, start), = record("key")
    (observed, *others), = record("observed")
    publics, = record("publics")
    require(others == list(range(observed + 1, observed + 8)), "The observed commitment has other names")
    require(publics == list(range(publics[0], publics[0] + len(publics))), "The public values have other names")
    # The opening checks the Merkle paths of its first round against the roots of the two committed rounds.
    opened = [numbers(i)[1] for i in range(1, len(lines))
              if kind(i) == ".AssertEqV" and kind(i - 1) == ".CircuitPoseidon2Permute"]
    preprocessed, root, *_ = dict.fromkeys(opened)
    key = find(0, ".ImmV", ".AssertEqV", ".AssertEqFI")
    (constant, template), address = numbers(key), numbers(key + 2)[1]
    split = next(i for i, line in enumerate(lines) if line.startswith(f".CircuitNum2BitsV {root} "))
    bits = numbers(split)[2]
    end = find(0, ".CycleTrackerV2Exit", ".CycleTrackerV2Exit", ".AssertEqFI") + 2
    state = numbers(end + 1)[0]
    inputs = numbers(end + 17 + 17 * 7 + 8)[0]
    public = {name: publics[offset] for name, offset in PUBLICS.items()}
    names = [constant, commitment, start, template, address, root, bits, observed, preprocessed, public["complete"],
             state, public["digest"], public["key"], public["values"], public["exit"], public["root"], inputs]
    rows = [names, [key, split, end, height]]
    values = {numbers(i)[0]: numbers(i)[1] for i in range(len(lines)) if kind(i) == ".ImmF"}
    terms = {numbers(i)[2]: numbers(i)[0] for i in reversed(range(len(lines))) if kind(i) == ".AddF"}
    compared = dict(numbers(i) for i in range(len(lines)) if kind(i) == ".AssertEqF")
    chips = len(record("bits"))
    for constants, degree in zip(record("bits"), record("degree")[:chips]):
        total = terms[constants[0]] - 3
        limb = compared[total + 1 + 3 * len(degree)]
        number = int("".join(str(values[b]) for b in constants), 2)
        rows.append([limb - 2 - 3 * len(degree), constants[0], total, number, *degree])
    (OUT / "outer.layout").write_text("".join(" ".join(map(str, row)) + "\n" for row in rows))


def certificate(program):
    """Certify the proof and return the numbers of the operations of the trace with their images."""
    equations.OUT, equations.PROGRAMS = OUT, {PROOF: ("wrap", True)}
    body, failure = equations.certify(PROOF)
    require(failure is None, f"The circuit lacks an equation\n{failure}")
    equations.check_trace(PROOF, body)
    rest, found = iter(program), []
    for op in equations.decode(body)[0]:
        found.append(next((entry for entry in rest if entry[1] == op), None))
        require(found[-1] is not None, f"The circuit lacks the operation {op}")
    return body, found


def examine():
    """Run every check on the extracted circuit except the one of the kernel. Returns the certificate."""
    tool("emit", OUT / "outer.ops", OUT / "outer.constraints", OUT / "outer.next")
    body, ops = certificate(split())
    (OUT / "trace.ops").write_text("".join(f"{i}\n" for i, _ in ops))
    (OUT / "trace.images").write_text("".join(op + "\n" for _, op in ops))
    tool("carries", OUT / "outer.ops", OUT / "trace.ops", OUT / "trace.images")
    layout(int(re.search(r"^  height := (\d+)$", body, re.M).group(1)))
    tool("parts", OUT / "outer.ops", OUT / "outer.layout")
    return body


def main(write):
    equations.toolchain()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        repo = unpack_ziren(Path(directory))
        install(repo)
        extract(repo)
    tables = sorted(path.name for path in OUT.glob("wrap.*.folder")) + sorted(path.name for path in OUT.glob("wrap.*.lookups"))
    found = {name: sha256((OUT / name).read_bytes()).hexdigest() for name in FILES + tables}
    if write:
        PINS.write_text(json.dumps(found, indent=1, sort_keys=True) + "\n")
    require(json.loads(PINS.read_text()) == found, "The outer circuit changed. Review it with --write.")
    print(f"PASS {len(found)} files of the outer circuit have the stored digests", flush=True)
    body = examine()
    output, passed = equations.prove(PROOF, body)
    require(passed, f"The kernel rejects the certificate\n{output[:4000]}")
    print("PASS the kernel proves that the outer circuit asserts the native equations of the wrap proof", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh the digests")
    main(parser.parse_args().write)
