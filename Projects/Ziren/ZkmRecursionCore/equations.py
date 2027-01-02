"""Prove that the Normalize, Compose, Deferred and Shrink programs assert the equations of the native
shard verifier.

The pinned Rust builds each program on a dummy proof. The probe writes the operations of LogUp, of the
zerocheck and of the jagged reduction and the registers of the proof. tools/Equations.lean finds
every step of the verifier equations in these operations and writes a certificate, and the Lean
kernel checks it. The operations, the certificates and the tables of the chips take tens of
megabytes and are not committed. Generated/Equations.json pins the digests of the operations, of
the registers and of the tables.

The default run checks one Normalize program and one child of a Compose program. With --all it
checks every program in PROGRAMS. Each run compares the shapes that the prover enumerates with
Generated/Shapes.json."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import product
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent / "extractor"))
from render import HERE, MODULE
from probe import unpack_ziren
from sources import CIRCUIT, ROOT, WORK, require
from check import toolchain

PINS = MODULE / "Generated/Equations.json"
SHAPES = MODULE / "Generated/Shapes.json"
SEGMENTS = MODULE / "Generated/Programs.json"
FOLDERS = MODULE / "Generated/Folders.json"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# Chip sets of core shards for which Normalize programs are built, by name. The set of the
# instructions is the one of a shard that holds neither the image nor the global memory.
NORMALIZE = {
    "memory": "Byte MemoryGlobalFinalize MemoryGlobalInit MemoryProgram Program Range",
    "instructions": "AddSub AddSubImm Bitwise BitwiseImm Branch Byte CloClz DivRem Jump LoadNarrow "
                    "LoadWord Lt LtImm MemoryBump MemoryLocal MemoryProgram MemoryUnaligned MiscInstrs "
                    "MovCond Mul Program Range ShiftLeft ShiftLeftImm ShiftRight ShiftRightImm StoreNarrow "
                    "StoreWord SyscallCore SyscallInstrs SyscallPrecompile U256AddSub U256Bitwise "
                    "U256Compare U256Copy U256RevCopy U256Set U256Shl U256Shr U256Swap",
    "image": "AddSub AddSubImm Bitwise BitwiseImm Branch Byte CloClz DivRem Jump LoadNarrow LoadWord Lt "
             "LtImm MemoryBump MemoryImage MemoryLocal MemoryProgram MemoryUnaligned MiscInstrs MovCond Mul "
             "Program Range ShiftLeft ShiftLeftImm ShiftRight ShiftRightImm StoreNarrow StoreWord SyscallCore "
             "SyscallInstrs SyscallPrecompile U256AddSub U256Bitwise U256Compare U256Copy U256RevCopy U256Set "
             "U256Shl U256Shr U256Swap",
    "first": "AddSub AddSubImm Bitwise BitwiseImm Branch Byte CloClz DivRem Jump LoadNarrow LoadWord Lt "
             "LtImm MemoryBump MemoryGlobalFinalize MemoryGlobalInit MemoryImage MemoryLocal MemoryProgram "
             "MemoryUnaligned MiscInstrs MovCond Mul Program Range ShiftLeft ShiftLeftImm ShiftRight "
             "ShiftRightImm StoreNarrow StoreWord SyscallCore SyscallInstrs SyscallPrecompile U256AddSub "
             "U256Bitwise U256Compare U256Copy U256RevCopy U256Set U256Shl U256Shr U256Swap",
    "bls12381": "Bls12381AddAssign Bls12381Decompress Bls12381DoubleAssign Bls12381FpOpAssign "
                "Bls12831Fp2AddSubAssign Bls12831Fp2MulAssign Byte MemoryLocal MemoryProgram Program Range "
                "SyscallCore SyscallPrecompile",
    "bn254": "Bn254AddAssign Bn254DoubleAssign Bn254Fp2AddSubAssign Bn254Fp2MulAssign Bn254FpOpAssign Byte "
             "MemoryLocal MemoryProgram Program Range SyscallCore SyscallPrecompile",
    "ed25519": "Byte EdAddAssign EdDecompress MemoryLocal MemoryProgram Program Range SyscallCore SyscallPrecompile",
    "keccak": "Byte KeccakSponge KeccakSpongeControl MemoryLocal MemoryProgram Program Range SyscallCore "
              "SyscallPrecompile",
    "poseidon2": "Byte MemoryLocal MemoryProgram Poseidon2Permute Program Range SyscallCore SyscallPrecompile",
    "secp256k1": "Byte MemoryLocal MemoryProgram Program Range Secp256k1AddAssign Secp256k1Decompress "
                 "Secp256k1DoubleAssign SyscallCore SyscallPrecompile",
    "secp256r1": "Byte MemoryLocal MemoryProgram Program Range Secp256r1AddAssign Secp256r1Decompress "
                 "Secp256r1DoubleAssign SyscallCore SyscallPrecompile",
    "sha": "Byte MemoryLocal MemoryProgram Program Range ShaCompress ShaCompressControl ShaExtend "
           "ShaExtendControl SyscallCore SyscallPrecompile",
    "linux": "Byte MemoryLocal MemoryProgram Program Range SysLinux SyscallCore SyscallPrecompile",
    "u256x2048": "Byte MemoryLocal MemoryProgram Program Range SyscallCore SyscallPrecompile U256XU2048Mul "
                 "Uint256MulMod",
}
# Shard proof, machine of its chips, and whether the default run checks it.
PROGRAMS = {
    "memory.1": ("core", True),
    "instructions.1": ("core", False),
    "image.1": ("core", False),
    "first.1": ("core", False),
    "bls12381.1": ("core", False),
    "bn254.1": ("core", False),
    "ed25519.1": ("core", False),
    "poseidon2.1": ("core", False),
    "secp256k1.1": ("core", False),
    "secp256r1.1": ("core", False),
    "sha.1": ("core", False),
    "linux.1": ("core", False),
    "u256x2048.1": ("core", False),
    "compose1.1": ("compress", True),
    "compose2.1": ("compress", False),
    "compose2.2": ("compress", False),
    "compose3.1": ("compress", False),
    "compose3.2": ("compress", False),
    "compose3.3": ("compress", False),
    "shrink.1": ("compress", False),
}
# The chip sets whose Normalize program has no certificate, and why.
UNCHECKED = {"keccak": "the verifier runs the layered sumchecks of the Keccak worker chip, which the model "
                       "of the verifier does not contain"}
# The pin classes of a child of the recursion machine, and the most children of one program.
CLASSES, ARITY = 3, 3
for arity in range(1, ARITY + 1):
    for shape in product(range(CLASSES), repeat=arity):
        tag = "".join(map(str, shape))
        for kind in ["compose", "deferred"] + (["root"] if arity == 1 else []):
            if kind == "compose" and not any(shape):
                continue
            for child in range(1, arity + 1):
                PROGRAMS[f"{kind}_{tag}.{child}"] = ("compress", False)
PARTS = ["start", "logup", "zero", "jagged", "roles"]
SOURCE = Path(CIRCUIT.directory) / "src"
NAME = "formal-equations"
OUT = WORK / "equations"
LOG = "crate::formal_log::"
# File, text that occurs once, and the text with the record.
RECORDS = [
    ("lib.rs", "pub mod zerocheck;\n", "pub mod zerocheck;\npub mod formal_log;\n"),
    ("challenger.rs",
     "        let coefficients: [Felt<C::F>; D] = core::array::from_fn(|_| self.sample(builder));\n"
     "        builder.ext_from_base_slice(&coefficients)\n",
     "        let coefficients: [Felt<C::F>; D] = core::array::from_fn(|_| self.sample(builder));\n"
     "        let sample = builder.ext_from_base_slice(&coefficients);\n"
     f"        {LOG}exts(\"sample\", [&sample]);\n        sample\n"),
    ("shard.rs", "    for value in public_values.iter() {\n        challenger.observe(builder, *value);\n    }\n",
     f"    {LOG}push(\"shard\".to_string());\n"
     "    for value in public_values.iter() {\n        challenger.observe(builder, *value);\n    }\n"),
    ("shard.rs", "        challenger.observe(builder, acc);\n",
     f"        {LOG}felts(\"bits\", height_bits);\n        {LOG}felts(\"height\", [&acc]);\n"
     "        challenger.observe(builder, acc);\n"),
    ("logup_gkr.rs", "    challenger.gkr_check_witness(builder, gkr_grinding_bits(), *witness);\n",
     f"""    {LOG}name("rows", &max_log_row_count.to_string());
    {LOG}name("interactions", &chip_metadata.log_num_interactions.to_string());
    {LOG}name("seeds", &chip_metadata.beta_seed_dim.to_string());
    {LOG}exts("numerator", numerator);
    {LOG}exts("denominator", denominator);
    for (i, chip) in shard_chips.iter().enumerate() {{
        {LOG}name("chip", &chip.name());
        {LOG}name("sends", &chip.sends().len().to_string());
        {LOG}name("receives", &chip.receives().len().to_string());
        {LOG}exts("degree", &opened_values.chips[i].degree);
        let full = &logup_evaluations.chip_openings[&chip.name()];
        {LOG}exts("prepFull", full.preprocessed_trace_evaluations_full.as_deref().unwrap_or(&[]));
        {LOG}exts("mainFull", full.main_trace_evaluations_full.as_deref().unwrap_or(&[]));
    }}
    {LOG}exts("row", &logup_evaluations.point);
    for round in round_proofs.iter() {{
        {LOG}exts("claim", [&round.sumcheck_proof.claimed_sum]);
        for poly in round.sumcheck_proof.univariate_polys.iter() {{
            {LOG}exts("poly", &poly.coefficients);
        }}
        {LOG}exts("point", &round.sumcheck_proof.point_and_eval.0);
        {LOG}exts("value", [&round.sumcheck_proof.point_and_eval.1]);
        {LOG}exts("layer", [&round.numerator_0, &round.numerator_1, &round.denominator_0,
            &round.denominator_1]);
    }}
    challenger.gkr_check_witness(builder, gkr_grinding_bits(), *witness);
"""),
    ("logup_gkr.rs", "    let columns = numerator.len() / 2;\n",
     f"    {LOG}flags(\"flags\", &lookup_is_global);\n    let columns = numerator.len() / 2;\n"),
    ("zerocheck.rs", "        let zero_ext: Ext<C::F, C::EF> = builder.eval(SymbolicExt::ZERO);\n",
     f"""        {LOG}push("zerocheck".to_string());
        for (chip, opening) in shard_chips.iter().zip(opened_values.chips.iter()) {{
            {LOG}name("chip", &chip.name());
            {LOG}exts("degree", &opening.degree);
            {LOG}exts("prep", &opening.preprocessed.local);
            {LOG}exts("main", &opening.main.local);
        }}
        {LOG}exts("row", &gkr_evaluations.point);
        for chip in gkr_evaluations.chip_openings.values() {{
            {LOG}exts("prepFull", chip.preprocessed_trace_evaluations_full.as_deref().unwrap_or(&[]));
            {LOG}exts("mainFull", chip.main_trace_evaluations_full.as_deref().unwrap_or(&[]));
        }}
        {LOG}felts("publics", public_values);
        {LOG}exts("claim", [&zerocheck_proof.claimed_sum]);
        for poly in zerocheck_proof.univariate_polys.iter() {{
            {LOG}exts("poly", &poly.coefficients);
        }}
        {LOG}exts("point", &zerocheck_proof.point_and_eval.0);
        {LOG}exts("value", [&zerocheck_proof.point_and_eval.1]);
        let zero_ext: Ext<C::F, C::EF> = builder.eval(SymbolicExt::ZERO);
"""),
    ("recursive_jagged_pcs.rs", "        let z_row: &[Ext<C::F, C::EF>] = point;\n",
     f"""        {LOG}push("reduction".to_string());
        {LOG}exts("row", point);
        for claims in evaluation_claims.iter() {{
            {LOG}exts("cells", claims);
        }}
        for (i, end) in insertion_points.iter().enumerate() {{
            let pad = padding_row_heights.get(i).map(|p| p.len()).unwrap_or(0);
            {LOG}name("columns", &format!("{{end}} {{pad}}"));
        }}
        {LOG}exts("cols", &z_col);
        for s in [sumcheck_proof, &jagged_eval_proof.partial_sumcheck_proof] {{
            {LOG}exts("claim", [&s.claimed_sum]);
            for poly in s.univariate_polys.iter() {{
                {LOG}exts("poly", &poly.coefficients);
            }}
            {LOG}exts("point", &s.point_and_eval.0);
            {LOG}exts("value", [&s.point_and_eval.1]);
        }}
        {LOG}exts("expected", [&proof.expected_eval]);
        let z_row: &[Ext<C::F, C::EF>] = point;
"""),
]


PROVER_SHAPES = "crates/prover/src/shapes.rs"
# The parts of the enumeration of the prover, from a text to the one before the next text, and the
# changes that make them functions of their own.
ENUMERATION = [("const LOG_STACK: usize", "/// Which prover sets a program's key up"),
               ("    pub fn generate_global_rounds(", "    /// The normalize (leaf) shapes"),
               ("    pub fn generate_normalize(", "    /// The class of a real core shard"),
               ("    pub fn normalize_class(", "    pub fn dummy_vk_map(")]
OWN = [("-> Vec<Self> {\n        let families", "-> Vec<ZKMGlobalRoundShape> {\n        let families"),
       (".map(|rounds| Self::GlobalRound(shape(rounds))),", ".map(shape),"),
       ("-> Vec<Self> {\n        let dims", "-> Vec<Vec<(String, usize)>> {\n        let dims"),
       ("out.push(Self::Normalize(OrderedShape { inner: rows }));", "out.push(rows);")]


def enumeration(repo):
    """The enumeration of the Normalize classes and of the global rounds of the pinned prover."""
    text = (repo / PROVER_SHAPES).read_text()
    parts = []
    for start, stop in ENUMERATION:
        require(text.count(start) == 1 and text.count(stop) == 1, f"Cannot find {start.strip()} in the prover")
        parts.append(text[text.index(start):text.index(stop)])
    out = "\n".join(parts)
    for before, after in OWN:
        require(out.count(before) == 1, f"Cannot change {before!r} in the enumeration")
        out = out.replace(before, after)
    return out


# The constants of the pinned prover that fix the shapes of the recursion machine.
CONSTANTS = [("crates/prover/src/lib.rs", rf"pub const REDUCE_BATCH_SIZE: usize = {ARITY};"),
             ("crates/pcs/src/jagged.rs", rf"pub const RECURSION_PIN_CLASSES: [RecursionPins; {CLASSES}] = ["),
             ("crates/pcs/src/jagged.rs", "pub const ROOT_CLASS: usize = 0;")]


def install(repo):
    for file, text in CONSTANTS:
        require((repo / file).read_text().count(text) == 1, f"The prover has changed {text}")
    for file, before, after in RECORDS:
        path = repo / SOURCE / file
        text = path.read_text()
        require(text.count(before) == 1, f"Cannot place the record {before.strip()!r} in {file}")
        path.write_text(text.replace(before, after))
    shutil.copyfile(HERE / "equations_log.rs", repo / SOURCE / "formal_log.rs")
    folder = repo / SOURCE / "bin" / NAME
    (folder / "folders").mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "equations.rs", folder / "main.rs")
    shutil.copyfile(HERE / "print.rs", folder / "print.rs")
    shutil.copyfile(HERE / "stream.rs", folder / "folders/stream.rs")
    shutil.copyfile(HERE / "shapes.rs", folder / "shapes.rs")
    (folder / "enumeration.rs").write_text(enumeration(repo))
    text = (HERE / "folders.rs").read_text()
    for before, after in [("\nfn folder<", "\npub fn folder<")]:
        require(text.count(before) == 1, "Unexpected folder exporter")
        text = text.replace(before, after)
    start = text.index("/// The terms of a large chip are deep.")
    (folder / "folders.rs").write_text(text[:start])


def extract(repo, names):
    """Build the programs and write their operations, registers and tables to OUT."""
    shutil.rmtree(OUT, ignore_errors=True)
    OUT.mkdir(parents=True)
    log = WORK / f"{NAME}.log"
    programs = sorted({name.split(".")[0] for name in names})
    arguments = [f"{p}={NORMALIZE[p].replace(' ', ',')}" if p in NORMALIZE else p for p in programs]
    # The verifier is changed by the records, so no other check can reuse this build.
    env = dict(os.environ, CARGO_TARGET_DIR=str(WORK / "equations-target"), CARGO_PROFILE_DEV_DEBUG="0",
               EQUATION_THREADS=os.environ.get("EQUATION_THREADS", "4"))
    with log.open("w") as stream:
        result = subprocess.run(["cargo", "run", "--locked", "-p", CIRCUIT.package, "--no-default-features",
                                 "--bin", NAME, "--", str(OUT), "sets", "tables", "shapes", *arguments],
                                cwd=repo, env=env, stderr=stream, stdout=subprocess.PIPE, text=True)
    require(result.returncode == 0, f"Ziren extraction failed. See {log}")
    sets = {line for line in result.stdout.splitlines() if line}
    for program in programs:
        require(program not in NORMALIZE or NORMALIZE[program] in sets, f"No core shard has the chips of {program}")
    for line in log.read_text().splitlines():
        if line.startswith("PASS ") and not line.startswith("PASS the native"):
            print(line, flush=True)


def shapes():
    """The shapes of the programs that the prover enumerates, and which of them are checked: each
    Normalize class by its chip set, the global rounds, and the shapes of the recursion machine by
    the pin classes of their children."""
    names = {" ".join(sorted(chips.split())): name for name, chips in NORMALIZE.items()}
    normalize = {}
    globals_ = 0
    for line in lines(OUT / "shapes"):
        tag, *rest = line.split()
        if tag == "global":
            globals_ += 1
            continue
        chips, *blocks = rest
        name = names[" ".join(sorted(chips.split(",")))]
        entry = normalize.setdefault(name, {"classes": [], "checked": None})
        if tag == "normalize":
            entry["classes"].append([int(b) for b in blocks])
        else:
            entry["checked"] = [int(b) for b in blocks]
    require(normalize.keys() == NORMALIZE.keys(), "The prover has other chip sets")
    tuples = {arity: CLASSES ** arity for arity in range(1, ARITY + 1)}
    return {"normalize": {n: {"classes": len(e["classes"]), "checked": e["checked"],
                              "admitted": e["checked"] in e["classes"], "proved": f"{n}.1" in PROGRAMS}
                          for n, e in sorted(normalize.items())},
            "global rounds": globals_,
            "compose": sum(tuples.values()), "root": tuples[1], "deferred": sum(tuples.values()), "shrink": 1,
            "sha256": digest(OUT / "shapes")}


def lines(path):
    return path.read_text().splitlines()


def chips(name):
    return [l.split()[1] for l in lines(OUT / f"{name}.roles") if l.startswith("chip ")]


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def pins(name):
    machine = PROGRAMS[name][0]
    members = sorted(set(chips(name)))
    return {"chips": members,
            "sha256": {part: digest(OUT / f"{name}.{part}") for part in PARTS},
            "tables": {c: digest(OUT / f"{machine}.{c}.folder") for c in members},
            "lookups": {c: digest(OUT / f"{machine}.{c}.lookups") for c in members}}


def check_segments(name):
    """The operations of Compose and Shrink are those of the programs that programs.py replays."""
    program, child = name.split(".")
    programs = json.loads((ROOT / SEGMENTS).read_text())
    if program not in programs:
        return
    pinned = programs[program]["segments"]

    def same(key, operations):
        text = "".join(f"{line}\n" for line in operations)
        require(sha256(text.encode()).hexdigest() == pinned[f"{key}.{child}"]["sha256"],
                f"{name} has other operations in {key} than the replayed program")

    enter, leave = ".CycleTrackerV2Enter", ".CycleTrackerV2Exit"
    same("verify_logup_gkr", [enter, *lines(OUT / f"{name}.logup"), leave])
    same("verify_zerocheck", [enter, *lines(OUT / f"{name}.zero"), leave])
    jagged = lines(OUT / f"{name}.jagged")
    # The markers of the two ranges inside the reduction and of the opening after them.
    at = [i for i, line in enumerate(jagged) if line in (enter, leave)]
    require([jagged[i] for i in at] == [enter, leave] * 3, f"Unexpected ranges in the reduction of {name}")
    same("jagged_eval_sumcheck", jagged[at[0]:at[1] + 1])
    same("row_count_le_cube", jagged[at[2]:at[3] + 1])
    print(f"PASS {name} has the operations of the replayed program in the four pinned ranges", flush=True)


# The operations by the number that `shape` of Model/Equations/Checker.lean gives them, written from the
# register, the left and the right operand.
E = "⟨{}, 0, 0, 0, 0⟩".format
FORMS = {3: lambda d, x, y: f".ImmF {d} {x}", 4: lambda d, x, y: f".ImmE {d} {E(x)}",
         14: lambda d, x, y: f".SubFIN {d} {x} {y}", 17: lambda d, x, y: f".SubEIN {d} {E(x)} {y}",
         26: lambda d, x, y: f".NegF {d} {x}", 27: lambda d, x, y: f".NegE {d} {x}",
         29: lambda d, x, y: f".AssertEqE {x} {y}", 30: lambda d, x, y: f".AssertEqEI {x} {E(y)}",
         31: lambda d, x, y: f".AssertNeE {x} {y}", 32: lambda d, x, y: f".AssertNeEI {x} {E(y)}",
         33: lambda d, x, y: f".DivEIN {d} {E(x)} {y}", 34: lambda d, x, y: f".AssertEqF {x} {y}",
         35: lambda d, x, y: f".AssertEqFI {x} {y}",
         36: lambda d, x, y: f".CircuitV2Ext2Felt ![{', '.join(str(d + i) for i in range(5))}] {x}",
         37: lambda d, x, y: ".ImmE {} ⟨{}⟩".format(d, ", ".join("1" if i == x else "0" for i in range(5)))}
for number, name in {5: "AddF", 6: "AddFI", 7: "AddE", 9: "AddEF", 10: "AddEFI", 12: "SubF", 13: "SubFI",
                     15: "SubE", 18: "SubEF", 19: "SubEFI", 20: "MulF", 21: "MulFI", 22: "MulE", 24: "MulEF",
                     25: "MulEFI", 28: "DivE"}.items():
    FORMS[number] = lambda d, x, y, name=name: f".{name} {d} {x} {y}"
for number, name in {8: "AddEI", 11: "AddEFFI", 16: "SubEI", 23: "MulEI"}.items():
    FORMS[number] = lambda d, x, y, name=name: f".{name} {d} {x} {E(y)}"


def words(text, width):
    """The words of a packed tree, in order. Leaves hold 256 words, and absent ones are zero."""
    leaves = [int(x, 16) for x in re.findall(r"\.leaf 0x([0-9a-f]+)", text)]
    return lambda i: (leaves[i // 256] >> (width * (i % 256))) % 2 ** width


def decode(body):
    """The trace of a certificate, read again from its tables without the generator: the operations
    and the register of each input node."""
    text = body[body.index("def trace : Trace where"):body.index("def zeroHints")]
    field = lambda name: text[text.index(f"  {name} := "):].split("\n  ", 1)[0] if name == "regs" else \
        re.search(rf"  {name} := (.*?)\n  \w+ := ", text, re.S).group(1)
    size = int(re.search(r"  size := (\d+)", text).group(1))
    consts = words(field("consts"), 32)
    regs = words(text[text.index("  regs := "):], 32)

    def table(name, count):
        value = field(name)
        bits = int(re.match(r"⟨(\d+), ", value).group(1))
        word = words(value, 8 + bits * count)
        return lambda i: (word(i) % 16, [(word(i) >> (8 + bits * j)) % 2 ** bits for j in range(count)])

    ops, nodes = table("ops", 3), table("nodes", 2)
    register = lambda i: consts(regs(i) // 64) if regs(i) % 64 in (1, 2) else regs(i) // 64
    out = []
    for i in range(size):
        form = regs(i) % 64
        if form > 2:
            _, (x, y, _) = ops(i)
            out.append(FORMS[form](register(i), register(x), register(y)))

    def source(n):
        code, (index, kind) = nodes(n)
        require(code == 1 and kind == 0, f"The node {n} is not a register")
        return index
    return out, source


def check_trace(name, body):
    """The trace is a part of the program, in order, and the data of the certificate is in the
    registers that the probe recorded as the openings, the output and the public values."""
    operations, source = decode(body)
    program = iter(line for part in PARTS[:4] for line in lines(OUT / f"{name}.{part}"))
    for operation in operations:
        require(any(line == operation for line in program), f"{name} lacks the operation {operation} of its trace")
    roles = [line.split() for line in lines(OUT / f"{name}.roles")]
    record = lambda tag: [list(map(int, r[1:])) for r in roles if r[0] == tag]
    number = len(chips(name)) // 2

    def registers(pattern, count=1):
        found = re.findall(pattern, body, re.M | re.S)
        require(len(found) == count, f"Unexpected certificate of {name} at {pattern}")
        return [[source(int(n)) for n in re.findall(r"\d+", x)] for x in found]
    openings = re.findall(r"^def opening\d+ : Openings Nat := ⟨(.*?)⟩", body, re.M | re.S)
    require(len(openings) == number, f"Unexpected openings of {name}")
    for i, opening in enumerate(openings):
        found = [[source(int(n)) for n in re.findall(r"\d+", x)] for x in re.findall(r"\[(.*?)\]", opening, re.S)]
        expected = [record(tag)[i] for tag in ("degree", "prep", "main", "prepFull", "mainFull")]
        require(found == expected, f"{name} opens chip {i} in other registers")
    for tag, field in [("numerator", "nums"), ("denominator", "dens"), ("publics", "publics")]:
        require(registers(rf"^  {field} := \[(.*?)\]") == record(tag), f"{name} has other registers for {tag}")
    samples = [r[0] for r in record("sample")]
    challenges = [registers(rf"^  {field} := (\d+)$")[0][0] for field in ("α", "folding")]
    after = [r[0] for r in roles].index("zerocheck")
    first = next(int(r[1]) for r in roles[after:] if r[0] == "sample")
    require(challenges == [samples[0], first], f"{name} uses other samples as its first challenges")


HEADER = """import Projects.Ziren.ZkmRecursionCore.Proofs.Equations.Shard
open zkm_recursion_core zkm_recursion_core.equations zkm_recursion_core.fraction Lib.StraightLine
open Proofs.Ziren.ZkmRecursionCore.Equations Proofs.Ziren.ZkmRecursionCore.Folder
set_option maxRecDepth 1000000
namespace zkm_recursion_core.equations.{name}

"""
FOOTER = """
end zkm_recursion_core.equations.{name}

#print axioms zkm_recursion_core.equations.{name}.native
"""


def lean(*args):
    return subprocess.run(["lake", "env", "lean", *args], cwd=ROOT, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, env=dict(os.environ, LEAN_NUM_THREADS="2"))


def certify(name):
    """Find the equations in the program. Returns the text of the certificate or the reason of a failure."""
    path = OUT / f"{name}.body"
    result = lean("--run", "tools/Equations.lean", str(OUT), name, PROGRAMS[name][0], str(path))
    return (path.read_text(), None) if result.returncode == 0 else (None, result.stdout)


def prove(name, body):
    """Kernel check of a certificate. Returns the output of Lean and whether it passed."""
    path = OUT / f"{name}.lean"
    space = name.replace(".", "_")
    path.write_text(HEADER.format(name=space) + body + FOOTER.format(name=space))
    result = lean("-DmaxHeartbeats=0", str(path))
    found = re.findall(r"\.native' depends on axioms: \[([^\]]*)\]", result.stdout)
    passed = result.returncode == 0 and len(found) == 1
    if passed:
        used = set(re.split(r",\s*", found[0]))
        require(used <= AXIOMS, f"The theorem on {name} depends on {sorted(used - AXIOMS)}")
    return result.stdout, passed


def check(name):
    body, failure = certify(name)
    require(failure is None, f"The program of {name} lacks an equation\n{failure}")
    check_trace(name, body)
    require("\ntheorem heights : certificate.Heights where" in body, f"The program of {name} does not read the heights")
    output, passed = prove(name, body)
    require(passed, f"The kernel rejects the certificate of {name}\n{output[:4000]}")
    return body


def main(args):
    toolchain()
    WORK.mkdir(exist_ok=True)
    names = [n for n, (_, default) in PROGRAMS.items() if args.all or default]
    with TemporaryDirectory(dir=WORK) as directory:
        repo = unpack_ziren(Path(directory))
        install(repo)
        extract(repo, names)
    found = {name: pins(name) for name in names}
    stored = json.loads((ROOT / PINS).read_text()) if (ROOT / PINS).exists() else {}
    if args.write:
        require(args.all, "Refresh the digests with --all")
        (ROOT / PINS).write_text(json.dumps(found, indent=1, sort_keys=True) + "\n")
        stored = found
    for name in names:
        require(stored.get(name) == found[name], f"The program of {name} changed. Review it with --all --write.")
    require(stored.keys() == PROGRAMS.keys(), "Stale digests. Review them with --all --write.")
    enumerated = shapes()
    if args.write:
        (ROOT / SHAPES).write_text(json.dumps(enumerated, indent=1, sort_keys=True) + "\n")
    require(json.loads((ROOT / SHAPES).read_text()) == enumerated, "The prover has other shapes. Review them with --all --write.")
    print(f"PASS the prover enumerates the shapes in {SHAPES.name}", flush=True)
    print(f"PASS the operations, registers and tables of {len(names)} shard proofs have the stored digests", flush=True)
    folders = json.loads((ROOT / FOLDERS).read_text())
    for name in names:
        if PROGRAMS[name][0] == "compress":
            check_segments(name)
        else:
            text = {c: (OUT / f"core.{c}.folder").read_text().split("\n", 1)[1] for c in found[name]["chips"]}
            require(all(sha256(t.encode()).hexdigest() == folders[c]["sha256"] for c, t in text.items()),
                    f"{name} has other tables than Generated/Folders.json")
    with ThreadPoolExecutor(args.workers) as pool:
        for name, job in {n: pool.submit(check, n) for n in names}.items():
            job.result()
            print(f"PASS the kernel proves that the program asserts the native equations of {name}", flush=True)
    rest = sorted(PROGRAMS.keys() - set(names))
    if rest:
        print(f"NOTE run with --all to prove it for {', '.join(rest)}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh the digests")
    parser.add_argument("--all", action="store_true", help="check the large programs too")
    parser.add_argument("--workers", type=int, default=2)
    main(parser.parse_args())
