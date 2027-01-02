"""Prove that the Normalize, Compose and Shrink programs assert the equations of the native shard
verifier.

The pinned Rust builds each program on a dummy proof. The probe writes the operations of LogUp, of the
zerocheck and of the jagged reduction and the registers of the proof. tools/Equations.lean finds
every step of the verifier equations in these operations and writes a certificate, and the Lean
kernel checks it. The operations, the certificates and the tables of the chips take tens of
megabytes and are not committed. Generated/Equations.json pins the digests of the operations, of
the registers and of the tables.

The default run checks one Normalize program and one child of a Compose program. With --all it
checks every program in PROGRAMS."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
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
}
# Shard proof, machine of its chips, and whether the default run checks it.
PROGRAMS = {
    "memory.1": ("core", True),
    "instructions.1": ("core", False),
    "compose1.1": ("compress", True),
    "compose2.1": ("compress", False),
    "compose2.2": ("compress", False),
    "shrink.1": ("compress", False),
}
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


def install(repo):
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
    env = dict(os.environ, CARGO_TARGET_DIR=str(WORK / "equations-target"), CARGO_PROFILE_DEV_DEBUG="0")
    with log.open("w") as stream:
        result = subprocess.run(["cargo", "run", "--locked", "-p", CIRCUIT.package, "--no-default-features",
                                 "--bin", NAME, "--", str(OUT), "sets", "tables", *arguments],
                                cwd=repo, env=env, stderr=stream, stdout=subprocess.PIPE, text=True)
    require(result.returncode == 0, f"Ziren extraction failed. See {log}")
    sets = {line for line in result.stdout.splitlines() if line}
    for program in programs:
        require(program not in NORMALIZE or NORMALIZE[program] in sets, f"No core shard has the chips of {program}")
    for line in log.read_text().splitlines():
        if line.startswith("PASS ") and not line.startswith("PASS the native"):
            print(line, flush=True)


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
    pinned = json.loads((ROOT / SEGMENTS).read_text())[program]["segments"]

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
         36: lambda d, x, y: f".CircuitV2Ext2Felt ![{', '.join(str(d + i) for i in range(5))}] {x}"}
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
