"""Compare the tape models with the pinned Rust and reject altered sources."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "extractor"))
import bitcoin
import builder
import gates
import library
import translate
from sources import ROOT, WORK, require

COMPONENT = HERE.relative_to(ROOT)
PROOF = COMPONENT / "Proofs/Gates.lean"
# Each source change must break the comparison for the named gadget.
MUTATIONS = [
    ("full adder carry", "let yc = b.xor_wire(y, c);", "let yc = b.xor_wire(y, x);", "add_match"),
    ("subtraction carry", "let mut carry = one;", "let mut carry = b.zero();", "sub_match"),
    ("prime comparison", "let comp = (1u128 << width) - c;",
     "let comp = (1u128 << width) - c + 1;", "canonical_match"),
    ("modular folding", "from.push(24 + k, w);", "from.push(23 + k, w);", "mul_match"),
    ("zero test", "b.or_wire(c[0], c[1])", "b.and_wire(c[0], c[1])", "zero_match"),
]


# Changes to the tower and Blake3 gadgets, with the theorem that must reject them.
LIBRARY_MUTATIONS = [
    ("tower product", "tower.rs", "let lo = add(b, &z0, &z2);", "let lo = add(b, &z0, &z1);",
     library.TOWER, "Tower", "product_match"),
    ("tower square", "tower.rs", "let hi = mul_alpha(b, &a1_sq);", "let hi = mul_alpha(b, &a0_sq);",
     library.TOWER, "Tower", "square_match"),
    ("Blake3 rotation", "mix.rs", "state[d] = rotate_right_u32(xor_u32(bld, state[d], state[a]), 8);",
     "state[d] = rotate_right_u32(xor_u32(bld, state[d], state[a]), 9);",
     library.BLAKE, "Mixer", "mixer_match"),
    ("Blake3 permutation", "compress.rs", "[2, 6, 3, 10,", "[2, 6, 10, 3,", library.BLAKE, "Mixer", "schedule_match"),
]
# Changes to the translator and its analyses. The recorded circuits must differ.
TRANSLATOR_MUTATIONS = [
    ("check conjunction", "ok = b.and_wire(ok, c);", "ok = b.or_wire(ok, c);"),
    ("byte check", "checks.push(is_zero(b, &w[8..]));", "checks.push(is_zero(b, &w[9..]));"),
    ("selector check", "checks.push(is_zero(b, &w[1..]));", "checks.push(is_zero(b, &w[2..]));"),
    ("selection order", "outs.push(mux_words(b, s, &x, &y));", "outs.push(mux_words(b, s, &y, &x));"),
    ("inverse check", "checks.push(not(b, z));\n                    outs.push(inverse(b, &x));",
     "checks.push(z);\n                    outs.push(inverse(b, &x));"),
    ("padding check", "if !past.is_empty() {", "if past.is_empty() {"),
    ("Merkle order", "left.chunks(8).chain(right.chunks(8))", "right.chunks(8).chain(left.chunks(8))"),
    ("bit matrix", "rows.iter().map(|r| r[v]).collect();", "rows.iter().rev().map(|r| r[v]).collect();"),
    ("byte split", "x[8 * i..8 * i + 8].to_vec();", "x[8 * i..8 * i + 7].to_vec();"),
    ("canonical flag", "canonical[next as usize] = true;", "canonical[next as usize] = false;"),
    ("liveness of conditions", "let pure = matches!(\n            op,\n            TOp::Input(_)",
     "let pure = matches!(\n            op,\n            TOp::FromBytes(_) | TOp::Input(_)"),
    ("liveness of reads", "needed[v as usize] = true;", "needed[v as usize] = k % 2 == 0;"),
    ("byte inference", "if is_byte(y, &forced) {", "if !is_byte(y, &forced) {"),
    ("selector inference", "} else if used[i] && selector_only[i] {", "} else if used[i] {"),
    ("KoalaBear width", "} else if kb_read[v] {", "} else if !kb_read[v] {"),
]


def errors(stage, env, text, module=gates.MODULE, proof=PROOF):
    """Lines with a diagnostic when a proof module reads the given generated module."""
    model = stage / module
    model.write_text(text)
    # The staged tree may link to the real build output, which must stay intact.
    model.with_suffix(".olean").unlink(missing_ok=True)
    subprocess.run(["lean", "-o", model.with_suffix(".olean"), model], cwd=stage, env=env, check=True)
    proc = subprocess.run(["lean", proof], cwd=stage, env=env, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    found = [int(n) for n in re.findall(rf"^{re.escape(str(proof))}:(\d+):\d+: error", proc.stdout, re.M)]
    require((proc.returncode != 0) == bool(found), "Unexpected Lean output\n" + proc.stdout)
    return found


def stage_modules(root, proofs):
    """An import tree that prefers staged copies over the built modules."""
    for module, proof in proofs:
        for path in (module, proof):
            (root / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(ROOT / proof, root / proof)
    # Lean takes a library from the first path that contains it, so add its other modules.
    built = ROOT / ".lake/build/lib/lean/Projects"
    for olean in built.rglob("*.olean*"):
        if olean.suffix == ".hash":
            continue
        target = root / "Projects" / olean.relative_to(built)
        target.parent.mkdir(parents=True, exist_ok=True)
        if not target.exists():
            target.symlink_to(olean)
    return dict(os.environ, LEAN_PATH=os.pathsep.join((str(root), os.environ["LEAN_PATH"])))


def rejects(proof, name, found):
    """Whether a diagnostic lies inside the named theorem."""
    lines = (ROOT / proof).read_text().splitlines()
    start, = [n for n, s in enumerate(lines, 1) if s.startswith(f"theorem {name} ")]
    stop = next(n for n, s in enumerate(lines, 1) if n > start and (not s or s.startswith("theorem ")))
    return any(start <= n < stop for n in found)


def alter(files, name, before, after):
    require(files[name].count(before) == 1, f"Cannot identify the altered fragment {before}")
    return dict(files, **{name: files[name].replace(before, after)})


def check_library(tmp):
    texts = library.extract_library(tmp)
    for module, text in texts.items():
        require((ROOT / module).read_text() == text, f"Stale {module.name}")
    print("PASS tower, inversion and Blake3 gadgets match the Rust source", flush=True)
    proofs = {name: COMPONENT / "Proofs" / f"{name}.lean" for name in ("Tower", "Mixer")}
    stage = tmp / "library-stage"
    env = stage_modules(stage, [(library.TOWER, proofs["Tower"]), (library.BLAKE, proofs["Mixer"])])
    files = library.slices()
    for i, (name, file, before, after, module, proof, theorem) in enumerate(LIBRARY_MUTATIONS):
        work = tmp / f"library{i}"
        rows = library.record(work, alter(files, file, before, after), native=False)
        if theorem != "schedule_match":
            native = subprocess.run([work / "probe"], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
            require(native.returncode != 0 and "panicked" in native.stderr,
                    f"The native cases accept the altered {name}")
        found = errors(stage, env, library.render(library.parse(rows, cases=0))[module], module, proofs[proof])
        require(rejects(proofs[proof], theorem, found), f"Expected {theorem} to reject the {name}")
        print(f"PASS altered {name} rejected by {theorem}", flush=True)


def check_translator(tmp):
    text, probe = translate.extract_cases(tmp)
    require((ROOT / translate.MODULE).read_text() == text, "Stale translator cases")
    print(f"PASS {translate.CHOSEN} recorded translations match the Rust source", flush=True)
    translate.compare(tmp, probe)
    files = translate.slices()
    first = None
    for i, (name, before, after) in enumerate(TRANSLATOR_MUTATIONS):
        changed = alter(files, "translator.rs", before, after)
        altered = translate.compile_probe(tmp / f"translator{i}", changed)
        proc = subprocess.run([altered, "chosen"], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if proc.returncode:
            require("panicked" in proc.stderr, f"Unexpected failure of the altered {name}")
        else:
            other = translate.render(translate.parse(proc.stdout.splitlines(), translate.CHOSEN))
            require(other != text, f"The recorded tapes accept the altered {name}")
            first = first or (name, other)
        print(f"PASS altered {name} changes a recorded circuit", flush=True)
    # The Lean comparison itself must fail on an altered recording.
    proof = COMPONENT / "Proofs/Cases.lean"
    stage = tmp / "translator-stage"
    env = stage_modules(stage, [(translate.MODULE, proof)])
    found = errors(stage, env, first[1], translate.MODULE, proof)
    require(rejects(proof, "translator_match", found), "translator_match accepts an altered recording")
    print(f"PASS altered {first[0]} rejected by translator_match", flush=True)


def main():
    WORK.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        tmp = Path(tmp)
        require((ROOT / bitcoin.MODULE).read_text() == bitcoin.extract_tape(tmp), "Stale tape extraction")
        require((ROOT / builder.MODULE).read_text() == builder.extract_rules(tmp), "Stale folding rules")
        text = gates.extract_gates(tmp)
        require((ROOT / gates.MODULE).read_text() == text, "Stale gate extraction")
        print(f"PASS 48 tape rules, 30 folding rules and {len(gates.NAMES)} recorded gadgets match the Rust source",
              flush=True)

        stage = tmp / "stage"
        env = stage_modules(stage, [(gates.MODULE, PROOF)])
        require(not errors(stage, env, text), "The unmodified gates fail in the staged copy")
        files = gates.slices()
        for i, (name, before, after, theorem) in enumerate(MUTATIONS):
            changed = alter(files, "gates.rs", before, after)
            work = tmp / f"mutation{i}"
            rows = gates.record(work, changed, native=False)
            native = subprocess.run([work / "probe"], stdout=subprocess.DEVNULL,
                                    stderr=subprocess.PIPE, text=True)
            require(native.returncode != 0 and "panicked" in native.stderr,
                    f"The native cases accept the altered {name}")
            found = errors(stage, env, gates.render(gates.parse(rows, cases=0)))
            require(rejects(PROOF, theorem, found),
                    f"Expected {theorem} to reject the {name}, found lines {found}")
            print(f"PASS altered {name} rejected by {theorem} and the native cases", flush=True)

        check_library(tmp)
        check_translator(tmp)


if __name__ == "__main__":
    main()
