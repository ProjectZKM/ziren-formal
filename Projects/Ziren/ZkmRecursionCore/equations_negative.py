"""Require the search for the verifier equations to fail on changed verifiers, and the kernel to reject
changed certificates."""
from hashlib import sha256
from pathlib import Path
import re
import shutil
from tempfile import TemporaryDirectory

from equations import OUT, SOURCE, WORK, certify, check_trace, extract, install, prove, require, toolchain, unpack_ziren

# The certificates of the first are changed. The constraints of its chips vanish on the zero row, so
# the verifier is changed for the second, where they do not.
NAME, CHILD = "memory.1", "compose1.1"
ASSERT = "the program does not assert"
# What the changed verifier does, its file, a text that occurs once, the new text, and the failure. The
# public values have lookups in Normalize only.
PUBLIC = "adds the received lookups of the public values"
VERIFIERS = [
    ("drops the padding term of the constraints", "zerocheck.rs",
     "ce_sym - pra_sym * geq_val;", "{ let _ = geq_val; let _ = pra_sym; ce_sym };", ASSERT),
    ("folds the constraints of the opened row with the chip challenge", "zerocheck.rs",
     "Self::eval_constraints_jagged(builder, chip, opening, alpha, public_values);",
     "Self::eval_constraints_jagged(builder, chip, opening, lambda, public_values);", ASSERT),
    ("does not compare the zerocheck value with the sumcheck", "zerocheck.rs",
     "builder.assert_ext_eq(rlc_eval, zerocheck_proof.point_and_eval.1);", "", ASSERT),
    ("batches the openings from the power zero", "zerocheck.rs",
     "            .skip(1)\n            .take(max_elements)", "            .skip(0)\n            .take(max_elements)", ASSERT),
    ("drops the mask of the lookup denominators", "logup_gkr.rs",
     "real_denominator + (SymbolicExt::ONE - padding_denominator) * geq_eval;",
     "{ let _ = padding_denominator; real_denominator };", ASSERT),
    ("accepts a zero denominator of the LogUp output", "logup_gkr.rs",
     "        builder.assert_ext_ne(*d, SymbolicExt::<C::F, C::EF>::ZERO);\n", "", ASSERT),
    ("does not compare the LogUp output with the public values", "logup_gkr.rs",
     "    builder.assert_ext_eq(local_sum, cumulative_sum);\n",
     "    let _ = (local_sum, cumulative_sum);\n", ASSERT),
    ("does not close the jagged reduction", "recursive_jagged_pcs.rs",
     "        builder.assert_ext_eq(lhs, sumcheck_proof.point_and_eval.1);\n\n        let evaluation_point",
     "        let _ = lhs;\n\n        let evaluation_point", ASSERT),
    ("observes the height with its bits in the opposite order", "shard.rs",
     "builder.eval(*bit + acc * two);", "builder.eval(*bit * two + acc);", "a shape of the proof does not fit"),
    (PUBLIC, "public_values_folder.rs",
     "self.local_interaction_digest -= digest;", "self.local_interaction_digest += digest;", ASSERT),
]


# Changes of the builder that splits the observed heights of Shrink into limbs. Each must leave a
# height without a bound limb, so that no certificate reads the heights. The first removes the
# additions that bind the limbs, which gives the builder of Ziren 0d7c47dc.
BUILDER = "crates/recursion/compiler/src/circuit/builder.rs"
UNBOUND = "414071688455f33e77e6ec3ddc704317ab71226bb525cf22f59d8ea41306ca4c"
BIND = "                self.assert_ext_eq(reconstructed_ext, ext);\n"
LIMBS = [
    ("binds no limb", lambda t: t[:t.index(BIND) + len(BIND)] + t[t.index("            }\n        }\n\n        felts\n"):]),
    ("binds the first four limbs only", lambda t: t.replace("for pair in felts.chunks(2) {", "for pair in felts[..4].chunks(2) {")),
    ("binds the first limb of each pair twice", lambda t: t.replace("pair[0], pair[pair.len() - 1]", "pair[0], pair[0]")),
    ("multiplies each limb with the next coordinate", lambda t: t.replace("C::EF::ith_basis_element(i)", "C::EF::ith_basis_element((i + 1) % D)")),
]
SPLIT = "the program does not split"


def once(text, pattern, change, what):
    """Apply a change to the one place that matches."""
    found = list(re.finditer(pattern, text, re.M | re.S))
    require(len(found) == 1, f"Cannot place the change of {what}")
    start, end = found[0].span(1)
    return text[:start] + change(found[0].group(1)) + text[end:]


def digit(at):
    """Another hexadecimal digit at a position from the right, where the words of small entries lie."""
    def change(x):
        i = len(x) - at
        return x[:i] + ("1" if x[i] != "1" else "2") + x[i + 1:]
    return change


# What is changed in the certificate, where, and how.
CERTIFICATES = [
    ("the node of an operation", r"^  ops := .*?\.leaf 0x([0-9a-f]+)\)", digit(2000)),
    ("the register or the kind of an operation", r"^  regs := .*?\.leaf 0x([0-9a-f]+)\)", digit(1500)),
    ("the folding challenge", r"^  folding := (\d+)$", lambda x: str(int(x) + 1)),
    ("a hint of the zerocheck", r"^def zeroHints : Consts := .*?\.leaf 0x([0-9a-f]+)\)", digit(800)),
    ("the digest of the public values", r"^  digest := (\d+)$", lambda x: str(int(x) + 1)),
]


def main():
    toolchain()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        repo = unpack_ziren(Path(directory))
        install(repo)
        extract(repo, [NAME])
        body, failure = certify(NAME)
        require(failure is None, f"The pinned verifier fails\n{failure}")
        tables = Path(directory) / "pinned"
        shutil.copytree(OUT, tables)
        for name, file, before, after, reason in VERIFIERS:
            path = repo / SOURCE / file
            text = path.read_text()
            require(text.count(before) == 1, f"Cannot place the change that {name}")
            path.write_text(text.replace(before, after))
            proof = NAME if name == PUBLIC else CHILD
            extract(repo, [proof])
            path.write_text(text)
            _, failure = certify(proof)
            require(failure is not None and reason in failure, f"The equations survive a verifier that {name}\n{failure}")
            print(f"PASS no certificate for a verifier that {name}", flush=True)
        path = repo / BUILDER
        text = path.read_text()
        for name, change in LIMBS:
            changed = change(text)
            require(changed != text, f"Cannot place the change that {name}")
            if name == LIMBS[0][0]:
                require(sha256(changed.encode()).hexdigest() == UNBOUND, "The builder without the bound limbs changed")
            path.write_text(changed)
            extract(repo, ["shrink.1"])
            path.write_text(text)
            _, failure = certify("shrink.1")
            require(failure is not None and SPLIT in failure, f"Shrink reads its heights from a builder that {name}\n{failure}")
            print(f"PASS no heights of Shrink from a builder that {name}", flush=True)
        shutil.rmtree(OUT)
        shutil.copytree(tables, OUT)
    for name, pattern, change in CERTIFICATES:
        output, passed = prove(NAME, once(body, pattern, change, name))
        require(not passed and "error" in output, f"The kernel accepts a certificate with another value of {name}")
        print(f"PASS the kernel rejects a certificate that changes {name}", flush=True)
    # An operation of the trace that the program lacks is found by the comparison with the program.
    logup = OUT / f"{NAME}.logup"
    lines = logup.read_text().splitlines()
    last = max(i for i, line in enumerate(lines) if line.startswith(".AssertEqE "))
    logup.write_text("\n".join(lines[:last] + lines[last + 1:]) + "\n")
    try:
        check_trace(NAME, body)
    except SystemExit:
        print("PASS the comparison rejects a trace with an assertion that the program lacks", flush=True)
        return
    require(False, "The comparison accepts an operation that the program lacks")


if __name__ == "__main__":
    main()
