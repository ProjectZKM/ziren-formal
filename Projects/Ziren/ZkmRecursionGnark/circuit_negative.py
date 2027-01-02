"""Require the check of the whole outer circuit to fail on changed verifiers and on changed extractions."""
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from circuit import CIRCUIT, OUT, WORK, equations, examine, extract, install, require, tool, unpack_ziren

SOURCE = Path(CIRCUIT.directory) / "src"
EQUATION, PART = "The circuit lacks an equation", "main commitment: operation"
ENDS, LAYOUT = "public values and public inputs: operation", "The circuit lacks a part of the layout"
# What the changed verifier does, its file, a text that occurs once, the new text, and the failure.
VERIFIERS = [
    ("does not compare the zerocheck value with the sumcheck", "zerocheck.rs",
     "builder.assert_ext_eq(rlc_eval, zerocheck_proof.point_and_eval.1);", "", EQUATION),
    ("does not compare the observed commitment with the opened root", "machine/wrap.rs",
     "builder.assert_felt_eq(*limb, *observed);", "let _ = (limb, observed);", PART),
    ("gives two bits of a commitment limb the same weight", "challenger.rs",
     "builder.eval(result + C::F::from_u64(1 << j));", "builder.eval(result + C::F::from_u64(1 << (j % 63)));", PART),
    ("does not compare the preprocessed root with the key", "shard_level_witness.rs",
     "            builder,\n            original_commitments[0],\n            key_cap,",
     "            builder,\n            key_cap,\n            key_cap,", PART),
    ("does not compare the opened degrees with the heights", "hash.rs",
     "builder.assert_felt_eq(acc, opened_felt);", "let _ = (acc, opened_felt);", LAYOUT),
    ("accepts an incomplete proof", "machine/wrap.rs",
     "builder.assert_felt_eq(inner.is_complete, C::F::ONE);",
     "builder.assert_felt_eq(inner.is_complete, inner.is_complete);", None),
    ("leaves the exit code out of the root digest", "machine/public_values.rs",
     "        .chain(core::iter::once(public_values.exit_code))\n        .chain(public_values.vk_root)",
     "        .chain(public_values.vk_root)\n        .chain(core::iter::once(public_values.exit_code))", ENDS),
    ("packs the digest of the key in the base 2^30", "utils.rs",
     "builder.constant(C::N::from_u32(1 << 31));", "builder.constant(C::N::from_u32(1 << 30));", ENDS),
]


FAILURES = []


def rejects(what, reason, action):
    try:
        action()
    except SystemExit as error:
        if reason is None or reason in str(error):
            print(f"PASS rejected: {what}", flush=True)
            return
        FAILURES.append(f"{what}: unexpected failure\n{error}")
    else:
        FAILURES.append(f"Accepted: {what}")
    print(FAILURES[-1], flush=True)


def edit(name, change):
    """Apply a change to the lines of an extracted file, and return the function that restores it."""
    path = OUT / name
    text = path.read_text()
    path.write_text("\n".join(change(text.splitlines())) + "\n")
    return lambda: path.write_text(text)


def main():
    equations.toolchain()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        repo = unpack_ziren(Path(directory))
        install(repo)
        extract(repo)
        examine()
        pinned = Path(directory) / "pinned"
        shutil.copytree(OUT, pinned)
        for name, file, before, after, reason in VERIFIERS:
            path = repo / SOURCE / file
            text = path.read_text()
            require(text.count(before) == 1, f"Cannot place the change that {name}")
            path.write_text(text.replace(before, after))
            extract(repo)
            path.write_text(text)
            rejects(f"a verifier that {name}", reason, examine)
        shutil.rmtree(OUT)
        shutil.copytree(pinned, OUT)
    # The model of the backend differs from another list of opcodes.
    restore = edit("outer.constraints", lambda ls: [*ls[:1000], ls[1001], ls[1000], *ls[1002:]])
    rejects("two exchanged opcodes", "the model emits",
            lambda: tool("emit", OUT / "outer.ops", OUT / "outer.constraints", OUT / "outer.next"))
    restore()
    # A later assignment of a name that the certificate or a part reads.
    carries = lambda: tool("carries", OUT / "outer.ops", OUT / "trace.ops", OUT / "trace.images")
    parts = lambda: tool("parts", OUT / "outer.ops", OUT / "outer.layout")
    last = (OUT / "trace.images").read_text().splitlines()[-1].split(" ")[1]
    restore = edit("outer.ops", lambda ls: [*ls, f".ImmE {last} ⟨0, 0, 0, 0, 0⟩"])
    rejects("a later assignment of a variable of the certificate", "assigned later", carries)
    restore()
    complete = (OUT / "outer.layout").read_text().split(" ")[9]
    restore = edit("outer.ops", lambda ls: [*ls, f".ImmF {complete} 1"])
    rejects("a later assignment of the completion flag", "a name is assigned later", parts)
    restore()
    require(not FAILURES, "\n".join(FAILURES))


if __name__ == "__main__":
    main()
