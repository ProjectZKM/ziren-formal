"""Check that the recursion programs verify the chips of the native machine and skip no lookup and no
constraint. This is a test on dummy proofs of every chip set of a core shard and of every program.

The probe is built with a record of the chips, lookups and constraints in the pinned verifier. It has
a target directory of its own, so no other check can reuse that build."""
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent / "extractor"))
from render import HERE
from probe import run, unpack_ziren
from sources import CIRCUIT, WORK, require
from check import toolchain

SOURCE = Path(CIRCUIT.directory) / "src"
NAME = "formal-chipsets"
# File, text that occurs once, and the text with the record.
LOG = "crate::formal_log::"
RECORDS = [
    ("lib.rs", "pub mod zerocheck;\n", "pub mod zerocheck;\npub mod formal_log;\n"),
    ("constraint_folder.rs", "        let x: SymbolicExt<C::F, C::EF> = x.into();\n",
     f"        let x: SymbolicExt<C::F, C::EF> = x.into();\n        {LOG}constraint();\n"),
    ("shard.rs", "        let name_bytes = name.as_bytes();\n",
     f"        {LOG}push({LOG}Event::Observe(name.clone()));\n        let name_bytes = name.as_bytes();\n"),
    ("logup_gkr.rs", "            let (real_numerator, real_denominator) = interaction\n",
     f"            {LOG}push({LOG}Event::Lookup(\n                chip.name(), is_send, "
     "interaction.argument_index(), interaction.values.len(),\n            ));\n"
     "            let (real_numerator, real_denominator) = interaction\n"),
    ("zerocheck.rs", "        let preprocessed_row: Vec<SymbolicExt<C::F, C::EF>> =\n",
     f"        {LOG}push({LOG}Event::Fold(chip.name(), false, 0));\n"
     "        let preprocessed_row: Vec<SymbolicExt<C::F, C::EF>> =\n"),
    ("zerocheck.rs", "        let main_width = chip.width();\n",
     f"        {LOG}push({LOG}Event::Fold(chip.name(), true, 0));\n"
     "        let main_width = chip.width();\n"),
]
# Changes of the pinned verifiers and of their callers that the comparison must notice.
CHANGES = [
    ("the recursive verifier skips the received lookups", "logup_gkr.rs",
     "        for (interaction, is_send) in\n            chip.sends().iter().map(|s| (s, true))"
     ".chain(chip.receives().iter().map(|r| (r, false)))\n",
     "        for (interaction, is_send) in chip.sends().iter().map(|s| (s, true))\n"),
    ("the recursive verifier folds no constraint of one chip", "zerocheck.rs",
     "            _marker: PhantomData,\n        };\n        chip.eval(&mut folder);\n        builder.eval(folder.accumulator)\n"
     "    }\n\n    /// Zero `local_cumulative_sum`",
     "            _marker: PhantomData,\n        };\n        if chip.name() != \"AddSub\" {\n"
     "            chip.eval(&mut folder);\n        }\n        builder.eval(folder.accumulator)\n"
     "    }\n\n    /// Zero `local_cumulative_sum`"),
]


def install(repo):
    for file, before, after in RECORDS:
        path = repo / SOURCE / file
        text = path.read_text()
        require(text.count(before) == 1, f"Cannot place the record {before.strip()!r} in {file}")
        path.write_text(text.replace(before, after))
    shutil.copyfile(HERE / "chipset_log.rs", repo / SOURCE / "formal_log.rs")


def build(repo, rejection=None):
    folder = repo / SOURCE / "bin" / NAME
    folder.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "chipsets.rs", folder / "main.rs")
    work = WORK / "chipsets"
    work.mkdir(exist_ok=True)
    run(repo, CIRCUIT.package, NAME, work=work, rejection=rejection)


def main():
    toolchain()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        repo = unpack_ziren(Path(directory))
        install(repo)
        build(repo)
        for name, file, before, after in CHANGES:
            path = repo / SOURCE / file
            text = path.read_text()
            require(text.count(before) == 1, f"Cannot place the change that {name}")
            path.write_text(text.replace(before, after))
            build(repo, rejection="where the native verifier covers")
            path.write_text(text)
            print(f"PASS the comparison notices that {name}", flush=True)


if __name__ == "__main__":
    main()
