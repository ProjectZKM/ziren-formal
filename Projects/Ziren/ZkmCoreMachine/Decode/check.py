"""Check the decoder slice and the table model against the pinned source and audit the proofs."""
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import tomllib

sys.path.insert(0, str(Path(__file__).resolve().parent))
import pinned
from pinned import (HERE, ROOT, WORK, check_generated, check_models, require, slice_source,
                    unpack)

MODULE = ".".join(HERE.relative_to(ROOT).parts)
PROOFS = ["Fields", "Executor", "Table"]
THEOREMS = 138
# A change of a pinned Rust line must be caught by the registry.
SOURCE_MUTATIONS = [
    (pinned.EXECUTOR + "/instruction.rs",
     "(0b000000, 0b100010) => Ok(Self::new(Opcode::SUB, rd, rs, rt, false, false)),",
     "(0b000000, 0b100010) => Ok(Self::new(Opcode::ADD, rd, rs, rt, false, false)),"),
    (pinned.EXECUTOR + "/instruction.rs", "let rs = ((insn >> 21) & 0x1F)",
     "let rs = ((insn >> 20) & 0x1F)"),
    (pinned.EXECUTOR + "/instruction.rs", "} else if rt == 0x11 && rs == 0 {",
     "} else if rt == 0x11 {"),
    (pinned.EXECUTOR + "/opcode.rs", "    SLL = 9,   // SLL", "    SLL = 10,  // SLL"),
    (pinned.EXECUTOR + "/utils.rs", "    let is_signed = (value >> (N - 1)) != 0;",
     "    let is_signed = (value >> N) != 0;"),
    (pinned.EXECUTOR + "/opcode.rs", "        F::from_u32(self as u32)",
     "        F::from_u32(self as u32 + 1)"),
    (pinned.MACHINE + "/instruction.rs",
     "        self.opcode = instruction.opcode.as_field::<F>();",
     "        self.opcode = F::ZERO;"),
    (pinned.MACHINE + "/program/mod.rs",
     "                        let pc = program.pc_base + (idx as u32 * 4);",
     "                        let pc = program.pc_base + (idx as u32 * 8);"),
    (pinned.PCS + "/word.rs", "        Word(value.to_le_bytes().map(F::from_u8))",
     "        Word(value.to_be_bytes().map(F::from_u8))"),
    (pinned.EXECUTOR + "/program.rs",
     "                Instruction::decode_from(*word).map_err(|err| {",
     "                Instruction::decode_from(*word ^ 1).map_err(|err| {"),
]


def sources(repo):
    slice_source(repo)
    return check_models(repo)


def rejected(repo):
    """Each changed Rust line is refused by the registry of the slice or of the models."""
    for file, before, after in SOURCE_MUTATIONS:
        path = repo / file
        text = path.read_text()
        require(text.count(before) == 1, f"Ambiguous source mutation {before!r}")
        path.write_text(text.replace(before, after))
        try:
            sources(repo)
        except SystemExit:
            pass
        else:
            raise SystemExit(f"The registry accepted a changed source line {after!r}")
        finally:
            path.write_text(text)
    sources(repo)
    return len(SOURCE_MUTATIONS)


def theorems():
    names = [name for module in PROOFS for name in
             re.findall(r"^(?:@\[simp\] )?theorem ([\w.]+)",
                        (HERE / f"{module}.lean").read_text(), re.M)]
    require(len(names) == len(set(names)) == THEOREMS,
            f"Review the theorem count {len(names)}")
    return [f"ZirenDet.Decode.{name}" for name in names]


def audit(stage):
    """Every theorem of the component uses only the project axioms."""
    for module in PROOFS:
        body = (HERE / f"{module}.lean").read_text()
        require(not re.search(r"\b(sorry|admit|axiom|opaque|unsafe|native_decide)\b", body),
                f"Unproved declaration in {module}")
    names = theorems()
    path = stage / "DecodeAudit.lean"
    path.write_text(f"import {MODULE}.Table\n" + "".join(f"#print axioms {n}\n" for n in names))
    output = subprocess.run(["lean", path], cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            check=True).stdout
    allowed = set(tomllib.loads((ROOT / "claims.toml").read_text())["allowed_axioms"])
    entries = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", output, re.M)
    entries += [(name, "") for name in
                re.findall(r"^'([^']+)' does not depend on any axioms$", output, re.M)]
    require(len(entries) == len(names) and set(dict(entries)) == set(names),
            "Incomplete decoder audit")
    for name, axioms in entries:
        extra = {a.strip() for a in axioms.split(",") if axioms} - allowed
        require(not extra, f"Unexpected axioms in {name} {sorted(extra)}")
    return len(names)


def main():
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        stage = Path(directory)
        repo = unpack(stage / "source")
        models = sources(repo)
        generated = check_generated()
        print(f"PASS {len(pinned.SLICE)} slice ranges, {models} model ranges and {generated} "
              "stored Hax modules have their registered digests", flush=True)
        print(f"PASS {rejected(repo)} changed source lines rejected", flush=True)
        count = audit(stage)
    print(f"PASS {count} decoder and Program table theorems with the project axioms")


if __name__ == "__main__":
    main()
