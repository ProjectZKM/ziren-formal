"""Lean 4.35 runtime code generation was limited to 255 object fields.

Stage one data-only chip per Lean process. Keep the kernel, elaborator and
axiom checks active. The resulting module is for proofs and cannot provide
executable code for new definitions. Build tactic libraries normally.

Lean 4.37 compiles wider records. The staging stays so that the replayed
sources and the hashes in the receipts do not change.
"""
import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

CODEGEN = "Lean.compileDeclsRef.set (fun _ _ => pure ())"


def stage(text):
    """Insert a single command after imports. Keep all original lines intact."""
    lines = text.splitlines(keepends=True)
    imports = [i for i, line in enumerate(lines) if line.startswith("import ")]
    if not imports or CODEGEN in text:
        raise ValueError("Expected an unmodified Lean file with imports")
    lines.insert(imports[-1] + 1, f"\nrun_cmd {CODEGEN}\n")
    return "".join(lines)


def invoke(path):
    output = path.with_suffix(".olean")
    result = subprocess.run(["lean", "-o", output.name, path.name], cwd=path.parent,
                            env=dict(os.environ, LEAN_PATH=os.pathsep.join(
                                (str(path.parent), os.environ.get("LEAN_PATH", "")))),
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return result.returncode == 0 and output.is_file(), result.stdout


def check():
    """Compile a wide record, reimport the staged proof and reject a malformed kernel term."""
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        fields = "".join(f"  v{i} : Nat\n" for i in range(256))
        raw = ("import Lean\nset_option maxHeartbeats 0\nstructure W where\n" + fields
               + "theorem projected (w : W) : w.v255 = w.v255 := rfl\n")
        original = root / "Original.lean"
        original.write_text(raw)
        ok, log = invoke(original)
        # Lean 4.35 failed here with "constructor 'W.mk' has too many fields".
        if not ok or log.strip():
            raise RuntimeError("Expected Lean 4.37 to compile a 256-field record\n" + log)
        staged = root / "Staged.lean"
        staged.write_text(stage(raw))
        ok, log = invoke(staged)
        if not ok:
            raise RuntimeError(log)
        audit = root / "Audit.lean"
        audit.write_text("import Staged\n#print axioms projected\n")
        ok, log = invoke(audit)
        if not ok or "'projected' does not depend on any axioms" not in log:
            raise RuntimeError("The projection failed its axiom audit\n" + log)
        # Supply a deliberately ill-typed value directly to the kernel.
        # An elaboration diagnostic alone would not test the kernel.
        bad = root / "Rejected.lean"
        bad.write_text("import Lean\nrun_cmd do\n  " + CODEGEN + """
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl {
    name := `brokenProof
    levelParams := []
    type := Lean.mkConst ``False
    value := Lean.mkConst ``True.intro })
""")
        ok, log = invoke(bad)
        if ok or "(kernel) declaration type mismatch, 'brokenProof'" not in log:
            raise RuntimeError("Expected kernel rejection\n" + log)
        print("PASS wide record, proof-only reimport, axiom audit and kernel rejection")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="run compiler and kernel controls")
    parser.add_argument("source", type=Path, nargs="?")
    parser.add_argument("output", type=Path, nargs="?")
    args = parser.parse_args()
    if args.check:
        check()
    elif not args.source or not args.output or args.source.resolve() == args.output.resolve():
        parser.error("supply distinct source and output paths")
    else:
        args.output.write_text(stage(args.source.read_text()))
