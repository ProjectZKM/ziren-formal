"""Require the syscall theorems to reject each change of an interaction, a definition or a claim."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import HERE, PROOFS, WORK, build, require

# Module, original text, replacement. The first group changes one generated definition the way
# a changed AIR or a changed public-values layout would. The second group changes a definition
# of the model or a claim.
INTERACTIONS = [
    # The row fetches another opcode.
    ("Extraction", "[w.v26, 30, w.v3,", "[w.v26, 31, w.v3,"),
    # The row fetches with the two argument registers exchanged.
    ("Extraction", "w.v3, w.v4, 0, 0, 0, w.v5,", "w.v3, w.v5, 0, 0, 0, w.v4,"),
    # The row sends a program counter eight bytes ahead.
    ("Extraction", "w.v27, 4 + w.v27]", "w.v27, 8 + w.v27]"),
    # The row receives the delayed program counter first.
    ("Extraction", "[w.v0, w.v1 + w.v2 * 65536, w.v26, w.v29]",
     "[w.v0, w.v1 + w.v2 * 65536, w.v29, w.v26]"),
    # The clock advances by four.
    ("Extraction", "[w.v0, 5 + w.v1 + w.v2 * 65536 + w.v28,",
     "[w.v0, 4 + w.v1 + w.v2 * 65536 + w.v28,"),
    # The row reads its first argument from the register of the second.
    ("Extraction", "[(1, [w.v0, w.v20, w.v4, w.v16,", "[(1, [w.v0, w.v20, w.v5, w.v16,"),
    # The row writes its result to the register of the first argument.
    ("Extraction", "(1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v11, w.v12, w.v13, w.v14])]",
     "(1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v4, w.v11, w.v12, w.v13, w.v14])]"),
    # The row returns the previous value of the result register.
    ("Extraction", "(1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v11, w.v12, w.v13, w.v14])]",
     "(1, [w.v0, 3 + w.v1 + w.v2 * 65536, w.v3, w.v7, w.v8, w.v9, w.v10])]"),
    # The Syscall tuple is sent for calls with the table byte only.
    ("Extraction", "(w.v9 + w.v31, [w.v0,", "(w.v9, [w.v0,"),
    # The Syscall tuple holds the identifier without the cycle byte.
    ("Extraction", "w.v7 + w.v8 * 256 + w.v28 * 65536,", "w.v7 + w.v8 * 256,"),
    # A halting row sends nothing on the CommitChain bus.
    ("Extraction", "def chainSend (w : Row) : F × List F :=\n  (w.v30 + w.v70,",
     "def chainSend (w : Row) : F × List F :=\n  (w.v70,"),
    # A halting row receives the index of the eighth word.
    ("Extraction", "w.v30 * 16 + w.v50 * 8", "w.v30 * 8 + w.v50 * 8"),
    # Both digests share their indices.
    ("Extraction", "w.v30 * 16 + w.v50 * 8 + w.v63", "w.v30 * 16 + w.v63"),
    # The Syscall tuple holds the halves of the second argument in the other order.
    ("Extraction", "w.v21 + w.v22 * 256, w.v23 + w.v24 * 256, w.v31])",
     "w.v23 + w.v24 * 256, w.v21 + w.v22 * 256, w.v31])"),
    # The SyscallResult tuple holds the previous value of the result register.
    ("Extraction", "w.v35 + w.v36 * 256, w.v37 + w.v38 * 256,",
     "w.v7 + w.v8 * 256, w.v9 + w.v10 * 256,"),
    # The row reads the exit code at another position.
    ("Extraction", "pv 42 = w.v196", "pv 41 = w.v196"),
    # The row reads two bytes of the committed value digest in the other order.
    ("Extraction", "pv 0 = w.v154 ∧ pv 1 = w.v155", "pv 1 = w.v154 ∧ pv 0 = w.v155"),
    # The public values send the delayed program counter first.
    ("Extraction", "[pv 44, pv 173, pv 40, pv 175]", "[pv 44, pv 173, pv 175, pv 40]"),
    # The exit code is at another position of the public values.
    ("Extraction", "def exitCode : ℕ := 42", "def exitCode : ℕ := 41"),
    # The deferred proofs digest has two elements in the other order.
    ("Extraction", "[32, 33, 34, 35, 36, 37, 38, 39]", "[33, 32, 34, 35, 36, 37, 38, 39]"),
]
CLAIMS = [
    # The exit code is the second argument.
    ("Calls", "(pv exitCode).val = (s.reg 4).toNat := by", "(pv exitCode).val = (s.reg 5).toNat := by"),
    # The committed word is the first argument.
    ("Calls", "Encodes (word.map pv) (s.reg 5)", "Encodes (word.map pv) (s.reg 4)"),
    # A Linux call leaves the code in the result register.
    ("Calls", "(ident c ≠ 3 → ident c ≠ 240 → ¬ Linux c → result = c)",
     "(ident c ≠ 3 → ident c ≠ 240 → result = c)"),
    # The row knows nine identifiers.
    ("Calls", "[0, 2, 3, 4, 16, 26, 27, 240, 241, 242]", "[0, 2, 3, 4, 16, 26, 240, 241, 242]"),
    # A call without the table byte may have a cycle byte.
    ("Calls", "(s.reg 2).toNat ∈ localCodes ∨", "ident (s.reg 2) = 0 ∨"),
    # A call with the table byte may have the identifier of a halt.
    ("Calls", "¬ Linux (s.reg 2) ∧ ident (s.reg 2) ∉ localCodes) := by",
     "¬ Linux (s.reg 2) ∧ ident (s.reg 2) ∈ localCodes) := by"),
    # A shard commits every word without a halt.
    ("Commit", "{c : Row × Isa.State} (member : c ∈ calls) (halts : Halts (c.2.reg 2)) :\n    ∀ i < 16",
     "{c : Row × Isa.State} (member : c ∈ calls) (halts : True) :\n    ∀ i < 16"),
    # A shard commits every word without the balance of the chain.
    ("Commit", "(balanced : Balanced (chainOf chainSend calls) (chainOf chainReceive calls))\n"
     "    {c : Row × Isa.State} (member : c ∈ calls) (halts : Halts (c.2.reg 2)) :\n    ∀ i < 16",
     "(balanced : Balanced (chainOf chainSend calls) (chainOf chainSend calls))\n"
     "    {c : Row × Isa.State} (member : c ∈ calls) (halts : Halts (c.2.reg 2)) :\n    ∀ i < 16"),
    # A shard that halts commits seventeen words.
    ("Commit", "∀ i < 16, ∃ r ∈ calls, Commits r.2 i := by", "∀ i < 17, ∃ r ∈ calls, Commits r.2 i := by"),
    # The clock ignores the cycle byte.
    ("Calls", "((t + 5 + cycles (s.reg 2) : ℕ) : F), pc', next']", "((t + 5 : ℕ) : F), pc', next']"),
    # A call with the table byte set sends the Linux flag.
    ("Calls", "(halves (s.reg 4) ++ halves (s.reg 5) ++ [0]))) ∧",
     "(halves (s.reg 4) ++ halves (s.reg 5) ++ [1]))) ∧"),
    # A halting call continues at address four.
    ("Model", "if Halts (s.reg 2) then 0 else s.pc + 4", "if Halts (s.reg 2) then 4 else s.pc + 4"),
    # A call continues two instructions ahead.
    ("Model", "if Halts (s.reg 2) then 0 else s.pc + 4", "if Halts (s.reg 2) then 0 else s.pc + 8"),
    # The executor form names the argument registers in the other order.
    ("Model", "⟨30, 2, 4, 5, false, false⟩", "⟨30, 2, 5, 4, false, false⟩"),
    # The identifier is one byte.
    ("Model", "def ident (c : Isa.W) : ℕ := c.toNat % 65536", "def ident (c : Isa.W) : ℕ := c.toNat % 256"),
    # A call in a delay slot needs no premise.
    ("Row", "sequential : ¬ Halts (s.reg 2) → s.nextPc = s.pc + 4", "sequential : True"),
    # The rows are ordered without a growing timestamp.
    ("Shard", "(grows : ∀ row ∈ rows, timestamp (receive row) < timestamp (send row))",
     "(grows : ∀ row ∈ rows, timestamp (receive row) ≤ timestamp (send row))"),
    # The timestamp of a row grows by more than five.
    ("Shard", "timestamp (stateReceive w) < timestamp (stateSend w)",
     "timestamp (stateReceive w) + 5 < timestamp (stateSend w)"),
]
# Each module with the modules that import it, in build order.
AFFECTED = {"Extraction": ["Extraction", "Row", "Calls", "Shard", "Commit", "Examples"],
            "Model": ["Model", "Row", "Calls", "Shard", "Commit", "Examples"],
            "Row": ["Row", "Calls", "Shard", "Commit", "Examples"],
            "Calls": ["Calls", "Shard", "Commit", "Examples"], "Shard": ["Shard"],
            "Commit": ["Commit", "Examples"]}


def compiles(stage, env, module):
    path = PROOFS / module
    return subprocess.run(["lean", "-o", f"{path}.olean", f"{path}.lean"], cwd=stage, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT).returncode == 0


def rejected(stage, env, module, old, new):
    """Compile the changed module and the modules that import it. One of them must fail."""
    path = stage / PROOFS / f"{module}.lean"
    original = (HERE / f"{module}.lean").read_text()
    require(old in original, f"Missing text {old!r} in {module}")
    path.write_text(original.replace(old, new, 1))
    built, failed = [], None
    for name in AFFECTED[module]:
        if not compiles(stage, env, name):
            failed = name
            break
        built.append(name)
    path.write_text(original)
    for name in built:
        require(compiles(stage, env, name), f"Cannot restore {name}")
    return failed


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        stage = Path(directory)
        env, _ = build(stage, False)
        for module, old, new in INTERACTIONS + CLAIMS:
            failed = rejected(stage, env, module, old, new)
            require(failed, f"Accepted {new!r} in {module}")
            print(f"PASS {failed} rejects {new!r}", flush=True)
    print(f"PASS {len(INTERACTIONS)} changed definitions and {len(CLAIMS)} changed claims rejected")
