"""Require the receiver theorems to reject each change of an interaction, a model or a claim."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import HERE, PROOFS, WORK, build, require

# Module, original text, replacement. The first group changes one generated definition the way a
# changed AIR would. The second group changes a definition of the model or a claim.
INTERACTIONS = [
    # The SyscallCore row exchanges the halves of the first argument.
    ("Extraction", "(1, [w.v0, w.v1, w.v2, w.v3, w.v4, w.v5, w.v6])",
     "(1, [w.v0, w.v1, w.v2, w.v4, w.v3, w.v5, w.v6])"),
    # The SyscallCore row receives a result for every call.
    ("Extraction", "(w.v9, [w.v0, w.v1, w.v7, w.v8,", "(1, [w.v0, w.v1, w.v7, w.v8,"),
    # The SyscallCore row sends a result without the identifier.
    ("Extraction", "(1, [w.v0, w.v1, w.v2, w.v7, w.v8])", "(1, [w.v0, w.v1, w.v1, w.v7, w.v8])"),
    # The SyscallPrecompile row joins the halves with another weight.
    ("Extraction", "w.v3 + w.v4 * 65536", "w.v3 + w.v4 * 256"),
    # The SyscallPrecompile row sends the first argument twice.
    ("Extraction", "w.v5 + w.v6 * 65536])", "w.v3 + w.v4 * 65536])"),
    # The SyscallPrecompile row exchanges the halves of the result.
    ("Extraction",
     "def tableResult (w : TableRow) : F × List F :=\n  (w.v9, [w.v0, w.v1, w.v7, w.v8,",
     "def tableResult (w : TableRow) : F × List F :=\n  (w.v9, [w.v0, w.v1, w.v8, w.v7,"),
    # The SysLinux row receives its value of $a3 as the result.
    ("Extraction", "w.v11 + w.v12 * 256, w.v13 + w.v14 * 256",
     "w.v32 + w.v33 * 256, w.v34 + w.v35 * 256"),
    # The SysLinux row reads HEAP for a break.
    ("Extraction", "(w.v50, [w.v23, w.v24, 34,", "(w.v50, [w.v23, w.v24, 35,"),
    # The SysLinux row returns the previous value of HEAP.
    ("Extraction", "(w.v103, [w.v0, w.v1, 35, w.v19, w.v20, w.v21, w.v22])",
     "(w.v103, [w.v0, w.v1, 35, w.v15, w.v16, w.v17, w.v18])"),
    # The SysLinux row writes its output to $a2.
    ("Extraction", "(1, [w.v0, w.v1, 7,", "(1, [w.v0, w.v1, 6,"),
    # The SysLinux row accesses $a2 one cycle later.
    ("Extraction", "(w.v56, [w.v0, w.v1, 6,", "(w.v56, [w.v0, 1 + w.v1, 6,"),
    # The SysLinux row accesses HEAP for every call.
    ("Extraction", "(w.v103, [w.v23, w.v24, 35,", "(1, [w.v23, w.v24, 35,"),
]
CLAIMS = [
    # An aligned size grows by a page.
    ("Model", "(n + 4095) / 4096 * 4096", "(n + 4096) / 4096 * 4096"),
    # The ceiling of the heap is lower.
    ("Model", "def inputFloor : ℕ := 0x6B000000", "def inputFloor : ℕ := 0x6A000000"),
    # The heap register does not move.
    ("Model", "BitVec.ofNat 32 (start.toNat + size)", "BitVec.ofNat 32 start.toNat"),
    # The break is the smaller value.
    ("Model", "then a0 else r 34\n", "then r 34 else a0\n"),
    # A call fails with another error number.
    ("Model", "⟨0xFFFFFFFF, 9, []⟩", "⟨0xFFFFFFFF, 22, []⟩"),
    # The command 3 answers one for the standard input.
    ("Model", "if a0 = 0 then ⟨0, 0, []⟩ else if a0 = 1 ∨ a0 = 2",
     "if a0 = 0 then ⟨1, 0, []⟩ else if a0 = 1 ∨ a0 = 2"),
    # A read succeeds for the standard output.
    ("Model", "if a0 = 0 then ⟨0, 0, []⟩ else badDescriptor\n",
     "if a0 = 0 ∨ a0 = 1 then ⟨0, 0, []⟩ else badDescriptor\n"),
    # A write does not access $a2.
    ("Model", "⟨r 6, 0, [(6, r 6)]⟩", "⟨r 6, 0, []⟩"),
    # A clone returns zero.
    ("Model", "if id = 4120 then some ⟨1, 0, []⟩", "if id = 4120 then some ⟨0, 0, []⟩"),
    # The executor refuses gettid.
    ("Model", "4218, 4222, 4240", "4218, 4240"),
    # The result of another call is one.
    ("Tables", "(linux = false → r0 = 0 ∧ r1 = 0)", "(linux = false → r0 = 1 ∧ r1 = 0)"),
    # The values of the codes drop the cycle byte.
    ("Compose", "def lookupOf (n : ℕ) : ℕ := n % 65536 + 65536 * (n / 16777216)",
     "def lookupOf (n : ℕ) : ℕ := n % 65536"),
    # The other chips may receive any value.
    ("Compose", "∃ n ∈ tableCodes, m.getD 2 0 = ((lookupOf n : ℕ) : F)) {c : Call}",
     "∃ n : ℕ, m.getD 2 0 = ((lookupOf n : ℕ) : F)) {c : Call}"),
    # The other chips may receive the identifier of a Linux call.
    ("Compose", "(m.getD 2 0).val % 65536 < 256", "(m.getD 2 0).val % 65536 < 65536"),
    # The word chips may receive a Linux call.
    ("Compose", "m.length = 8 ∧ m.getD 7 0 = 0", "m.length = 8 ∧ m.getD 7 0 = m.getD 7 0"),
    # Two calls may have the same shard and clock.
    ("Compose", "(distinct : ((gather shards).calls.map moment).Nodup) {c : Call}\n"
     "    (member : c ∈ (gather shards).calls) (linux",
     "(distinct : True) {c : Call}\n    (member : c ∈ (gather shards).calls) (linux"),
    # Two shards with instructions may have the same execution shard.
    ("Compose", "      pv s executionShard ≠ pv t executionShard) :\n    ((shards.flatMap rows)",
     "      True) :\n    ((shards.flatMap rows)"),
    # The tuples with five values have the kind of those with eight.
    ("Checked", "(false, 6, 5) ∈ Ziren.Balance.uniform", "(false, 15, 5) ∈ Ziren.Balance.uniform"),
    # The global result has as many values as the local one.
    ("Checked", "(true, 8, 5) ∈ Ziren.Balance.uniform := by", "(true, 8, 8) ∈ Ziren.Balance.uniform := by"),
]
# Each module with the modules that import it, in build order.
ORDER = ["Model", "Tables", "Linux", "Bus", "Compose", "Checked", "Examples"]
AFFECTED = {"Extraction": ["Extraction", *(name for name in ORDER if name not in ("Model", "Bus"))],
            "Model": ORDER, "Tables": ["Tables", "Linux", "Compose", "Checked", "Examples"],
            "Compose": ["Compose", "Checked", "Examples"], "Checked": ["Checked"]}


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
