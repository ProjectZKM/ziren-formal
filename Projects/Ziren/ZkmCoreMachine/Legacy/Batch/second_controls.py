"""Mutation checks on the Lean inputs of a successful second-batch run."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import current
import library
import second

INTERFACE = ("air", "ports", "statement", "inputs", "outputs", "assumed", "computed", "premises")


def mutate(text, before, after):
    if before not in text:
        raise ValueError(f"Missing mutation site {before}")
    return text.replace(before, after, 1)


def interfaces(root, pins, tmp):
    """Every edit to a relation, port list, premise or conclusion must change its record."""
    results = json.loads((root / "second.json").read_text())["results"]
    layer = "def layerRel (w : W) : Prop :=\n"
    cases = [
        ("U256Bitwise", "U256Bitwise_is_and", "deterministic", [
            ("def constraints_0 (w : W) : Prop :=\n", "def constraints_0 (w : W) : Prop :=\n  w.v0 = 0 ∧\n"),
            ("(1 : F)", "(2 : F)"), ("  v0 : F\n", ""),
            ("def outputs (w : W) : List F :=\n  [", "def outputs (w : W) : List F :=\n  [w.v0, "),
            ("def inputs (w : W) : List F :=\n  [", "def inputs (w : W) : List F :=\n  [w.v0, "),
            ("def assumed (_w : W) : List F := []", "def assumed (w : W) : List F := [w.v0]"),
            (second.OPAQUE, "def rel : List F → List F → Prop := fun _ _ => False\n"),
            ("theorem deterministic\n", "theorem deterministic\n    (h_extra : False)\n"),
            ("theorem deterministic\n", "theorem deterministic\n    (extra : False)\n"),
            ("theorem deterministic\n", "axiom extra : False\ntheorem deterministic\n"),
            ("outputs w = outputs w' := by", "outputs w = outputs w := by"),
        ]),
        ("KeccakSponge", "KeccakSponge_flags_0", "deterministic", [
            (layer, layer + "  False ∧ "), ("  Keccak.layerRel", "  Not (Keccak.layerRel"),
            ("(h_layerRel' : layerRel w')", "(h_layerRel' : layerRel w)"),
            ("(h_layerRel : layerRel w) ", ""),
        ]),
        ("ShaCompressControl", "ShaCompressControl", "deterministic", [
            ("def assumed (w : W) : List F :=\n  [w.v5, ", "def assumed (w : W) : List F :=\n  ["),
        ]),
        ("U256Compare", "top", "postconditions", [
            ("(hw : constraints w) :", "(hw : constraints w) (h : False) :"),
            ("theorem postconditions (w : W) (hw : constraints w) :\n", "theorem postconditions (w : W) (hw : constraints w) :\n    True ∨ "),
        ]),
    ]
    count = 0
    for chip, key, theorem, edits in cases:
        text = (root / "direct" / chip / key / "Current.lean").read_text()
        row = results[f"ZirenDet.Chips.{chip}.{key}.{theorem}"]
        expected = {f"{key}.{theorem}": {k: row[k] for k in INTERFACE}}
        path = tmp / f"{chip}.lean"
        path.write_text(text)
        if second.signatures(pins, path, chip) != expected:
            raise AssertionError(f"The replayed {key} differs from the receipt")
        for before, after in edits:
            path.write_text(mutate(text, before, after))
            try:
                changed = second.signatures(pins, path, chip) != expected
            except (ValueError, KeyError, IndexError):
                changed = True
            if not changed:
                raise AssertionError(f"Unnoticed change to {key}: {after[:80]}")
            count += 1
    return count


def lean(root, path):
    env = library.environment(root / "support")
    env["LEAN_NUM_THREADS"] = "1"
    result = subprocess.run(["lean", "-j1", "--tstack=4000000", path.name], cwd=path.parent, env=env,
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600)
    return result.returncode, result.stdout


def proofs(root, tmp):
    """Each proof must fail once a fact it depends on is gone. The upstream tactic can
    admit a goal it does not close, so an admission counts as a failure, as in a run."""
    direct = root / "direct"
    tables = second.ROOT / second.TABLE_LIBRARY.with_suffix(".lean")
    shifts = second.ROOT / second.SHIFT_LIBRARY.with_suffix(".lean")
    cases = [
        # The extracted global message no longer copies the received word.
        (direct / "MemoryImage/MemoryImage/Current.lean", "  (w.v263 - (w.v0 * w.v5)) = 0 ∧\n", ""),
        # The initial state of the compression is an assumption of the control row.
        (direct / "ShaCompressControl/ShaCompressControl/Current.lean",
         "def assumed (w : W) : List F :=\n  [w.v5, ", "def assumed (w : W) : List F :=\n  ["),
        # A table without its result column is not a function.
        (tables, "InTable (Ziren.Lookup.bitwise a.val b.val c.val op)",
         "∃ r : F, a = a ∧ InTable (Ziren.Lookup.bitwise r.val b.val c.val op)"),
        # Without a tight range the high part of a shifted byte can wrap.
        (shifts, "hi_range : ∀ k r, (hi k * f r).val ≤ 255", "hi_range : ∀ k r, (hi k * f r).val ≤ 16777216"),
    ]
    for source, before, after in cases:
        text = source.read_text()
        path = tmp / "Mutant.lean"
        path.write_text(text)
        code, log = lean(root, path)
        if code or current.UNSOUND.search(log):
            raise AssertionError(f"The unchanged {source} fails\n{log[:600]}")
        path.write_text(mutate(text, before, after))
        code, log = lean(root, path)
        if not current.UNSOUND.search(log) or "unknown module" in log:
            raise AssertionError(f"Lean accepts the changed {source}\n{log[:600]}")
        print(f"PASS rejected {source.parent.name}/{source.name}", flush=True)
    return len(cases)


if __name__ == "__main__":
    run = Path(sys.argv[1]).resolve()
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    from vm import zirendet
    scanner = zirendet() / "check"
    sys.path.insert(0, str(scanner))
    import pin_statements

    with TemporaryDirectory(dir=run) as temp:
        edits = interfaces(run, pin_statements, Path(temp))
        rejected = proofs(run, Path(temp))
    print(f"PASS {edits} interface edits and {rejected} weakened proofs rejected")
