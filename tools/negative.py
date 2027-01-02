"""Require a local proof failure for a semantic change in each project's extracted code."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import sys

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE / "Projects/BitcoinStarkVerifier/WhirGc/extractor"))
from gates import MODULE as GATES_MODULE
from bitcoin import MODULE as TAPE_MODULE
from builder import MODULE as BUILDER_MODULE
from sources import (AGG, AREA_MODULE, BINDING_MODULE, BOUNDS_MODULE, BRANCH_MODULE, CHALLENGER_MODULE, CALLER_MODULE, CIRCUIT, COMPLETE_MODULE, DUPLEX_MODULE, FOLD_MODULE,
                     HEIGHTS_MODULE, INNER_MODULE, KEY_MODULE, LAYOUT_MODULE, LEAVES_MODULE, LOGUP_MODULE, MIXING_MODULE, NATIVE_ORDER_MODULE, NATIVE_VALUES_MODULE, OPENING_MODULE, PREFIX_MODULE, PROGRAM_MODULE, PROVER, QUERY_MODULE, REDUCTION_MODULE, ROOT, SHARD_MODULE,
                     SHRINK_MODULE, SKIP_MODULE,
                     STACK_MODULE, STREAM_MODULE, SUMCHECK_MODULE, TABLE_MODULE, TAPE_ORDER_MODULE, TRANSCRIPT_MODULE, WHIR, WHIR_MODULE, WORK, ZERO_MODULE, require)


# Each target belongs to a distinct Lean module and is built independently.
CASES = [
    (COMPLETE_MODULE, "active", ".ne (.mul", ".eq (.mul"),
    (PROVER, "words_correct", "«end» := 8#usize } words", "«end» := 7#usize } words"),
    (AGG, "range_correct", "first.startHeight", "first.endHeight"),
    (WHIR, "tape_correct", "KbOp.Mul => let i ← a * b", "KbOp.Mul => let i ← a + b"),
]


WHIR_ROOT = GATES_MODULE.parents[1]
GADGETS_MODULE = WHIR_ROOT / "Model/Gadgets.lean"
PROGRAM_TRANSLATION = WHIR_ROOT / "Model/Translate.lean"
# The proofs of the tape analyses have their own modules.
LIVENESS = (PROGRAM_TRANSLATION, WHIR_ROOT / "Proofs/Liveness.lean")
WIDTHS = (PROGRAM_TRANSLATION, WHIR_ROOT / "Proofs/Widths.lean")
OPERATIONS = (PROGRAM_TRANSLATION, WHIR_ROOT / "Proofs/Operations.lean")


def paths(crate):
    if isinstance(crate, tuple):
        return crate
    if isinstance(crate, Path):
        return crate, crate.parent.parent / "Proofs" / crate.name
    return (Path("Projects", crate.project, crate.module, "Generated/Funs.lean"),
            Path("Projects", crate.project, crate.module, "Proofs.lean"))


def check_failure(root, crate, theorem, output):
    _, path = paths(crate)
    errors = re.findall(rf"error: {re.escape(str(path))}:(\d+):", output)
    lines = [line.removeprefix("private ").removeprefix("public ")
             for line in (root / path).read_text().splitlines()]
    start = next(i for i, s in enumerate(lines, 1) if s.startswith(f"theorem {theorem} "))
    stop = next(i for i, s in enumerate(lines, 1) if i > start and s.startswith(("theorem ", "end")))
    require(any(start <= int(n) < stop for n in errors),
            f"Expected an error inside {path} ({theorem}). Build output follows.\n" + output)
    owner = WHIR if WHIR_ROOT in path.parents else CIRCUIT
    package = owner.package if isinstance(crate, (Path, tuple)) else crate.package
    print(f"PASS {package} mutation rejected by {theorem}")


def check_cases(root, cases):
    targets = []
    for crate, _, original, mutation in cases:
        extracted, proof = paths(crate)
        path = root / extracted
        model = path.read_text()
        require(model.count(original) == 1, f"Cannot identify mutation site in {path}")
        path.write_text(model.replace(original, mutation))
        targets.append("+" + ".".join(proof.with_suffix("").parts))

    proc = subprocess.run(["lake", "build", *targets], cwd=root,
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(proc.returncode != 0, "Mutated project proofs unexpectedly succeeded")
    for crate, theorem, _, _ in cases:
        check_failure(root, crate, theorem, proc.stdout)

    for crate, _, _, _ in cases:
        path, _ = paths(crate)
        shutil.copy(ROOT / path, root / path)


WORK.mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir=WORK) as tmp:
    root = Path(tmp)
    for file in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        shutil.copy(ROOT / file, root)
    for directory in ("Projects", "Lib"):
        shutil.copytree(ROOT / directory, root / directory)
    (root / ".lake").mkdir()
    (root / ".lake/packages").symlink_to(ROOT / ".lake/packages", target_is_directory=True)
    # Test dependents before mutating their imports.
    for lemma, before, after in [
        ("field_order", "def writeOrder : List Slot := [.messages, .answers",
         "def writeOrder : List Slot := [.answers, .messages"),
        ("leaf_order", "def writeLeafOrder : List LeafSlot := [.rows, .values",
         "def writeLeafOrder : List LeafSlot := [.values, .rows"),
        ("message_iff", "(0, 1, 2)", "(0, 2, 1)"),
        ("cap_iff", "def capLength : Nat := 1", "def capLength : Nat := 2"),
        ("leaf_iff", "def baseRound : Nat := 0", "def baseRound : Nat := 1"),
        ("leaf_iff", "def leastMatrices : Nat := 1", "def leastMatrices : Nat := 0"),
    ]:
        check_cases(root, [(STREAM_MODULE, lemma, before, after)])
    for lemma, before, after in [
        ("walk_iff", "(rem - next.fold) + c.rate", "rem + c.rate"),
        ("walk_iff", "def previousRoot (r : Nat) : Nat := r - 1", "def previousRoot (r : Nat) : Nat := r"),
        ("walk_iff", "rounds - 2", "rounds - 1"),
        ("walk_iff", "def openingEntry (r : Nat) : Nat := r", "def openingEntry (r : Nat) : Nat := r + 1"),
        ("load_iff", "(n - first.fold) + cfg.startRate", "n + cfg.startRate"),
        ("load_iff", "⟨cfg.finalPow, p.finalWitness⟩", "⟨cfg.finalPow, p.batchWitness⟩"),
    ]:
        check_cases(root, [(LAYOUT_MODULE, lemma, before, after)])
    for field, before, after, lemma in [
        ("powStart", 0, 7, "work_start"),
        ("messageStep", 1, 2, "read_work_eq"),
        ("queryStep", 1, 3, "read_work_eq"),
        ("fallbackWidth", 0, 5, "read_work_eq"),
    ]:
        check_cases(root, [(TRANSCRIPT_MODULE, lemma, f"def {field} : Nat := {before}",
                            f"def {field} : Nat := {after}")])
    for before, after in [
        (".prologue, .logup", ".logup, .prologue"),
        (".height, .nameLength", ".nameLength, .height"),
        (".d₁, .last]", ".last, .d₁]"),
        (".folding, .batch, .mix", ".batch, .mix"),
        (".inner, .samples", ".samples, .inner"),
    ]:
        check_cases(root, [(TAPE_ORDER_MODULE, "order_eq", before, after)])
        check_cases(root, [(NATIVE_ORDER_MODULE, "native_eq", before, after)])
    for lemma, before, after in [
        ("observed_bijective", "(half_p0 - p1)", "(half_p0 + p1)"),
        ("round_value", "(x - two)", "(x + two)"),
        ("heightBits_eq", "((bit_len - 1) - i)", "(bit_len - i)"),
    ]:
        check_cases(root, [(NATIVE_VALUES_MODULE, lemma, before, after)])
    check_cases(root, [(NATIVE_ORDER_MODULE, "native_program", ".commitment, .pc", ".pc, .commitment")])
    check_cases(root, [(NATIVE_ORDER_MODULE, "native_program", ".key, .publics", ".publics, .key")])
    check_cases(root, [(TRANSCRIPT_MODULE, "order_eq", ".a, .b, .c", ".b, .a, .c")])
    check_cases(root, [(TRANSCRIPT_MODULE, "order_eq", ".lambda, .discard", ".lambda")])
    check_cases(root, [(TRANSCRIPT_MODULE, "order_eq", ".points, .answers", ".answers, .points")])
    check_cases(root, [(MIXING_MODULE, "mix_eq", "⟨.monomial, z.2", "⟨.lagrange, z.2")])
    check_cases(root, [(MIXING_MODULE, "mix_eq", "⟨claim, rho, terms⟩", "⟨claim, 1, terms⟩")])
    check_cases(root, [(QUERY_MODULE, "leaf_iff", "bits.zip path", "bits.reverse.zip path")])
    check_cases(root, [(QUERY_MODULE, "exponent", "(g*g) bs", "(g+g) bs")])
    check_cases(root, [(QUERY_MODULE, "virtual_eq", "batch x 1 0", "batch x x 0")])
    check_cases(root, [(QUERY_MODULE, "final_query", "expLoop 1 g bits", "expLoop 1 g bits.reverse")])
    check_cases(root, [(TAPE_MODULE, "layout", ".Add, .full, .full => ⟨[.highL, .lowL",
                        ".Add, .full, .full => ⟨[.lowL")])
    check_cases(root, [(TAPE_MODULE, "layout", ".Sub, .prior, .literal => ⟨[], .Sub",
                        ".Sub, .prior, .literal => ⟨[], .Add")])
    for crate, lemma, before, after in [
        (BUILDER_MODULE, "request_sound", ".xor, .wireZero => .left", ".xor, .wireZero => .right"),
        (BUILDER_MODULE, "request_sound", ".and, .same => .left", ".and, .same => .zero"),
        (GADGETS_MODULE, "conjoin_does", "request .and ok c", "request .or ok c"),
        (OPERATIONS, "emit_does", "let cs ← zeroCheck (x.drop 8)", "let cs ← zeroCheck (x.drop 9)"),
        (LIVENESS, "pure_some", ".toBytes _ | .transpose _ => true",
         ".toBytes _ | .transpose _ | .assertNonZero _ => true"),
        (LIVENESS, "live_run", "if here then mark needed op.operands else needed", "needed"),
        (WIDTHS, "pass_sound", "if isByte forced wired y then force forced x", "if !isByte forced wired y then force forced x"),
        (PROGRAM_TRANSLATION, "gates_does", "List.replicate op.defines op.isKb", "List.replicate op.defines true"),
    ]:
        check_cases(root, [(crate, lemma, before, after)])
    check_cases(root, [(GATES_MODULE, "canonical_match", "⟨.or, 9, 51, 54⟩", "⟨.and, 9, 51, 54⟩")])
    check_cases(root, [(GATES_MODULE, "add_match", "out := [335, 338,", "out := [338, 335,")])
    check_cases(root, [(GATES_MODULE, "sub_match", "⟨.or, 278, 409, 412⟩", "⟨.or, 278, 408, 412⟩")])
    check_cases(root, [(GATES_MODULE, "mul_match", "⟨.and, 14226, 14320, 14321⟩",
                        "⟨.or, 14226, 14320, 14321⟩")])
    check_cases(root, [(QUERY_MODULE, "grouped", "ls.drop k", "ls.drop (k+1)")])
    check_cases(root, [(QUERY_MODULE, "queries_iff", "monoEval p z.2", "monoEval p.reverse z.2")])
    check_cases(root, [(WHIR_MODULE, "batch_eq", "(coeff * x)", "(coeff + x)")])
    check_cases(root, [(WHIR_MODULE, "messages_iff", "m.a + m.a + m.b", "m.a + m.b")])
    check_cases(root, [(WHIR_MODULE, "mono_weights", "ws ++ ws.map", "ws.reverse ++ ws.map")])
    check_cases(root, [(WHIR_MODULE, "term_eq", "1-y+y*x", "1+y+y*x")])
    check_cases(root, [(OPENING_MODULE, "heights_iff", "cube n x.1", "cube (n+1) x.1")])
    check_cases(root, [(OPENING_MODULE, "opening_iff", "o.raw o.stack", "o.modified o.stack")])
    check_cases(root, [(OPENING_MODULE, "opening_iff", "dropLast.map", "tail.map")])
    check_cases(root, [(OPENING_MODULE, "start_iff", "bit30 * bit29 = 0", "bit30 * bit30 = 0")])
    check_cases(root, [(STACK_MODULE, "batch_dim", "count ≤ 1", "count ≤ 2")])
    check_cases(root, [(STACK_MODULE, "stack_adjust_eq", "y * (1 - x)", "y * (1 + x)")])
    check_cases(root, [(STACK_MODULE, "stack_eq", "q.drop s.height", "q.drop (s.height + 1)")])
    check_cases(root, [(INNER_MODULE, "digits_iff", "(decodeEnd w.1)", "(decodeEnd w.2)")])
    check_cases(root, [(INNER_MODULE, "weighted_eq", "w * chipValue", "w + chipValue")])
    check_cases(root, [(INNER_MODULE, "inner_iff", "row.reverse, trace", "row.reverse, trace.reverse")])
    check_cases(root, [(BRANCH_MODULE, "layer_eq", "some j then", "some 0 then")])
    check_cases(root, [(BRANCH_MODULE, "order", "[3, 2, 1, 0]", "[3, 2, 0, 1]")])
    check_cases(root, [(BRANCH_MODULE, "branch_eq", "a + w * s 0", "a + w * s 1")])
    check_cases(root, [(PREFIX_MODULE, "chip_eq", "+ x * y + x * y", "+ x * y")])
    check_cases(root, [(PREFIX_MODULE, "prefix_chip", "bs.length / 2", "bs.length / 3")])
    check_cases(root, [(PREFIX_MODULE, "ratios_eq", "1 - y) /", "1 + y) /")])
    check_cases(root, [(BINDING_MODULE, "round_iff", "C x hash j", "C hash x j")])
    check_cases(root, [(BINDING_MODULE, "entries_iff", "(i+1) rs", "(i+2) rs")])
    check_cases(root, [(AREA_MODULE, "scan_iff", "scan (a + x)", "scan (a - x)")])
    check_cases(root, [(AREA_MODULE, "area_iff", "committed + r.stripes", "committed + 1 + r.stripes")])
    check_cases(root, [(REDUCTION_MODULE, "place_eq", "place cut rs vs", "place offset rs vs")])
    check_cases(root, [(REDUCTION_MODULE, "reduction_iff", "verifySumcheck false", "verifySumcheck true")])
    check_cases(root, [(REDUCTION_MODULE, "reduction_iff", "p.inner.claim * p.expected", "p.inner.value * p.expected")])
    check_cases(root, [(HEIGHTS_MODULE, "cube_iff", "(x - low) * low", "(x + low) * low")])
    check_cases(root, [(HEIGHTS_MODULE, "padding_iff", "step a ((c :: rest)", "step c ((c :: rest)")])
    check_cases(root, [(SHARD_MODULE, "columns_eq", "points.length > 1", "points.length > 2")])
    check_cases(root, [(SHARD_MODULE, "shard_eq", "w.zero.point (openingClaims", "w.row (openingClaims")])
    check_cases(root, [(SHARD_MODULE, "shard_eq", "w.layers w.row", "w.layers w.zero.point")])
    check_cases(root, [(ZERO_MODULE, "chip_iff", "x * (x - 1)", "x * (x + 1)")])
    check_cases(root, [(ZERO_MODULE, "term_eq", "c.main ++ c.prep", "c.prep ++ c.main")])
    check_cases(root, [(ZERO_MODULE, "zero_iff", "p.point.getLast?", "p.point.head?")])
    check_cases(root, [(SKIP_MODULE, "lagrange_eq", "z - ω ^ j", "z + ω ^ j")])
    check_cases(root, [(SKIP_MODULE, "select_eq", "f (2*i+1)", "f (2*i+2)")])
    check_cases(root, [(SKIP_MODULE, "boundary_eq", "lo.reverse 0", "lo 0")])
    check_cases(root, [(LEAVES_MODULE, "geq_eq", "x * (1 - h)", "x * h")])
    check_cases(root, [(LEAVES_MODULE, "adjust_eq", "then n else -n", "then n else n")])
    check_cases(root, [(LEAVES_MODULE, "leaves_iff", "0 :: trace.reverse", "0 :: trace")])
    check_cases(root, [(TABLE_MODULE, "weights_eq", "w - w * x", "w + w * x")])
    check_cases(root, [(TABLE_MODULE, "sums_eq", "i % cols", "i % (cols + 1)")])
    check_cases(root, [(TABLE_MODULE, "table_iff", "totals.1 = -t.digest", "totals.1 = t.digest")])
    check_cases(root, [(LOGUP_MODULE, "layer_iff", "r.n₀ * r.d₁", "r.n₀ * r.d₀")])
    check_cases(root, [(LOGUP_MODULE, "advance_eq", "r.t :: r.point.drop k", "r.t :: r.point.drop 0")])
    check_cases(root, [(LOGUP_MODULE, "eq_eval", "(1 - y) + x * y", "(1 - y) - x * y")])
    for lemma, before, after in [
        ("canonical_iff", "bs.take 24", "bs.take 23"),
        ("canonical_iff", "bs.drop 24", "bs.drop 25"),
        ("combine_sum", "* basis i) 0", "* basis i) 1"),
        ("perform_iff", "bs.take w.bits", "bs.drop w.bits"),
        ("perform_iff", "if w.bits = 0 then t = s else", "if w.bits = 1 then t = s else"),
        ("perform_iff", "[.observe w.witness, .sample]", "[.sample, .observe w.witness]"),
    ]:
        check_cases(root, [(CHALLENGER_MODULE, lemma, before, after)])
    check_cases(root, [(DUPLEX_MODULE, "prepare_eq", "i.val = 8", "i.val = 9")])
    check_cases(root, [(DUPLEX_MODULE, "step_eq", "next.ready.getLast?", "next.ready.head?")])
    check_cases(root, [(SUMCHECK_MODULE, "endpoint_eq", "cs.headD 0 + cs.sum", "cs.sum")])
    check_cases(root, [(SUMCHECK_MODULE, "replay_iff", "r.alpha :: acc", "acc ++ [r.alpha]")])
    check_cases(root, [(SUMCHECK_MODULE, "skip_domain", "16 ∣ i", "8 ∣ i")])
    check_cases(root, [(BOUNDS_MODULE, "weights", "(weight * 2)", "(weight * 3)")])
    check_cases(root, [(BOUNDS_MODULE, "shard_iff", "bs.drop 16", "bs.drop 15")])
    check_cases(root, [(PROGRAM_MODULE, "hash_agrees", "c.commitment ++ [c.pc]", "c.commitment ++ []")])
    check_cases(root, [(PROGRAM_MODULE, "observations", "[c.pc, 0]", "[0, c.pc]")])
    check_cases(root, [(PROGRAM_MODULE, "mode_correct", ".compact => .reduceToRoot", ".compact => .reduce")])
    check_cases(root, [(KEY_MODULE, "select_eq", "bit * sibling i", "bit * node i")])
    check_cases(root, [(KEY_MODULE, "path_eq", "p.index.reverse.zip", "p.index.zip")])
    check_cases(root, [(KEY_MODULE, "compare_eq", "true => expected", "true => value")])
    check_cases(root, [(FOLD_MODULE, "step_iff", "(.input (a.nextPC)) (.input (b.startPC))", "(.input (a.nextPC)) (.input (b.nextPC))")])
    # A child without an execution shard must keep the digests.
    kept = "(.mul (.add (.sub (.imm 1) (.input (b.execution))) (.imm 0)) (.sub (.input (a.deferred i))"
    check_cases(root, [(FOLD_MODULE, "step_iff", kept, kept.replace("b.execution", "a.execution"))])
    check_cases(root, [(FOLD_MODULE, "step_output", ".add (.input (a.globalSum i)) (.input (b.globalSum i))",
                        ".sub (.input (a.globalSum i)) (.input (b.globalSum i))")])
    check_cases(root, [(FOLD_MODULE, "first_output", "execution := Expr.eval id (.add (.add (.imm 0)",
                        "execution := Expr.eval id (.add (.add (.imm 1)")])
    check_cases(root, [(SHRINK_MODULE, "child_eq",
                        ".statement => H (slice p 0 240)", ".statement => H (slice p 0 239)")])
    check_cases(root, [(SHRINK_MODULE, "checks_iff", "198 + i.val", "197 + i.val")])
    check_cases(root, [(SHRINK_MODULE, "commit_correct", "i.val < 206", "i.val < 205")])
    check_cases(root, [(CALLER_MODULE, "commit_eq", "i.val < 32", "i.val < 31")])
    check_cases(root, [(CALLER_MODULE, "guard_iff", "p 237 = 1", "p 238 = 1")])
    check_cases(root, [(CALLER_MODULE, "flag_eq", ".reduce => p 237", ".reduce => p 238")])
    check_cases(root, [(COMPLETE_MODULE, "replay", ".ne (.input 255)", ".eq (.input 255)")])
    check_cases(root, CASES)
