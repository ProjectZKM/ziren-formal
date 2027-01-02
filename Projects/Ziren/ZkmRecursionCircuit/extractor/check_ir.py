"""End-to-end controls for the two Builder IR extraction paths."""
from functools import partial
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "tools"))
from builder_ir import check_callers, lower, normalized, render_complete
from complete import check_shard_callers, check_whir_callers, check_whir_stream, extract_whir
from fold import render_fold
from probe import install_complete, install_fold, isolated_fold, run as run_probe, unpack_ziren
from sources import (CALLER_MODULE, CIRCUIT, COMPLETE_MODULE, FOLD_MODULE, LAYOUT_MODULE, MIXING_MODULE,
                     NATIVE_ORDER_MODULE, NATIVE_SOURCE, NATIVE_VALUES_MODULE, P3, ROOT, SHRINK_MODULE, STREAM_MODULE, TAPE_ORDER_MODULE,
                     TRANSCRIPT_MODULE, WORK, require)


# The full probe and this isolated one build the same crate with different drivers.
run = partial(run_probe, work=WORK / "ir")


def mutate(source, mutation):
    cmd = ["cargo", "run", "--quiet", "--locked", "--manifest-path",
           str(ROOT / "Projects/Ziren/ZkmRecursionCircuit/extractor/ir/Cargo.toml"), "--bin", "mutate", "--", mutation]
    return subprocess.run(cmd, input=source, text=True, stdout=subprocess.PIPE, check=True,
                          env=dict(os.environ, CARGO_TARGET_DIR=str(WORK / "ir-tools"))).stdout


def mix_controls(repo):
    source = (repo / CIRCUIT.directory / "src/whir_circuit.rs").read_text()
    baseline = (ROOT / MIXING_MODULE).read_text()
    expected = baseline.replace("s.coeff * rho", "s.coeff + rho", 1)
    require(expected != baseline, "Missing WHIR coefficient update")
    with tempfile.TemporaryDirectory(dir=WORK) as directory:
        path = Path(directory) / "mix.rs"
        path.write_text(mutate(source, "mix"))
        require(extract_whir(path, "whir_mix") == expected, "Incorrect WHIR coefficient translation")
        path.write_text(mutate(source, "mix-unsupported"))
        try:
            extract_whir(path, "whir_mix", stderr=subprocess.PIPE)
        except subprocess.CalledProcessError as err:
            require("unsupported WHIR operation" in err.stderr, "Unexpected WHIR diagnostic")
        else:
            raise AssertionError("Accepted an unsupported WHIR operator")
    print("PASS WHIR coefficient change translated and unsupported operator rejected")


def transcript_controls(repo):
    source = (repo / CIRCUIT.directory / "src/whir_circuit.rs").read_text()
    baseline = (ROOT / TRANSCRIPT_MODULE).read_text()
    expected = baseline.replace(".a, .b, .c", ".b, .a, .c", 1)
    require(expected != baseline, "Missing WHIR message observations")
    with tempfile.TemporaryDirectory(dir=WORK) as directory:
        path = Path(directory) / "verifier.rs"
        path.write_text(mutate(source, "observations"))
        require(extract_whir(path, "whir_events") == expected, "Lost WHIR observation order")
        ood_controls(source, baseline, path)
        # Each Rust mutation must change only its corresponding Lean constant.
        for case, name, before, after in [
            ("pow-start", "powStart", 0, 7),
            ("message-step", "messageStep", 1, 2),
            ("query-step", "queryStep", 1, 3),
            ("fallback-width", "fallbackWidth", 0, 5),
        ]:
            path.write_text(mutate(source, case))
            generated = extract_whir(path, "whir_events")
            delta = [(a, b) for a, b in zip(baseline.splitlines(), generated.splitlines(), strict=True)
                     if a != b]
            require(delta == [(f"def {name} : Nat := {before}", f"def {name} : Nat := {after}")],
                    f"Incorrect WHIR literal translation for {case}")

        unsupported = (
            "hidden", "unknown", "query-width", "no-discard", "message-index", "query-index",
            "no-message-step", "no-query-step", "early-message-step", "late-query-step",
            "width-index", "extra-read", "dynamic-step",
        )
        for case in unsupported:
            path.write_text(mutate(source, case))
            try:
                extract_whir(path, "whir_events", stderr=subprocess.PIPE)
            except subprocess.CalledProcessError as err:
                require("WHIR transcript:" in err.stderr, f"Unexpected WHIR diagnostic for {case}")
            else:
                raise AssertionError(f"Accepted a changed WHIR transcript in {case}")
    print("PASS WHIR observation order and four witness parameters translated, "
          f"{len(unsupported)} unsupported edits rejected")


OOD_POINTS = """            for _ in 0..ood_answers.len() {
                let pt: Vec<Ext<C::F, C::EF>> =
                    (0..rem).map(|_| challenger.sample_ext(builder)).collect();
                ood_points.push(pt);
            }
"""
OOD_ANSWERS = """            for ans in ood_answers.iter() {
                observe_ext_element::<C, FC>(builder, challenger, *ans);
            }
"""
OOD_ALTERNATING = """            for ans in ood_answers.iter() {
                let pt: Vec<Ext<C::F, C::EF>> =
                    (0..rem).map(|_| challenger.sample_ext(builder)).collect();
                observe_ext_element::<C, FC>(builder, challenger, *ans);
                ood_points.push(pt);
            }
"""


def ood_controls(source, baseline, path):
    """The answers before the points change the order. An answer after each point is rejected."""
    require(source.count(OOD_POINTS + OOD_ANSWERS) == 1, "Cannot identify the out-of-domain step")
    path.write_text(source.replace(OOD_POINTS + OOD_ANSWERS, OOD_ANSWERS + OOD_POINTS))
    require(extract_whir(path, "whir_events") == baseline.replace(".points, .answers", ".answers, .points"),
            "Lost order of the out-of-domain step")
    path.write_text(source.replace(OOD_POINTS + OOD_ANSWERS, OOD_ALTERNATING))
    try:
        extract_whir(path, "whir_events", stderr=subprocess.PIPE)
    except subprocess.CalledProcessError as err:
        require("WHIR transcript:" in err.stderr, "Unexpected WHIR diagnostic for alternating samples")
    else:
        raise AssertionError("Accepted alternating out-of-domain points and answers")
    print("PASS out-of-domain points before all answers, swapped loops translated, alternation rejected")


# Source text, replacement, and the only definition whose value may change.
LAYOUT_EDITS = [
    ("folding_factor) + round_cfg.log_inv_rate;", "folding_factor) - round_cfg.log_inv_rate;",
     "nextDomain", "(rem - next.fold) - c.rate"),
    ("(lsh - ff) + self.config.starting_log_inv_rate;", "lsh + self.config.starting_log_inv_rate;",
     "firstDomain", "n + cfg.startRate"),
    ("let rem = n - folded_vars;", "let rem = folded_vars - n;", "remaining", "folded - n"),
    ("1usize << final_log, \"whir final_poly len\"", "2usize << final_log, \"whir final_poly len\"",
     "polyLength", "2 <<< final"),
    ("&proof.round_sumcheck_polys[r]", "&proof.round_sumcheck_polys[r + 1]", "messageEntry", "r + 1"),
    ("&proof.round_commitments[r - 1]", "&proof.round_commitments[r]", "previousRoot", "r"),
    ("(0..self.config.final_queries)", "(0..self.config.final_queries + 1)",
     "lastQueries", "cfg.finalQueries + 1"),
    ("self.config.final_pow_bits, proof.final_pow", "self.config.batch_pow_bits, proof.final_pow",
     "finalWork", "⟨cfg.batchPow, p.finalWitness⟩"),
]
LAYOUT_REJECTED = [
    ("let num_rounds =", "let _unused = &proof.final_poly; let num_rounds ="),
    ("assert_eq!(evals.len(), cnt, \"whir stripe count\");", ""),
    ("assert_eq!(msgs.len(), round_cfg.folding_factor, \"whir round messages\");", ""),
    ("&counts,\n            stack_point,", "&[],\n            stack_point,"),
    ("|rp| rp.folding_factor", "|rp| rp.num_queries"),
    ("&proof.round_ood_answers[r]", "&proof.round_ood_answers[num_rounds]"),
]


def layout_controls(repo):
    source = (repo / CIRCUIT.directory / "src/whir_circuit.rs").read_text()
    baseline = (ROOT / LAYOUT_MODULE).read_text()

    def edited(before, after):
        require(source.count(before) == 1, f"Cannot identify WHIR layout site {before}")
        return source.replace(before, after)

    with tempfile.TemporaryDirectory(dir=WORK) as directory:
        path = Path(directory) / "layout.rs"
        path.write_text(source)
        require(extract_whir(path, "whir_layout") == baseline, "Stale WHIR layout")
        for before, after, name, value in LAYOUT_EDITS:
            path.write_text(edited(before, after))
            generated = extract_whir(path, "whir_layout")
            delta = [(a, b) for a, b in zip(baseline.splitlines(), generated.splitlines(), strict=True)
                     if a != b]
            require(len(delta) == 1 and delta[0][1].startswith(f"def {name} ")
                    and delta[0][1].endswith(" := " + value), f"Incorrect WHIR layout for {name}: {delta}")
        for before, after in LAYOUT_REJECTED:
            path.write_text(edited(before, after))
            try:
                extract_whir(path, "whir_layout", stderr=subprocess.PIPE)
            except subprocess.CalledProcessError as err:
                require("WHIR layout:" in err.stderr, f"Unexpected WHIR diagnostic for {before}")
            else:
                raise AssertionError(f"Accepted a changed WHIR layout at {before}")
    check_whir_callers(repo)
    print(f"PASS {len(LAYOUT_EDITS)} WHIR layout edits translated, {len(LAYOUT_REJECTED)} rejected")


# File, statements to exchange, and the changed line of the generated order.
TAPE_SWAPS = [
    ("logup_gkr.rs", "observe_ext_slice::<C, FC>(builder, challenger, numerator);",
     "observe_ext_slice::<C, FC>(builder, challenger, denominator);", ".dens, .nums"),
    ("logup_gkr.rs", "observe_ext_element::<C, FC>(builder, challenger, round_proof.numerator_1);",
     "observe_ext_element::<C, FC>(builder, challenger, round_proof.denominator_0);", ".d₀, .n₁"),
    ("zerocheck.rs", "let gkr_batch_open_ext = challenger.sample_ext(builder);",
     "let lambda = challenger.sample_ext(builder);", ".mix, .batch"),
]
TAPE_REJECTED = [
    ("logup_gkr.rs", "challenger.gkr_check_witness(builder, gkr_grinding_bits(), *witness);", ""),
    ("logup_gkr.rs", "let felts = C::ext2felt(builder, value);",
     "let felts = C::ext2felt(builder, value); let _ = challenger.sample(builder);"),
    ("sumcheck.rs", "let r0 = challenger.sample_ext(builder);",
     "let r0 = challenger.sample_ext(builder); let _ = challenger.sample_ext(builder);"),
    ("recursive_stacked_pcs.rs", "padded_point.push(challenger.sample_ext(builder));",
     "padded_point.insert(0, challenger.sample_ext(builder));"),
    ("machine/compress_jagged.rs", "challenger.observe_slice(builder, jagged_eval_felts);", ""),
]


# Swaps in the native verifier, as the recursive ones above.
NATIVE_SWAPS = [
    ("shard_level/verifier.rs", "let gkr_batch_open: Challenge<SC> =", "let _alpha: Challenge<SC> =",
     ".batch, .folding"),
    ("shard_level/prover.rs", "observe_length_prefixed_ext::<F, EF, Challenger>(challenger, prep);",
     "observe_length_prefixed_ext::<F, EF, Challenger>(challenger, main);", ".main, .prep"),
    ("shard_level/verifier.rs", "round_proof.denominator_0;", "round_proof.numerator_1;", ".n₀, .d₀, .n₁, .d₁"),
]
NATIVE_REJECTED = [
    ("machine.rs", "vk.observe_into(challenger);", ""),
    ("machine.rs", "let mut shard_challenger = base_challenger.clone();",
     "let mut shard_challenger = base_challenger.clone(); shard_challenger.observe(vk.pc_start);"),
    ("shard_level/verifier.rs", "for &pv in proof.public_values.iter() {", "for &pv in proof.main_commitment.iter() {"),
    ("shard_level/verifier.rs", "challenger.observe(len_felt);",
     "challenger.observe(len_felt); challenger.observe(len_felt);"),
    ("shard_level/verifier.rs", "for e in [n0, n1, d0, d1] {", "for e in [n0, n1, d0, lambda] {"),
    ("shard_level/verifier.rs", "let line: Challenge<SC> = challenger.sample_algebra_element::<Challenge<SC>>();",
     "let line = Challenge::<SC>::ZERO;"),
    ("shard_level/verifier.rs", "let r0: EF = challenger.sample_algebra_element::<EF>();",
     "let r0: EF = challenger.sample_algebra_element::<EF>(); let _: EF = challenger.sample_algebra_element::<EF>();"),
    ("jagged_pcs.rs", "jagged_mmcs(),\n            true,", "jagged_mmcs(),\n            false,"),
    ("jagged_pcs.rs", "if !skip_commit_observe {", "if skip_commit_observe {"),
    ("jagged_sumcheck.rs", "let r_i: InnerChallenge = challenger.sample_algebra_element();",
     "let r_i = InnerChallenge::ZERO;"),
    ("jagged_eval_sumcheck.rs", "challenger.observe_algebra_element(psp.claimed_sum);", ""),
]


# One edit that changes an observed coefficient, and edits of the values that must be rejected.
NATIVE_VALUE_SWAPS = [
    ("jagged_sumcheck.rs", "challenger.observe_algebra_element(c1);", "challenger.observe_algebra_element(c2);",
     "[c0, c2, c1]"),
]
NATIVE_VALUE_REJECTED = [
    ("jagged_sumcheck.rs", "let [p0, p1, p2] = evals;", "let [p0, p2, p1] = evals;"),
    ("jagged_sumcheck.rs", "challenger.observe_algebra_element(c0);", "challenger.observe_algebra_element(c0.double());"),
    ("shard_level/verifier.rs", "challenger.observe(Val::<SC>::from_u64(h as u64));",
     "challenger.observe(Val::<SC>::from_u64(h.ilog2() as u64));"),
    ("shard_level/verifier.rs", "if h > 1usize << self.max_log_row_count {", "if h > 2usize << self.max_log_row_count {"),
]


def order_controls(module, pinned, binary, swaps, rejected, diagnostic):
    """Swapped statements must swap one line of the order. Other edits must be rejected."""
    baseline = (ROOT / module).read_text()
    with tempfile.TemporaryDirectory(dir=WORK) as directory:
        src = Path(directory) / "src"
        shutil.copytree(pinned, src)
        require(extract_whir(src, binary) == baseline, f"Stale order in {module}")

        def edited(name, change):
            original = (src / name).read_text()
            (src / name).write_text(change(original))
            try:
                return extract_whir(src, binary, stderr=subprocess.PIPE)
            finally:
                (src / name).write_text(original)

        for name, left, right, order in swaps:
            def swap(text):
                require(text.count(left) == text.count(right) == 1, f"Cannot identify {left}")
                return text.replace(left, "@").replace(right, left).replace("@", right)
            generated = edited(name, swap)
            delta = [(a, b) for a, b in zip(baseline.splitlines(), generated.splitlines(), strict=True)
                     if a != b]
            require(len(delta) == 1 and order in delta[0][1], f"Incorrect order {delta}")
        for name, before, after in rejected:
            def change(text):
                require(text.count(before) == 1, f"Cannot identify {before}")
                return text.replace(before, after)
            try:
                edited(name, change)
            except subprocess.CalledProcessError as err:
                require(diagnostic in err.stderr, f"Unexpected diagnostic for {before}")
            else:
                raise AssertionError(f"Accepted a changed transcript at {before}")


def tape_controls(repo):
    order_controls(TAPE_ORDER_MODULE, repo / CIRCUIT.directory / "src", "shard_tape", TAPE_SWAPS, TAPE_REJECTED,
                   "shard tape:")
    check_shard_callers(repo)
    print(f"PASS {len(TAPE_SWAPS)} shard transcript swaps translated, {len(TAPE_REJECTED)} edits rejected")
    order_controls(NATIVE_ORDER_MODULE, repo / NATIVE_SOURCE, "native_tape", NATIVE_SWAPS, NATIVE_REJECTED,
                   "native tape:")
    print(f"PASS {len(NATIVE_SWAPS)} native transcript swaps translated, {len(NATIVE_REJECTED)} edits rejected")
    order_controls(NATIVE_VALUES_MODULE, repo / NATIVE_SOURCE, "native_values", NATIVE_VALUE_SWAPS,
                   NATIVE_VALUE_REJECTED, "native values:")
    print(f"PASS {len(NATIVE_VALUE_SWAPS)} swap of native values translated, {len(NATIVE_VALUE_REJECTED)} edits rejected")


FINAL_READ = "final_poly: host.final_poly.iter().map(|c| c.read(builder)).collect(),"
FOLDING_READ = "folding_pow: host.folding_pow.iter().map(|p| p.read(builder)).collect(),"
EVALUATION_WRITE = """for r in &host.batch_evaluations {
        for e in r {
            e.write(witness);
        }
    }
"""
# Source edits as replacement pairs, the only definition that may change, and its value.
STREAM_EDITS = [
    ([(FINAL_READ, "@"), (FOLDING_READ, FINAL_READ), ("@", FOLDING_READ)], "readOrder",
     "[.messages, .answers, .roots, .openings, .folding, .last, .poly, .finalWitness, .evaluations, "
     ".batchWitness]"),
    ([("    host.final_pow.write(witness);\n", ""),
      (EVALUATION_WRITE, EVALUATION_WRITE + "    host.final_pow.write(witness);\n")], "writeOrder",
     "[.messages, .answers, .roots, .openings, .poly, .last, .folding, .evaluations, .finalWitness, "
     ".batchWitness]"),
    ([("path: l.path.iter().map(|d| d.read(builder)).collect(),", ""),
      ("values: l\n                            .values",
       "path: l.path.iter().map(|d| d.read(builder)).collect(),\nvalues: l.values")], "readLeafOrder",
     "[.path, .rows, .values]"),
    ([("[p.0[0], p.0[1], p.0[2]]", "[p.0[0], p.0[2], p.0[1]]")], "messageEntries", "(0, 2, 1)"),
    ([("assert_eq!(p.0.len(), 3,", "assert_eq!(p.0.len(), 4,")], "messageLength", "4"),
    ([("if i == 0 {", "if i == 1 {")], "baseRound", "1"),
    ([("(1..=ef_leaf_matrices)", "(0..=ef_leaf_matrices)")], "leastMatrices", "0"),
]
STREAM_REJECTED = [
    ("host.final_pow.write(witness);", ""),
    ("host.final_pow.write(witness);", "host.final_pow.write(witness); host.final_pow.write(witness);"),
    ("for p in &host.folding_pow {", "for p in host.folding_pow.iter().rev() {"),
    (FINAL_READ, "final_poly: host.final_poly.iter().rev().map(|c| c.read(builder)).collect(),"),
    ("l.values.concat()", "l.values.iter().rev().flatten().copied().collect()"),
    ("m.len() % D == 0", "m.len() % D == 1"),
    ("final_pow: whir.final_pow.0,", "final_pow: whir.folding_pow[0].0,"),
    ("c.iter().copied()", "c.iter().rev().copied()"),
]


def stream_controls(repo):
    source = (repo / CIRCUIT.directory / "src/whir_circuit.rs").read_text()
    baseline = (ROOT / STREAM_MODULE).read_text()

    def edited(pairs):
        text = source
        for before, after in pairs:
            require(text.count(before) == 1, f"Cannot identify WHIR stream site {before}")
            text = text.replace(before, after)
        return text

    with tempfile.TemporaryDirectory(dir=WORK) as directory:
        path = Path(directory) / "stream.rs"
        path.write_text(source)
        require(extract_whir(path, "whir_stream") == baseline, "Stale WHIR stream")
        for pairs, name, value in STREAM_EDITS:
            path.write_text(edited(pairs))
            generated = extract_whir(path, "whir_stream")
            delta = [b for a, b in zip(baseline.splitlines(), generated.splitlines(), strict=True)
                     if a != b]
            require(len(delta) == 1 and delta[0].startswith(f"def {name} ")
                    and delta[0].endswith(" := " + value), f"Incorrect WHIR stream for {name}: {delta}")
        for before, after in STREAM_REJECTED:
            path.write_text(edited([(before, after)]))
            try:
                extract_whir(path, "whir_stream", stderr=subprocess.PIPE)
            except subprocess.CalledProcessError as err:
                require("WHIR stream:" in err.stderr, f"Unexpected WHIR diagnostic for {before}")
            else:
                raise AssertionError(f"Accepted a changed WHIR stream at {before}")
    check_whir_stream(repo)
    print(f"PASS {len(STREAM_EDITS)} WHIR stream edits translated, {len(STREAM_REJECTED)} rejected")


def trace_fold(repo, children=None):
    if children is None:
        output = run(repo, CIRCUIT.package, "formal-fold")
    else:
        binary = WORK / "ir/dsl-target/debug/formal-fold"
        output = subprocess.check_output([binary, str(children)], cwd=repo, text=True)
    header, marker, trace = output.partition("-- FOLD MODULE\n")
    require(marker and not header, "Missing isolated fold trace")
    return trace


def check(trace, name, path, render):
    (WORK / "ir" / f"{name}.trace").write_text(trace)
    require(render(trace) == (ROOT / path).read_text(), f"Stale extraction {path}")
    print(f"PASS regenerated {path} from .work/ir/{name}.trace", flush=True)


def check_normalization():
    left = "in 3 a\nin 5 b\nset 6 sub 3 5\neq 6 #0\nend 2"
    right = "in 2 b\nin 8 a\nset 13 sub 8 2\neq 13 #0\nend 2"
    require(normalized(left) == normalized(right), "Renumbering changed the trace")
    for changed in ("sub 2 8", "add 8 2", "sub 8 #2"):
        require(normalized(left) != normalized(right.replace("sub 8 2", changed)),
                f"Normalization lost {changed}")
    print("PASS register normalization preserves opcodes, operand order and immediates")


def check_invalid():
    for bad in ("set 2 add 1 #1", "set 2 imm #2130706433", "eq 1 #0",
                "in 1 flag\nin 1 flag", "unknown 5", "set 2 imm #1\nend 2"):
        try:
            lower(bad + "\nend 1")
        except (SystemExit, ValueError):
            continue
        raise SystemExit(f"Accepted malformed trace {bad!r}")
    print("PASS malformed register streams rejected")


def controls(repo, baseline):
    binary = WORK / "ir/dsl-target/debug/formal-fold"
    empty = subprocess.run([binary, "0"], cwd=repo, text=True, capture_output=True)
    require(empty.returncode == 101 and "panicked" in empty.stderr and not empty.stdout,
            "Expected the generator to reject empty input")
    print("PASS empty input rejected by the original initializer")
    first, later, _ = lower(baseline)
    for n in (1, 2, 5):
        require(lower(trace_fold(repo, n)) == [first] + [later] * (n - 1),
                f"Transitions differ on {n} children")
    print("PASS first and repeated transitions agree for 1, 2, 3 and 5 children")
    machine = repo / CIRCUIT.directory / "src/machine"
    path = machine / "compress_jagged.rs"
    source = path.read_text()
    path.write_text(mutate(source, "sum"))
    install_fold(machine, record=False)
    changed = trace_fold(repo)
    for old, new in zip(lower(baseline), lower(changed), strict=True):
        require(old.checks == new.checks and old.count == new.count, "Unexpected check change")
        diff = [i for i, (x, y) in enumerate(zip(old.outputs, new.outputs, strict=True)) if x != y]
        require(diff == list(range(231, 236)), f"Wrong affected output lanes {diff}")
        for i in diff:
            x, y = old.outputs[i].args[0], new.outputs[i].args[0]
            require((x.op, y.op) == ("add", "sub") and x.args == y.args, "Lost sum mutation")
    require(render_fold(changed) != render_fold(baseline), "Unchanged Lean after sum mutation")
    print("PASS changing addition to subtraction changes all five sum lanes in every step")
    path.write_text(mutate(source, "position"))
    # A change to the iteration partition must fail in the slicer itself.
    try:
        install_fold(machine, record=False, capture=True)
    except subprocess.CalledProcessError as error:
        require("unsupported dependence on child position" in error.stderr, error.stderr)
    else:
        raise SystemExit("Unexpected child index accepted")
    print("PASS unsupported child position rejected")
    path.write_text(source)
    complete = machine / "complete.rs"
    original = complete.read_text()
    complete.write_text(mutate(original, "complete"))
    run(repo, "zkm-recursion-compiler", "formal-complete", rejection="valid completion rejected")
    complete.write_text(original)
    print("PASS reversing the completion comparison rejected by the native witness")


def caller_controls(repo, assertions):
    src = repo / CIRCUIT.directory / "src"
    machine = src / "machine"
    # Reuse the circuit binary registered by isolated_fold with a new driver.
    complete = machine / "complete.rs"
    original = complete.read_text()

    def extract():
        complete.write_text(original)
        install_fold(machine, record=True, isolated=True)
        output = run(repo, CIRCUIT.package, "formal-fold")
        return check_callers(assertions, output).split("-- SHRINK MODULE\n")

    callers, shrink = extract()
    require(callers == (ROOT / CALLER_MODULE).read_text(), "Stale caller extraction")
    require(shrink == (ROOT / SHRINK_MODULE).read_text(), "Stale Shrink extraction")
    print("PASS isolated regeneration of callers and Shrink")
    wrap = machine / "wrap.rs"
    wrap.write_text(mutate(wrap.read_text(), "shrink"))
    changed, after = extract()
    expected = callers.replace("p 237 = 1", "p 238 = 1")
    require(changed != callers and changed == expected and after == shrink,
            "Expected only the completion guard slot to change")
    print("PASS changing the Shrink guard moves the tested slot from 237 to 238")
    compact = repo / "crates/prover/src/shrink/compact.rs"
    compact.write_text(mutate(compact.read_text(), "host"))
    try:
        install_fold(machine, record=True, isolated=True, capture=True)
    except subprocess.CalledProcessError as error:
        require("expected one rejecting completion disjunct in verify_shrink_with" in error.stderr,
                error.stderr)
    else:
        raise SystemExit("Missing verifier completion guard accepted")
    print("PASS missing compact verifier completion guard rejected")


def main():
    check_invalid()
    check_normalization()
    tc = tomllib.loads((P3 / "toolchain.toml").read_text())["extractor"]
    os.environ["RUSTUP_TOOLCHAIN"] = tc["rust_toolchain"]
    (WORK / "ir").mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=WORK) as directory:
        repo = unpack_ziren(Path(directory))
        mix_controls(repo)
        transcript_controls(repo)
        layout_controls(repo)
        tape_controls(repo)
        stream_controls(repo)
        install_complete(repo)
        complete = run(repo, "zkm-recursion-compiler", "formal-complete")
        check(complete, "complete", COMPLETE_MODULE, render_complete)
        isolated_fold(repo)
        fold = trace_fold(repo)
        check(fold, "compose", FOLD_MODULE, render_fold)
        controls(repo, fold)
        caller_controls(repo, complete)


if __name__ == "__main__":
    main()
