"""Regenerate recursion outputs and check reviewed models against pinned Rust behavior."""
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path
import tomllib
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "tools"))
from bounds import check_area, check_bounds, check_encoding, check_heights, check_prefix
from builder_ir import check_callers, render_complete
from fold import render_fold
from logup import check_leaves, check_logup, check_table
from probe import install_complete, install_fold, run, unpack_ziren
from recursion_models import REVIEWED, check_inventory, check_models, interpolate
from sources import (AREA_MODULE, BINDING_MODULE, BOUNDS_MODULE, BRANCH_MODULE, CALLER_MODULE, CHALLENGER_MODULE,
                     CIRCUIT, COMPLETE_MODULE, DUPLEX_MODULE, FOLD_MODULE, HEIGHTS_MODULE,
                     INNER_MODULE, KEY_MODULE, LAYOUT_MODULE, LEAVES_MODULE, LOGUP_MODULE, MIXING_MODULE,
                     NATIVE_ORDER_MODULE, NATIVE_SOURCE, NATIVE_VALUES_MODULE, OPENING_MODULE, P3, PINS, PREFIX_MODULE, PROGRAM_MODULE, QUERY_MODULE, REDUCTION_MODULE, ROOT, SHARD_MODULE,
                     SHRINK_MODULE, SKIP_MODULE, STACK_MODULE, STREAM_MODULE, SUMCHECK_MODULE, TABLE_MODULE, TAPE_ORDER_MODULE,
                     WHIR_MODULE, WORK, TRANSCRIPT_MODULE, ZERO_MODULE, require, unpack)
from sumcheck import check_sumcheck
from zerocheck import check_zero


def extract_whir(path, binary, *, stderr=None):
    command = ["cargo", "run", "--locked", "--quiet", "--manifest-path",
               str(Path(__file__).parent / "ir/Cargo.toml"), "--bin", binary, "--", str(path)]
    return subprocess.check_output(command, text=True, cwd=ROOT, stderr=stderr,
                                   env=dict(os.environ, CARGO_TARGET_DIR=str(WORK / "ir-tools")))


def extract_complete(tmp):
    check_models()
    repo = unpack_ziren(tmp)
    verifier = repo / CIRCUIT.directory / "src/whir_circuit.rs"
    # Add a binary only in the disposable tree. The original function and its
    # imports use the pinned compiler's own dependency graph and public values.
    install_complete(repo)
    assertions = run(repo, "zkm-recursion-compiler", "formal-complete")
    instrument_callers(repo / CIRCUIT.directory / "src")
    observed = []
    callers = run(repo, CIRCUIT.package, "formal-callers", observed=observed)
    callers = check_callers(assertions, callers)
    callers, shrink = callers.split("-- SHRINK MODULE\n")
    shrink, fold = shrink.split("-- FOLD MODULE\n")
    fold, keys = fold.split("-- KEY MODULE\n")
    keys, bounds = keys.split("-- BOUNDS MODULE\n")
    bounds, events = bounds.split("-- SUMCHECK MODULE\n")
    events, layers = events.split("-- LOGUP MODULE\n")
    layers, table = layers.split("-- TOP MODULE\n")
    table, leaves = table.split("-- LEAF MODULE\n")
    leaves, zero = leaves.split("-- ZERO MODULE\n")
    zero, heights = zero.split("-- HEIGHT MODULE\n")
    heights, area = heights.split("-- AREA MODULE\n")
    area, prefix = area.split("-- PREFIX MODULE\n")
    prefix, branch = prefix.split("-- BRANCH MODULE\n")
    branch, stack = branch.split("-- STACK MODULE\n")
    stack, whir = stack.split("-- WHIR MODULE\n")
    whir, encoding = whir.split("-- ENCODING MODULE\n")
    check_whir_callers(repo)
    check_shard_callers(repo)
    check_whir_stream(repo)
    checks = {
        AREA_MODULE: (check_area, area),
        BINDING_MODULE: (check_binding, observed),
        BOUNDS_MODULE: (check_bounds, bounds),
        CHALLENGER_MODULE: (check_encoding, encoding, observed),
        DUPLEX_MODULE: (check_duplex, tmp, repo),
        HEIGHTS_MODULE: (check_heights, heights),
        LEAVES_MODULE: (check_leaves, repo, leaves),
        LOGUP_MODULE: (check_logup, repo, layers),
        OPENING_MODULE: (check_opening, repo),
        PREFIX_MODULE: (check_prefix, repo, prefix),
        QUERY_MODULE: (check_query, observed),
        REDUCTION_MODULE: (check_reduction, repo),
        SHARD_MODULE: (check_shard, repo),
        SKIP_MODULE: (check_skip, repo),
        STACK_MODULE: (check_stack, repo, stack),
        SUMCHECK_MODULE: (check_sumcheck, repo, events),
        TABLE_MODULE: (check_table, repo, table),
        WHIR_MODULE: (check_whir, repo, whir),
        ZERO_MODULE: (check_zero, repo, zero),
    }
    require(checks.keys() == REVIEWED.keys(), "Incomplete model checks")
    for path, (check, *args) in checks.items():
        require(check.__name__ == REVIEWED[path]["check"], f"Review the source check for {path}")
        require(check(*args) is None, f"Unexpected generated code for {path}")
        print(f"PASS {path.stem} model digest and {check.__name__}", flush=True)
    prefix_row_controls(repo)

    outputs = {
        COMPLETE_MODULE: render_complete(assertions),
        CALLER_MODULE: callers,
        SHRINK_MODULE: shrink,
        FOLD_MODULE: render_fold(fold),
        KEY_MODULE: render_keys(repo, keys),
        MIXING_MODULE: extract_whir(verifier, "whir_mix"),
        TRANSCRIPT_MODULE: extract_whir(verifier, "whir_events"),
        LAYOUT_MODULE: extract_whir(verifier, "whir_layout"),
        TAPE_ORDER_MODULE: extract_whir(verifier.parent, "shard_tape"),
        NATIVE_ORDER_MODULE: extract_whir(repo / NATIVE_SOURCE, "native_tape"),
        NATIVE_VALUES_MODULE: extract_whir(repo / NATIVE_SOURCE, "native_values"),
        STREAM_MODULE: extract_whir(verifier, "whir_stream"),
        PROGRAM_MODULE: render_programs(repo),
        INNER_MODULE: render_inner(repo),
        BRANCH_MODULE: render_branch(repo, branch),
    }
    check_inventory(outputs)
    return outputs


def check_binding(observed):
    # The compiled probe checks both rings directly and emits no Lean text.
    marker = "PASS geometry hash, conditional round binding and both inner rings"
    require(observed.count(marker) == 1, "Missing geometry binding check")


def check_shard_callers(repo):
    """Both callers observe the key and leading public values on a new challenger,
    then run the ordinary shard verifier without preceding or global rounds."""
    machine = repo / CIRCUIT.directory / "src/machine"
    for name, challenger, values in [
        ("compress_jagged", "_challenger", "_pubvals_for_aggregate"),
        ("wrap", "challenger", "public_values_raw"),
    ]:
        code = "".join((machine / f"{name}.rs").read_text().split())
        start = f"letmut{challenger}=machine.config().challenger_variable(builder);"
        prelude = (f"vk_legacy.observe_into(builder,&mut{challenger});for&pvin{values}[0..num_pv].iter()"
                   f"{{CanObserveVariable::observe(&mut{challenger},builder,pv);}}")
        require(code.count(start) == 1 and code.count(prelude) == 1
                and code.index(start) < code.index(prelude), f"Unexpected shard prelude in {name}")
        call = code[code.index("whir_verifier.verify_shard::<"):]
        call = call[:call.index(");}") if name == "wrap" else call.index(");_pubvals")]
        require(call.count(f"&mut{challenger},") == 1 and ",None,&zkm_pcs::shard_level::round_layout::"
                "TraceRoundLayout::from_round_indices(" in call, f"Unexpected shard call in {name}")
    check_main_commitment(repo)
    print("PASS shard prelude and optional rounds in both callers", flush=True)


def check_main_commitment(repo):
    """The order extractors skip the branch that observes the main commitment after the prologue.
    Only the configuration of the wrap proof, whose hash is over BN254, takes it."""
    code = {str(p.relative_to(repo)): "".join(p.read_text().split())
            for p in (repo / "crates").rglob("*.rs")}
    flag = "constOBSERVES_MAIN_COMMITMENT:bool="
    found = {(path, text.split(flag, 1)[1].split(";", 1)[0]) for path, text in code.items()
             if flag in text}
    require(found == {("crates/pcs/src/config.rs", "false"),
                      ("crates/recursion/core/src/stark/config.rs", "true")}
            and sum(text.count(flag) for text in code.values()) == 2,
            f"Unexpected configurations that observe the main commitment {found}")
    outer = code["crates/recursion/core/src/stark/config.rs"]
    require(outer[:outer.index(flag)].rsplit("impl", 1)[1].startswith("WhirRingforKoalaBearPoseidon2Outer"),
            "Unexpected ring that observes the main commitment")
    circuit = CIRCUIT.directory + "/src/hash.rs"
    hint = "fnobserves_main_commitment()->bool{"
    text = code[circuit]
    require(sum(t.count(hint) for t in code.values()) == text.count(hint) == 2
            and hint + "false}" in text
            and hint + "<Selfaszkm_pcs::WhirRing>::OBSERVES_MAIN_COMMITMENT}" in text,
            "Unexpected circuit hasher that observes the main commitment")
    override = text[:text.index(hint + "<Self")].rsplit("impl<", 1)[1]
    require("N=Bn254" in override[:override.index("{")], "Unexpected ring in the circuit hasher")


def check_whir_callers(repo):
    """Both callers size the configuration, the verifier and the stack with one height."""
    machine = repo / CIRCUIT.directory / "src/machine"
    config = ("zkm_pcs::whir::jagged::whir_config_for_profile("
              "<SCascrate::KoalaBearFriParameters>::WHIR_PROFILE,lshasusize,)")
    stack = ("crate::recursive_stacked_pcs::RecursiveStackedPcsVerifier::new("
             "crate::whir_circuit::RecursiveStackedWhirVerifier::<SC>{config:" + config +
             ",log_stacking_height:lsh,_hasher:core::marker::PhantomData,},lsh,)")
    for name in ("compress_jagged", "wrap"):
        code = "".join((machine / f"{name}.rs").read_text().split())
        require(code.count(stack) == 1, f"Unexpected WHIR configuration in {name}")
    code = "".join((repo / CIRCUIT.directory / "src/recursive_stacked_pcs.rs").read_text().split())
    for marker in [
        "let(stack_point,batch_point)=padded_point.split_at(stack_dim);",
        "letstack_dim=self.log_stacking_heightasusize;",
        "builder,commitments,stack_point,&proof.batch_evaluations,&proof.pcs_proof,challenger,",
    ]:
        require(code.count(marker) == 1, f"Unexpected stacked opening at {marker}")
    print("PASS WHIR configuration, stack height and forwarded evaluations in both callers", flush=True)


def check_whir_stream(repo):
    """The reader and the writer convert one proof, and each value takes one stream entry."""
    src = repo / CIRCUIT.directory / "src"

    def code(name):
        return "".join((src / name).read_text().split())

    shard = code("shard_level_witness.rs")
    lift = "letwhir_host=crate::whir_circuit::lift_stacked_whir(&bundle.whir_proof,2);"
    for call in ("letwhir_proof=crate::whir_circuit::read_stacked_whir_from_stream::<C,_>(&whir_host,builder,);",
                 "crate::whir_circuit::write_stacked_whir_to_stream::<C,_>(&whir_host,witness);"):
        require(shard.count(lift + call) == 1, f"Unexpected WHIR stream call at {call}")
    witness = code("witness/mod.rs")
    for marker, count in [
        ("self.iter().map(|x|x.read(builder)).collect::<Vec<_>>().try_into()", 1),
        ("forxinself.iter(){x.write(witness);}", 2),
        ("C::read_felt(builder)", 1), ("C::read_ext(builder)", 1),
        ("witness.write_felt(*self);", 1), ("witness.write_ext(*self);", 1),
    ]:
        require(witness.count(marker) == count, f"Unexpected witness access at {marker}")
    blocks = code("witness/stark.rs")
    for marker in ("self.push(Block::from(value))",
                   "self.push(Block::from(value.as_basis_coefficients_slice()))"):
        require(blocks.count(marker) == 1, f"Unexpected stream entry at {marker}")
    for name in ("compress_jagged", "wrap"):
        require(code(f"machine/{name}.rs").count("whir_proof.batch_evaluations.clone(),") == 1,
                f"Unexpected WHIR evaluations in {name}")
    core = (repo / "crates/recursion/core/src/runtime/mod.rs").read_text()
    require(core.count("pub const D: usize = 5;") == 1, "Unexpected extension degree")
    print("PASS WHIR stream calls, scalar entries and forwarded evaluations", flush=True)


QUERY_MARKERS = (
    "PASS WHIR exponent and Merkle indexing in both programs",
    "PASS WHIR single and mixed rounds, query indices, leaf paths and roots in both inner rings",
)


def check_query(observed):
    for marker in QUERY_MARKERS:
        require(observed.count(marker) == 1, f"Missing or duplicate WHIR probe {marker}")


def check_whir(repo, events):
    from logup import total
    code = "".join((repo / CIRCUIT.directory / "src/whir_circuit.rs").read_text().split())
    for marker in [
        "letk=vars-final_log;", "letfr=&all_fr[(n-vars)..(n-vars)+k];",
        "point[..k].iter().zip(fr)",
        "eq_part*=x_s*y_s+(SymbolicExt::<C::F,C::EF>::ONE-x_s)*(SymbolicExt::<C::F,C::EF>::ONE-y_s)",
        "fold_part*=SymbolicExt::<C::F,C::EF>::ONE-y_s+y_s*x_s",
        "evaluate_mle_ext::<C>(builder,&proof.final_poly,&point[k..]);",
        "Self::mono_eval_lsb::<C>(builder,&proof.final_poly,&point[k..]);",
        "total+=SymbolicExt::from(*coeff)*eq_part*f_part;",
        "total+=SymbolicExt::from(*coeff)*fold_part*f_part;",
        "builder.assert_ext_eq(total,SymbolicExt::from(claim));",
    ]:
        require(marker in code, f"Unexpected WHIR terminal expression at {marker}")
    expected = []
    for n in range(4):
        power, ws, claims = "1", ["1"], []
        for i in range(2**n):
            claims.append(f"({power}*v{i})")
            power = f"(({power}*l)+0)"
        for j in range(n):
            ws = ws + [f"({w}*x{j})" if w != "1" else f"(x{j}*1)" for w in ws]
        terms = [f"(v{i}*{w})" for i, w in enumerate(ws)]
        expected.extend([f"(((c0+c0)+c1)+c2)=({total(claims)}+0)",
                         "(((c0+(c1*r))+((c2*r)*r))+0)=y", f"({total(terms)}+0)=y"])
    require(events.splitlines() == expected, "Unexpected WHIR batch, folding or monomial trace")
    print("PASS WHIR batching, quadratic messages and monomials in both programs", flush=True)


def check_opening(repo):
    src = repo / CIRCUIT.directory / "src"
    shard = "".join((src / "shard.rs").read_text().split())
    pcs = "".join((src / "recursive_jagged_pcs.rs").read_text().split())
    for marker in [
        "*state+=round_cols.iter().sum::<usize>();Some(*state)",
        "bind_round_commitments::<C,HV,P::Proof>(builder,evaluation_proof);",
        "letcommitments=evaluation_proof.original_commitments.clone();",
        "builder,&commitments,&zerocheck_proof.point_and_eval.0,&evaluation_claims,",
    ]:
        require(marker in shard, f"Unexpected shard PCS call at {marker}")
    for marker in [
        "row_counts.iter().chain(padding_row_heights.iter())",
        "Self::assert_even_padding_split::<C>(builder,heights);",
        "ifcps.len()>=2{", "cps[cps.len()-1].as_slice()", "cps[cps.len()-2].as_slice()",
        "builder.eval(last_ps-prev_ps)", "builder.eval(high_part*low)",
        "pcs_proof.batch_evaluations[round_idx].len()", "builder.assert_felt_eq(acc,final_area)",
        "builder,original_commitments,&evaluation_point,pcs_proof,expected_eval_sym,challenger,",
    ]:
        require(marker in pcs, f"Unexpected opening step at {marker}")
    for marker in [
        # The rows are those of the column starts and of the total, for every path.
        "Self::bind_prefix_sums::<C>(builder,&repeated_row_counts,&prefix_sum_felts,"
        "&params.col_prefix_sums,&round_ends,cube_log,);",
        # `startCheck`: zero above bit 30, and bits 30 and 29 not both set.
        "forbitsinstart_bits{iflet[above@..,bit_30,bit_29]=&bits[..bits.len().saturating_sub(29)]{"
        "forbitinabove{builder.assert_felt_eq(*bit,C::F::ZERO);}"
        "builder.assert_felt_eq(*bit_30**bit_29,C::F::ZERO);}}",
        # `maxCells` and the premise `cube`, asserted while the program is built.
        "pubconstMAX_COMMITTED_CELLS:usize=3<<29;",
        "assert!(MAX_COMMITTED_CELLS+(1usize<<cube_log)<p3_koala_bear::KoalaBear::ORDER_U32asusize,",
        "assert!(committed_area<MAX_COMMITTED_CELLS,",
    ]:
        require(pcs.count(marker) == 1, f"Unexpected bound on the column starts at {marker}")
    check_prefix_rows(repo)


def check_prefix_rows(repo):
    """The lift of the prefix-sum rows, its callers and the pinned sizes of Model/Opening.lean."""
    def code(path):
        return "".join((repo / path).read_text().split())

    src = CIRCUIT.directory + "/src"
    lift = code(src + "/shard_level_witness.rs").split("pubfnlift_jagged_bundle_generic<C,HV,PP>(", 1)[1]
    lift = lift.split("fnstark_to_local_psp(", 1)[0]
    stages = ("RecursionProgramType::Core|zkm_primitives::types::RecursionProgramType::Deferred"
              "|zkm_primitives::types::RecursionProgramType::Compress);")
    for marker in [
        "letbits_per_entry=ifjagged_eval_point_len>=2{jagged_eval_point_len/2}else{max_log_row_count+1};",
        "letchip_checks_bits=matches!(builder.program_type,zkm_primitives::types::" + stages,
        "letdec_bits=bits_per_entry.min(31);",
        "ifdec_bits<=30{ifchecked{b.hint_bits_boolean_v2(v,dec_bits)}else{b.hint_bits_v2(v,dec_bits)}}"
        "else{b.num2bits_v2_f(v,dec_bits)};bits.reverse();",
        "for_in0..(bits_per_entry-dec_bits){out.push(b.constant(C::F::ZERO));}out.extend(bits);out}else{bits}",
        "letbits=num2bits_be(builder,acc,!chip_checks_bits);col_prefix_sums.push(bits);acc=builder.eval(acc+h);",
        "letbits=num2bits_be(builder,acc,true);col_prefix_sums.push(bits);",
    ]:
        require(lift.count(marker) == 1, f"Unexpected prefix-sum lift at {marker}")
    builder = code("crates/recursion/compiler/src/circuit/builder.rs")
    hinted = ("letoutput=std::iter::from_fn(||Some(self.uninit())).take(num_bits).collect::<Vec<_>>();"
              "self.push_op(DslIr::CircuitV2HintBitsF(output.clone(),num));")
    for marker in [
        "fnhint_bits_v2(&mutself,num:Felt<C::F>,num_bits:usize)->Vec<Felt<C::F>>{" + hinted + "output}",
        hinted + "for&bitinoutput.iter(){self.assert_felt_eq(bit*(bit-C::F::ONE),C::F::ZERO);}output}",
        "self.assert_felt_eq(bit*(bit-C::F::ONE),C::F::ZERO);bit*C::F::from_u32(1<<i)",
        "output.iter().rev().take(7).copied().map(SymbolicFelt::from).product::<SymbolicFelt<_>>(),",
        "forbitinoutput.iter().take(24).copied(){self.assert_felt_eq(bit*are_all_top_bits_one,C::F::ZERO);}",
    ]:
        require(builder.count(marker) == 1, f"Unexpected bit hint at {marker}")
    # Every inner caller passes the witnessed heights, so the constant branch of the lift is unused.
    passed = "max_log_row_count,&column_counts_by_round{},None,{}"
    for path, call, count in [
        ("machine/compress_jagged.rs", passed.format("_pre", "cps_heights,)"), 1),
        ("machine/core_jagged.rs", passed.format("_pre", "cps_heights,);"), 1),
        ("machine/deferred_jagged.rs", passed.format("", "chip_height_felts_pre.as_deref(),);"), 1),
        ("machine/wrap.rs", passed.format("", "Some(&chip_height_felts_pre),),"), 1),
        ("hash.rs", "max_log_row_count,column_counts_by_round,row_counts_by_round,chip_height_felts,)", 1),
    ]:
        require(code(f"{src}/{path}").count(call) == count, f"Unexpected lift caller in {path}")
    for path, name in [("machine/compress_jagged.rs", "cps_heights"), ("machine/core_jagged.rs", "cps_heights")]:
        require(f"let{name}:Option<&[Felt<C::F>]>=chip_height_felts_pre.as_deref();" in code(f"{src}/{path}")
                and "letchip_height_felts_pre:Option<Vec<Felt<C::F>>>=Some({" in code(f"{src}/{path}"),
                f"Unexpected heights in {path}")
    require("letchip_height_felts_pre:Option<Vec<Felt<C::F>>>=Some({"
            in code(src + "/machine/deferred_jagged.rs"), "Unexpected heights in the deferred caller")
    lifts = sum(code(f"{src}/{p.relative_to(repo / src)}").count("lift_jagged_bundle_generic::<")
                for p in (repo / src).rglob("*.rs"))
    require(lifts == 4, "Unexpected number of prefix-sum lift callers")
    for path, marker in [
        ("crates/pcs/src/stacked_shapes/types.rs", "pubconstCORE_MAX_LOG_ROW_COUNT:usize=22;"),
        ("crates/pcs/src/stacked_shapes/types.rs", "pubconstRECURSION_MAX_LOG_ROW_COUNT:usize=20;"),
        ("crates/pcs/src/jagged_pcs.rs", "pubconstDEFAULT_LOG_STACKING_HEIGHT:u32=21;"),
        ("crates/pcs/src/jagged.rs", "RecursionPins{prep:recursion_area_pin(1<<26),main:recursion_area_pin(1<<26)},"
                                     "RECURSION_PINS,];"),
        ("crates/pcs/src/jagged.rs", "pubconstRECURSION_PINS:RecursionPins=RecursionPins{"
                                     "prep:recursion_area_pin(1<<27),main:recursion_area_pin(1<<27)};"),
    ]:
        require(code(path).count(marker) == 1, f"Unexpected pinned size at {marker}")


def prefix_row_controls(repo):
    """Each edit of the disposable tree removes one fact of the prefix-row model and is rejected."""
    src = CIRCUIT.directory + "/src"
    edits = [
        (src + "/shard_level_witness.rs", "b.hint_bits_boolean_v2(v, dec_bits)", "b.hint_bits_v2(v, dec_bits)"),
        (src + "/shard_level_witness.rs", "num2bits_be(builder, acc, true)", "num2bits_be(builder, acc, false)"),
        (src + "/shard_level_witness.rs", "bits_per_entry.min(31)", "bits_per_entry.min(30)"),
        ("crates/recursion/compiler/src/circuit/builder.rs", "for &bit in output.iter() {",
         "for &bit in output.iter().skip(1) {"),
        ("crates/recursion/compiler/src/circuit/builder.rs", ".take(24).copied()", ".take(23).copied()"),
        (src + "/machine/wrap.rs", "Some(&chip_height_felts_pre),", "None,"),
        ("crates/pcs/src/stacked_shapes/types.rs", "CORE_MAX_LOG_ROW_COUNT: usize = 22", "CORE_MAX_LOG_ROW_COUNT: usize = 23"),
        ("crates/pcs/src/jagged.rs", "recursion_area_pin(1 << 27), main: recursion_area_pin(1 << 27)",
         "recursion_area_pin(1 << 27), main: recursion_area_pin(1 << 28)"),
    ]
    check_edits(repo, edits, check_prefix_rows)
    print(f"PASS {len(edits)} edits of the prefix-sum lift, its callers and the pinned sizes are rejected", flush=True)
    pcs = src + "/recursive_jagged_pcs.rs"
    edits = [
        (pcs, "builder.assert_felt_eq(*bit_30 * *bit_29, C::F::ZERO);", ""),
        (pcs, "bits.len().saturating_sub(29)", "bits.len().saturating_sub(28)"),
        (pcs, "                for bit in above {\n", "                for bit in above.iter().skip(1) {\n"),
        (pcs, "&params.col_prefix_sums,\n            &round_ends,", "&params.col_prefix_sums[1..],\n            &round_ends,"),
        (pcs, "MAX_COMMITTED_CELLS: usize = 3 << 29", "MAX_COMMITTED_CELLS: usize = 1 << 31"),
        (pcs, "committed_area < MAX_COMMITTED_CELLS,", "committed_area < 2 * MAX_COMMITTED_CELLS,"),
    ]
    check_edits(repo, edits, check_opening)
    print(f"PASS {len(edits)} edits of the bound on the column starts are rejected", flush=True)


def check_edits(repo, edits, check):
    """Each edit must make `check` fail. The tree is restored after it."""
    for path, before, after in edits:
        file = repo / path
        original = file.read_text()
        require(original.count(before) == 1, f"Missing control site {before!r} in {path}")
        file.write_text(original.replace(before, after))
        try:
            check(repo)
        except SystemExit:
            pass
        else:
            raise SystemExit(f"Accepted the edit {before!r} -> {after!r} in {path}")
        finally:
            file.write_text(original)
    check(repo)


def check_stack(repo, events):
    from logup import total, weights

    source = (repo / CIRCUIT.directory / "src/recursive_stacked_pcs.rs").read_text()
    require("batch_evals_flat.len() <= 1 << batch_dim" in source, "Missing stack capacity guard")
    expected = []
    for length, count in [(1, 0), (3, 1), (2, 3), (4, 5), (6, 2)]:
        dim = max(length - 3, (max(count, 1) - 1).bit_length())
        ws = [re.sub(r"x(\d+)", lambda m: f"p{int(m[1])+3}", w) for w in weights(dim)]
        vs = [f"v{i}" if i < count else "0" for i in range(2**dim)]
        rhs = total([f"({v}*{w})" for v, w in zip(vs, ws)])
        lhs = "(y+0)"
        for i in range(length, 3):
            lhs = f"({lhs}*(1-p{i}))"
        expected.append(f"({lhs}+0)=({rhs}+0)")
    require(events.splitlines() == expected, "Unexpected stacked PCS arithmetic")
    print("PASS stack adjustment, batch MLE and forwarded opening inputs on both stages", flush=True)


def render_inner(repo):
    path = repo / CIRCUIT.directory / "src/machine/compress_jagged.rs"
    code = path.read_text().split("pub fn real_jagged_evaluator_fn<C, FC>(", 1)[1]
    code = "".join(code.split())
    for marker in [
        "lethalf=proof_point.len()/2;",
        "z_col.iter().map(|e|(*e).into()).collect();",
        "partial_lagrange_symbolic::<C>(&z_col_symbolic)",
        "assert_eq!(cps.len(),real_num_cols+1,",
        "RecursionProgramType::Core|RecursionProgramType::Deferred|RecursionProgramType::Compress);",
        "b.prefix_sum_checks_v2(merged,point.clone());",
        "acc+=z_col_lagrange[k]*lagrange;felts.push(felt);",
        "Some(prev_bits)if*prev_bits==ps=>{}", "slot_of.push(distinct.len()-1);",
        "ps_acc=b.eval(*bit+two_felt*ps_acc);",
        "prefix_sum_felts.extend(slot_of.iter().map(|&s|accs[s]));",
        "precompute_eq_factors::<C>(builder,&proof_point_vec,);",
        "emit_prefix_sum_lagrange_pre::<C>(&merged,&eq_factors,);",
        "acc+=z_col_lagrange[k]*full_lagrange;", "expected_eval*=eq_factors.scale_for_len(n);",
        "builder,&z_row_symbolic,&z_eval_symbolic,&first_half_symbolic,&second_half_symbolic,",
        "expected_eval*=bp_eval;", "(jagged_eval,prefix_sum_felts)",
    ]:
        require(marker in code, f"Unexpected inner evaluator at {marker}")
    merge = "merged:Vec<Felt<C::F>>=cps[k].clone();merged.extend_from_slice(&cps[k+1]);"
    require(code.count(merge) == 2 and code.count("expected_eval+=partial;") == 2,
            "Unexpected adjacent prefix windows or chunk accumulation")
    args = []
    for source, lean in [("z_row", "row"), ("z_eval", "trace"),
                         ("proof_point[..half]", "(point.take half)"),
                         ("proof_point[half..]", "(point.drop half)")]:
        suffix = ".map(|e|(*e).into()).collect();"
        key = source + ".iter()"
        require(code.count(key + suffix) + code.count(key + ".rev()" + suffix) == 1,
                f"Unexpected point conversion for {source}")
        args.append(lean + (".reverse" if key + ".rev()" + suffix in code else ""))
    return interpolate(INNER_MODULE, {"-- @args": "⟨" + ", ".join(args) + "⟩"})


def render_branch(repo, trace):
    src = repo / CIRCUIT.directory / "src"
    code = (src / "jagged_eval_primitives.rs").read_text()
    for marker in [
        "assert!(z_row.len() > SKIP_BITS", "v.get(i).copied().unwrap_or(SymbolicExt::ZERO)",
        "next.push(*w * (one - *r));", "next.push(*w * *r);",
        "[SymbolicExt::ZERO, SymbolicExt::ZERO, SymbolicExt::ONE, SymbolicExt::ZERO]",
        "state = step(&state, layer, lsb(z_row, layer));",
        "let num_vars = z_row.len().max(z_trace.len());",
        "for layer in (SKIP_BITS..=num_vars).rev()",
        "for layer in (0..SKIP_BITS).rev()",
        "if let Some(ms_out) = TRANSITIONS[ms_in][bs]",
        "accum[ms_out as usize] += *w;", "sum += *a * *r;",
        "next.push(step(s, layer, SymbolicExt::ZERO));",
        "next.push(step(s, layer, SymbolicExt::ONE));",
        "assert_off_skip_domain(builder, z_row[0]);", "acc + w * s[0]",
    ]:
        require(marker in code, f"Unexpected branching step at {marker}")
    order = "row,lsb(z_trace,layer),lsb(prefix_sum,layer),lsb(next_prefix_sum,layer),"
    require(order in "".join(code.split()), "Unexpected branching coordinate order")
    rows = trace.splitlines()
    require(len(rows) == 4, "Expected four carry/comparison states")
    cases = ["  fun m b => match m.val with"]
    for i, row in enumerate(rows):
        cells = row.split()
        require(len(cells) == 16 and set(cells) <= set("0123-"), "Invalid transition row")
        terms = ["none" if cell == "-" else f"some {cell}" for cell in cells]
        cases.append(f"    | {i} => ([{', '.join(terms)}] : List (Option Memory))[b.val]?.getD none")
    cases.append("    | _ => none")
    return interpolate(BRANCH_MODULE, {"  -- @table": "\n".join(cases)})


def check_reduction(repo):
    src = repo / CIRCUIT.directory / "src"
    pcs = (src / "recursive_jagged_pcs.rs").read_text()
    for marker in [
        "params.col_prefix_sums.len() - 1", "num_cols.next_power_of_two().trailing_zeros()",
        "evaluate_mle_ext::<C>(builder, &column_claims, &z_col)",
        "builder.assert_ext_eq(sumcheck_claim, sumcheck_proof.claimed_sum)",
        "crate::sumcheck::PointOrder::Sample,", "sumcheck_point.as_slice(),",
        "let evaluation_point = sumcheck_proof.point_and_eval.0.clone()",
        "self.stacked_pcs_verifier.verify_untrusted_evaluation::<C, FC>(",
    ]:
        require(marker in pcs, f"Unexpected jagged reduction at {marker}")
    inner = (src / "machine/compress_jagged.rs").read_text()
    for marker in [
        "let jagged_eval = partial_sumcheck_proof.claimed_sum",
        "crate::sumcheck::verify_sumcheck::<C, FC>(builder, challenger, partial_sumcheck_proof)",
        "builder.assert_ext_eq(expected_ext, partial_sumcheck_proof.point_and_eval.1)",
    ]:
        require(marker in inner, f"Unexpected jagged evaluation at {marker}")


def check_shard(repo):
    src = repo / CIRCUIT.directory / "src"
    code = (src / "shard.rs").read_text()
    for marker in [
        "preprocessed_width(**c) > 0", "trace_rounds.membership().len(), shard_chips.len()",
        "let global_sum = verify_logup_gkr::<", "&logup_gkr_proof.logup_evaluations,",
        "opening_claims::<C, SC, A>(shard_chips, opened_values, insertion_points, trace_rounds)",
        "bind_round_commitments::<", "&zerocheck_proof.point_and_eval.0,",
        "let commitments = evaluation_proof.original_commitments.clone()",
    ]:
        require(marker in code, f"Unexpected shard input at {marker}")
    for name in ("compress_jagged", "wrap"):
        code = (src / f"machine/{name}.rs").read_text()
        require(re.search(r"TraceRoundLayout::from_round_indices\(\s*_?shard_chips.len\(\),\s*Vec::new\(\)", code),
                "Unexpected preceding round layout")


def check_skip(repo):
    code = (repo / CIRCUIT.directory / "src/univariate_skip.rs").read_text()
    for marker in [
        "for _ in 0..SKIP_BITS", "zp = zp * zp;", "builder.assert_ext_ne(zp,",
        "let inv16 = C::F::from_usize(SKIP_SIZE).inverse()", "vanish * c / d",
        "(b >> i) & 1 == 1", "acc += e * w", "sums[k] = sums[k] + sums[k + 1]",
        "for &bit in lo_bits.iter().rev()", "pair[0] + bit * (pair[1] - pair[0])",
        "full_geq::<C>(hi_bits, z_extended)", "rho) * eq_eval::<C>(hi_bits, z_extended)",
    ]:
        require(marker in code, f"Unrecognized skip computation at {marker}")


def check_duplex(tmp, repo):
    pin = PINS[CIRCUIT.repo]["p3"]
    package = next(p for p in tomllib.loads((repo / "Cargo.lock").read_text())["package"]
                   if p["name"] == "p3-challenger")
    require(package["source"].endswith("#" + PINS["p3"][pin][1]), "Unexpected host challenger")
    host = unpack(pin, tmp / "duplex") / "challenger/src/duplex_challenger.rs"
    text = host.read_text()
    for line in [
        "self.sponge_state[i] = val;", "self.sponge_state[num_absorbed..RATE].fill(F::ZERO);",
        "self.sponge_state[RATE] += F::from_u8(num_absorbed as u8);",
        "self.permutation.permute_mut(&mut self.sponge_state);",
        "self.output_buffer.extend(&self.sponge_state[..RATE]);",
        "if self.input_buffer.len() == RATE {",
        "if !self.input_buffer.is_empty() || self.output_buffer.is_empty() {",
        "self.output_buffer\n                .pop()",
    ]:
        require(line in text, f"Changed Plonky3 challenger step {line}")


def render_programs(repo):
    """Check the dispatch and projection sites used by the orchestration model."""
    machine = repo / CIRCUIT.directory / "src/machine"
    prover = repo / "crates/prover/src"
    checks = {
        machine / "compress_jagged.rs": [
            "vk_merkle_data, value_assertions);", "public_values.clone();",
            "_pubvals_for_aggregate\n    });", "whir_verifier.verify_shard::<",
            "main_commit,\n                Vec::new(),\n                public_values,",
        ],
        machine / "wrap.rs": [
            "let [(vk_legacy, proof_tuple)] = vks_and_proofs.try_into().ok().unwrap();",
            "vk_merkle_data, value_assertions);", "public_values_raw.clone(),",
            "whir_verifier.verify_shard::<", "vk.hash(builder).into_iter().zip(key_digest)",
            "PublicValuesOutputDigest::Root,\n        None,\n        Some(shape),",
        ],
        prover / "program_cache.rs": ["PublicValuesOutputDigest::Reduce,"],
        prover / "types.rs": ["inputs.extend(&cap[0]);\n        inputs.push(self.pc_start);"],
        repo / "crates/verifier/src/stark/mod.rs": [
            "self.commit.roots().iter().flat_map(|d| d.iter().copied()).collect();",
            "inputs.extend(commit_elems);\n        inputs.push(self.pc_start);",
        ],
    }
    for file, markers in checks.items():
        source = file.read_text()
        for marker in markers:
            require(marker in source, f"Unexpected call site in {file.name}: {marker}")
    modes = []
    for kind, file, line in [
        ("native", machine / "programs.rs", 197),
        ("compact", prover / "shrink/compact.rs", 119),
        ("zkCompress", prover / "compress/zk.rs", 80),
    ]:
        dispatch = file.read_text().splitlines()[line - 1]
        variant = dispatch.split("PublicValuesOutputDigest::")[1].removesuffix(",")
        mode = {"Reduce": "reduce", "ReduceToRoot": "reduceToRoot",
                "ReduceToRootStatement": "statement"}[variant]
        modes.append(f"  | .{kind} => .{mode}")
    return interpolate(PROGRAM_MODULE, {"@MODES@": "\n".join(modes)})


def render_keys(repo, branches):
    src = repo / CIRCUIT.directory / "src"
    require("proof.path.iter().zip(proof.index.iter().rev())" in
            (src / "merkle_tree.rs").read_text(), "Unexpected path order")
    require("vk_merkle_proofs.into_iter().zip(values).zip(digests)" in
            (src / "machine/vkey_proof.rs").read_text(), "Unexpected batch order")
    values = {"@KEYS@": branches.rstrip()}
    chip = repo / "crates/recursion/core/src/chips/select.rs"
    lines = chip.read_text().splitlines()
    inputs = {"in1": "node i", "in2": "sibling i"}
    for slot, marker in enumerate(["@LEFT@", "@RIGHT@"], 1):
        offset = 236 + (slot - 1) * 4
        require(lines[offset].strip() == f"local.vals.out{slot},", "Unexpected Select output")
        expr = lines[offset + 1].strip().replace("local.vals.", "").replace("AB::Expr::ONE", "1")
        match = re.fullmatch(r"bit \* (in[12]) \+ \(1 - bit\) \* (in[12]),", expr)
        require(match, "Unexpected Select constraints")
        values[marker] = f"bit * {inputs[match[1]]} + (1 - bit) * {inputs[match[2]]}"
    return interpolate(KEY_MODULE, values)


def instrument_callers(src):
    pcs = src / "recursive_jagged_pcs.rs"
    code = pcs.read_text()
    for name in ("assert_row_count_le_cube", "assert_even_padding_split", "bind_prefix_sums"):
        marker = f"    fn {name}<C>"
        require(code.count(marker) == 1, f"Unexpected PCS guard {name}")
        code = code.replace(marker, f"    pub(crate) fn {name}<C>")
    pcs.write_text(code)
    reduction = (ROOT / "Projects/Ziren/ZkmRecursionCircuit/extractor/rust/reduction.rs").read_text()
    lines = code.splitlines()
    for name, first, last in [("inserts", 256, 268), ("product", 176, 179)]:
        reduction = reduction.replace(f"// @{name}", "\n".join(lines[first - 1:last]))
    machine = src / "machine"
    (machine / "formal_callers").mkdir()
    (machine / "formal_callers/reduction.rs").write_text(reduction)
    area = (ROOT / "Projects/Ziren/ZkmRecursionCircuit/extractor/rust/area.rs").read_text()
    pcs_lines = code.splitlines()
    require("let mut repeated_row_counts" in pcs_lines[334]
            and pcs_lines[353:361] == ["        Self::bind_prefix_sums::<C>(", *(f"            {arg}," for arg in (
                "builder", "&repeated_row_counts", "&prefix_sum_felts", "&params.col_prefix_sums",
                "&round_ends", "cube_log")), "        );"], "Unexpected jagged area scan")
    (machine / "formal_callers/area.rs").write_text(
        area.replace("    // @scan", "\n".join(pcs_lines[334:361]).replace(
            "Self::bind_prefix_sums", "RecursiveJaggedPcsVerifier::<()>::bind_prefix_sums")))
    install_fold(machine, record=True)
    shutil.copyfile(ROOT / "Projects/Ziren/ZkmRecursionCircuit/extractor/rust/keys.rs", machine / "formal_callers/keys.rs")
    shutil.copyfile(ROOT / "Projects/Ziren/ZkmRecursionCircuit/extractor/rust/bounds.rs", machine / "formal_callers/bounds.rs")
    shutil.copyfile(ROOT / "Projects/Ziren/ZkmRecursionCircuit/extractor/rust/sumcheck.rs", machine / "formal_callers/sumcheck.rs")
    shutil.copyfile(ROOT / "Projects/Ziren/ZkmRecursionCircuit/extractor/rust/duplex.rs", machine / "formal_callers/duplex.rs")
    shutil.copyfile(Path(__file__).parent / "rust/encoding.rs", machine / "formal_callers/encoding.rs")
    path = src / "jagged_eval_primitives.rs"
    marker = "const TRANSITIONS: [[Option<u8>; 16]; 4]"
    source = path.read_text()
    require(source.count(marker) == 1, "Unexpected jagged transition table")
    path.write_text(source.replace(marker, "pub(crate) " + marker))
    path = src / "whir_circuit.rs"
    source = path.read_text()
    require(source.count("fn mono_eval_lsb<") == 1, "Unexpected WHIR monomial helper")
    path.write_text(source.replace("fn mono_eval_lsb<", "pub(crate) fn mono_eval_lsb<"))
    lines = source.splitlines()
    whir = (ROOT / "Projects/Ziren/ZkmRecursionCircuit/extractor/rust/whir.rs").read_text()
    for name, first, last in [("batch", 470, 483), ("message", 504, 506), ("next", 518, 518)]:
        whir = whir.replace(f"    // @{name}", "\n".join(lines[first-1:last]))
    (machine / "formal_callers/whir.rs").write_text(whir)
    for name in ("query.rs", "query_rounds.rs"):
        shutil.copyfile(Path(__file__).parent / "rust" / name, machine / "formal_callers" / name)
    shutil.copyfile(ROOT / "Projects/Ziren/ZkmRecursionCircuit/extractor/rust/stack.rs", machine / "formal_callers/stack.rs")
    shutil.copyfile(ROOT / "Projects/Ziren/ZkmRecursionCircuit/extractor/rust/branch.rs", machine / "formal_callers/branch.rs")
    shutil.copyfile(ROOT / "Projects/Ziren/ZkmRecursionCircuit/extractor/rust/prefix.rs", machine / "formal_callers/prefix.rs")
    shutil.copyfile(ROOT / "Projects/Ziren/ZkmRecursionCircuit/extractor/rust/skip.rs", machine / "formal_callers/skip.rs")
    logup = (ROOT / "Projects/Ziren/ZkmRecursionCircuit/extractor/rust/logup.rs").read_text()
    lines = (src / "logup_gkr.rs").read_text().splitlines()
    require(lines[591].strip() == "for round_proof in round_proofs.iter() {", "Unexpected LogUp loop")
    (machine / "formal_callers/logup.rs").write_text(
        logup.replace("    // @rounds", "\n".join(lines[591:632])))
    top = (ROOT / "Projects/Ziren/ZkmRecursionCircuit/extractor/rust/top.rs").read_text()
    require("let columns =" in lines[555] and "evaluate_mle_ext" in lines[589], "Unexpected LogUp input")
    (machine / "formal_callers/top.rs").write_text(
        top.replace("    // @digest", lines[548]).replace("    // @top", "\n".join(lines[555:590])))
    leaves = (ROOT / "Projects/Ziren/ZkmRecursionCircuit/extractor/rust/leaves.rs").read_text()
    require("let numerator_eval_i" in lines[424], "Unexpected LogUp leaf correction")
    (machine / "formal_callers/leaves.rs").write_text(
        leaves.replace("    // @update", "\n".join(lines[424:430])))
    zero = (ROOT / "Projects/Ziren/ZkmRecursionCircuit/extractor/rust/zero.rs").read_text()
    lines = (src / "zerocheck.rs").read_text().splitlines()
    for name, first, last in [("powers", 428, 436), ("term", 492, 514), ("plain", 540, 540),
                              ("modification", 579, 588), ("values", 545, 554), ("claims", 592, 601)]:
        zero = zero.replace(f"// @{name}", "\n".join(lines[first - 1:last]))
    (machine / "formal_callers/zero.rs").write_text(zero)
    shard = (ROOT / "Projects/Ziren/ZkmRecursionCircuit/extractor/rust/shard.rs").read_text()
    lines = (src / "shard.rs").read_text().splitlines()
    binding = (ROOT / "Projects/Ziren/ZkmRecursionCircuit/extractor/rust/binding.rs").read_text()
    require("jagged_hash_bind_in_circuit" in lines[319], "Unexpected geometry binding")
    (machine / "formal_callers/binding.rs").write_text(
        binding.replace("    // @bind", "\n".join(lines[317:356])))
    require("let has_prep_round" in lines[293], "Unexpected shard opening layout")
    (machine / "formal_callers/shard.rs").write_text(
        shard.replace("    // @claims", "\n".join(lines[293:304])))
    driver = (ROOT / "Projects/Ziren/ZkmRecursionCircuit/extractor/rust/programs.rs").read_text()
    for name, file, start, end in [
        ("compose", "compress_jagged.rs", 351, 358), ("shrink", "wrap.rs", 456, 463)
    ]:
        block = (machine / file).read_text().splitlines()[start-1:end]
        driver = driver.replace(f"// @{name}_prefix", "\n".join(block))
    (machine / "formal_callers/programs.rs").write_text(driver)
    challenger = src / "challenger.rs"
    lines = challenger.read_text().splitlines(keepends=True)
    require("fn observe(" in lines[112], "Unexpected duplex implementation")
    lines.insert(113, "        crate::machine::formal_callers::observe(value.idx);\n")
    challenger.write_text("".join(lines))
    with (machine / "mod.rs").open("a") as stream:
        stream.write("\npub mod formal_callers;\n")
    (src / "bin").mkdir(exist_ok=True)
    (src / "bin/formal-callers.rs").write_text(
        "fn main() { zkm_recursion_circuit::machine::formal_callers::run(); }\n")


if __name__ == "__main__":
    toolchain = tomllib.loads((P3 / "toolchain.toml").read_text())["extractor"]
    os.environ["RUSTUP_TOOLCHAIN"] = toolchain["rust_toolchain"]
    WORK.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=WORK) as directory:
        outputs = extract_complete(Path(directory))
    for path, fresh in outputs.items():
        require(fresh == (ROOT / path).read_text(), f"Stale extraction {path}")
        print(f"PASS reproduced {path}")
