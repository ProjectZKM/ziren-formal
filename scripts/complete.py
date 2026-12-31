"""Extract completion checks and their callers by running the actual Ziren recursion builder."""
from hashlib import sha256
import os
import re
import shutil
import subprocess
import tarfile
import tempfile
from pathlib import Path
import tomllib

from bounds import render_area, render_bounds, render_heights, render_prefix
from fold import render_fold
from logup import render_leaves, render_logup, render_table
from sumcheck import render_sumcheck
from zerocheck import render_zero
from sources import (AREA_MODULE, BINDING_MODULE, BOUNDS_MODULE, BRANCH_MODULE, CALLER_MODULE, CIRCUIT, COMPLETE_MODULE, DUPLEX_MODULE, FOLD_MODULE, HEIGHTS_MODULE, INNER_MODULE, KEY_MODULE,
                     LEAVES_MODULE, LOGUP_MODULE, OPENING_MODULE, P3, PINS, PREFIX_MODULE, PROGRAM_MODULE, REDUCTION_MODULE, ROOT, SHARD_MODULE, SHRINK_MODULE, SKIP_MODULE,
                     SOURCES, STACK_MODULE, SUMCHECK_MODULE, TABLE_MODULE, WHIR_MODULE, WORK, ZERO_MODULE, download, require, unpack)


def extract_complete(tmp):
    pin = PINS[CIRCUIT.repo]
    rev = pin["rev"]
    archive = SOURCES / f"{rev}.tgz"
    download(f"https://codeload.github.com/{CIRCUIT.repo}/tar.gz/{rev}",
             archive, pin["archive_sha256"])
    with tarfile.open(archive) as tar:
        tar.extractall(tmp, filter="data")
    repo = tmp / f"Ziren-{rev}"
    for rel in ("Cargo.lock", f"{CIRCUIT.directory}/src/machine/complete.rs"):
        require(sha256((repo / rel).read_bytes()).hexdigest() == pin["sha256"][rel],
                f"Ziren archive and source pin disagree for {rel}")
    manifest = tomllib.loads((repo / CIRCUIT.directory / "Cargo.toml").read_text())
    require(manifest["package"]["name"] == CIRCUIT.package, "Wrong recursion circuit crate")

    # Add a binary only in the disposable tree. The original function and its
    # imports use the pinned compiler's own dependency graph and public values.
    driver = repo / "crates/recursion/compiler/src/bin/formal-complete"
    driver.mkdir(parents=True)
    shutil.copyfile(ROOT / "scripts/recursion/assert_complete.rs", driver / "main.rs")
    shutil.copyfile(ROOT / "tests/assert_complete.rs", driver / "checks.rs")
    assertions = run(repo, "zkm-recursion-compiler", "formal-complete")
    instrument_callers(repo / CIRCUIT.directory / "src")
    callers = run(repo, CIRCUIT.package, "formal-callers")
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
    return {COMPLETE_MODULE: assertions, CALLER_MODULE: callers, SHRINK_MODULE: shrink,
            FOLD_MODULE: render_fold(fold), KEY_MODULE: render_keys(repo, keys),
            PROGRAM_MODULE: render_programs(repo), BOUNDS_MODULE: render_bounds(bounds),
            SUMCHECK_MODULE: render_sumcheck(repo, events),
            REDUCTION_MODULE: render_reduction(repo),
            BINDING_MODULE: (ROOT / "scripts/recursion/Binding.lean.in").read_text(),
            WHIR_MODULE: render_whir(repo, whir),
            OPENING_MODULE: render_opening(repo),
            STACK_MODULE: render_stack(repo, stack),
            INNER_MODULE: render_inner(repo),
            BRANCH_MODULE: render_branch(repo, branch),
            PREFIX_MODULE: render_prefix(repo, prefix),
            AREA_MODULE: render_area(area),
            HEIGHTS_MODULE: render_heights(heights),
            SHARD_MODULE: render_shard(repo),
            ZERO_MODULE: render_zero(repo, zero),
            SKIP_MODULE: render_skip(repo),
            LEAVES_MODULE: render_leaves(repo, leaves),
            TABLE_MODULE: render_table(repo, table),
            LOGUP_MODULE: render_logup(repo, layers),
            DUPLEX_MODULE: render_duplex(tmp, repo)}


def render_whir(repo, events):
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
    return (ROOT / "scripts/recursion/Whir.lean.in").read_text()


def render_opening(repo):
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
    return (ROOT / "scripts/recursion/Opening.lean.in").read_text()


def render_stack(repo, events):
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
    return (ROOT / "scripts/recursion/Stack.lean.in").read_text()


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
    template = (ROOT / "scripts/recursion/Inner.lean.in").read_text()
    args = []
    for source, lean in [("z_row", "row"), ("z_eval", "trace"),
                         ("proof_point[..half]", "(point.take half)"),
                         ("proof_point[half..]", "(point.drop half)")]:
        suffix = ".map(|e|(*e).into()).collect();"
        key = source + ".iter()"
        require(code.count(key + suffix) + code.count(key + ".rev()" + suffix) == 1,
                f"Unexpected point conversion for {source}")
        args.append(lean + (".reverse" if key + ".rev()" + suffix in code else ""))
    return template.replace("-- @args", "⟨" + ", ".join(args) + "⟩")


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
    template = (ROOT / "scripts/recursion/Branch.lean.in").read_text()
    return template.replace("  -- @table", "\n".join(cases))


def render_reduction(repo):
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
    return (ROOT / "scripts/recursion/Reduction.lean.in").read_text()


def render_shard(repo):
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
    return (ROOT / "scripts/recursion/Shard.lean.in").read_text()


def render_skip(repo):
    code = (repo / CIRCUIT.directory / "src/univariate_skip.rs").read_text()
    for marker in [
        "for _ in 0..SKIP_BITS", "zp = zp * zp;", "builder.assert_ext_ne(zp,",
        "let inv16 = C::F::from_usize(SKIP_SIZE).inverse()", "vanish * c / d",
        "(b >> i) & 1 == 1", "acc += e * w", "sums[k] = sums[k] + sums[k + 1]",
        "for &bit in lo_bits.iter().rev()", "pair[0] + bit * (pair[1] - pair[0])",
        "full_geq::<C>(hi_bits, z_extended)", "rho) * eq_eval::<C>(hi_bits, z_extended)",
    ]:
        require(marker in code, f"Unrecognized skip computation at {marker}")
    return (ROOT / "scripts/recursion/Skip.lean.in").read_text()


def render_duplex(tmp, repo):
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
    return (ROOT / "scripts/recursion/Duplex.lean.in").read_text()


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
    template = (ROOT / "scripts/recursion/Programs.lean.in").read_text()
    return template.replace("@MODES@", "\n".join(modes))


def render_keys(repo, branches):
    src = repo / CIRCUIT.directory / "src"
    require("proof.path.iter().zip(proof.index.iter().rev())" in
            (src / "merkle_tree.rs").read_text(), "Unexpected path order")
    require("vk_merkle_proofs.into_iter().zip(values).zip(digests)" in
            (src / "machine/vkey_proof.rs").read_text(), "Unexpected batch order")
    model = (ROOT / "scripts/recursion/KeyPaths.lean.in").read_text()
    chip = repo / "crates/recursion/core/src/chips/select.rs"
    lines = chip.read_text().splitlines()
    inputs = {"in1": "node i", "in2": "sibling i"}
    for slot, marker in enumerate(["@LEFT@", "@RIGHT@"], 1):
        offset = 235 + (slot - 1) * 4
        require(lines[offset].strip() == f"local.vals.out{slot},", "Unexpected Select output")
        expr = lines[offset + 1].strip().replace("local.vals.", "").replace("AB::Expr::ONE", "1")
        match = re.fullmatch(r"bit \* (in[12]) \+ \(1 - bit\) \* (in[12]),", expr)
        require(match, "Unexpected Select constraints")
        model = model.replace(marker, f"bit * {inputs[match[1]]} + (1 - bit) * {inputs[match[2]]}")
    return model.replace("@KEYS@", branches.rstrip())


def host_guards(prover):
    """Translate only the rejecting completion comparison of each root verifier."""
    guards = []
    for name, file, line in [
        ("compressedVerifier", "verify.rs", 274),
        ("shrinkVerifier", "verify.rs", 314),
        ("compactVerifier", "shrink/compact.rs", 300),
        ("zkVerifier", "compress/zk.rs", 309),
    ]:
        lines = (prover / file).read_text().splitlines()
        if file == "verify.rs":
            comparison = "if public_values.is_complete != KoalaBear::ONE {"
            reject = line
        else:
            comparison = "|| pv.is_complete != KoalaBear::ONE"
            reject = line + 3
            require(lines[line - 4].strip().startswith("if !is_root_public_values_valid(")
                    and lines[reject - 1].strip() == "{", f"Unexpected binding check in {file}")
        require(lines[line - 1].strip() == comparison and
                lines[reject].strip().startswith("return Err(MachineVerificationError::InvalidPublicValues("),
                f"Unexpected root rejection at {file}:{line}")
        guards.append(f'    println!("  | .{name} => ¬ (p {{}} ≠ 1)", COL.is_complete);')
    return "\n".join(guards)


def instrument_callers(src):
    pcs = src / "recursive_jagged_pcs.rs"
    code = pcs.read_text()
    for name in ("assert_row_count_le_cube", "assert_even_padding_split"):
        marker = f"    fn {name}<C>"
        require(code.count(marker) == 1, f"Unexpected PCS guard {name}")
        code = code.replace(marker, f"    pub(crate) fn {name}<C>")
    pcs.write_text(code)
    reduction = (ROOT / "scripts/recursion/reduction.rs").read_text()
    lines = code.splitlines()
    for name, first, last in [("inserts", 251, 263), ("product", 171, 174)]:
        reduction = reduction.replace(f"// @{name}", "\n".join(lines[first - 1:last]))
    machine = src / "machine"
    template = (ROOT / "scripts/recursion/callers.rs").read_text()
    for name, file, first, last in [
        ("compose", "compress_jagged.rs", 669, 694),
        ("normalize", "core_jagged.rs", 544, 554),
        ("shrink", "wrap.rs", 521, 524),
    ]:
        lines = (machine / file).read_text().splitlines()
        marker = f"    // @{name}"
        require(template.count(marker) == 1, f"Missing {marker}")
        template = template.replace(marker, "\n".join(lines[first - 1:last]))
    shrink = (ROOT / "scripts/recursion/shrink.rs").read_text()
    body = (machine / "wrap.rs").read_text().splitlines()[520:576]
    (machine / "formal_callers").mkdir()
    (machine / "formal_callers/reduction.rs").write_text(reduction)
    area = (ROOT / "scripts/recursion/area.rs").read_text()
    pcs_lines = code.splitlines()
    require("let mut repeated_row_counts" in pcs_lines[329], "Unexpected jagged area scan")
    (machine / "formal_callers/area.rs").write_text(
        area.replace("    // @scan", "\n".join(pcs_lines[329:372])))
    (machine / "formal_callers/shrink.rs").write_text(
        shrink.replace("    // @tail", "\n".join(body)))
    fold = (ROOT / "scripts/recursion/fold.rs").read_text()
    lines = (machine / "compress_jagged.rs").read_text().splitlines()
    require(lines[393].strip() in fold, "Unexpected Compose loop header")
    for name, first, last in [("init", 136, 161), ("loop", 395, 654), ("snapshot", 657, 672)]:
        fold = fold.replace(f"// @{name}", "\n".join(lines[first - 1:last]))
    (machine / "formal_callers/fold.rs").write_text(fold)
    shutil.copyfile(ROOT / "scripts/recursion/keys.rs", machine / "formal_callers/keys.rs")
    shutil.copyfile(ROOT / "scripts/recursion/bounds.rs", machine / "formal_callers/bounds.rs")
    shutil.copyfile(ROOT / "scripts/recursion/sumcheck.rs", machine / "formal_callers/sumcheck.rs")
    shutil.copyfile(ROOT / "scripts/recursion/duplex.rs", machine / "formal_callers/duplex.rs")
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
    whir = (ROOT / "scripts/recursion/whir.rs").read_text()
    for name, first, last in [("batch", 470, 483), ("message", 504, 506), ("next", 518, 518)]:
        whir = whir.replace(f"    // @{name}", "\n".join(lines[first-1:last]))
    (machine / "formal_callers/whir.rs").write_text(whir)
    shutil.copyfile(ROOT / "scripts/recursion/stack.rs", machine / "formal_callers/stack.rs")
    shutil.copyfile(ROOT / "scripts/recursion/branch.rs", machine / "formal_callers/branch.rs")
    shutil.copyfile(ROOT / "scripts/recursion/prefix.rs", machine / "formal_callers/prefix.rs")
    shutil.copyfile(ROOT / "scripts/recursion/skip.rs", machine / "formal_callers/skip.rs")
    logup = (ROOT / "scripts/recursion/logup.rs").read_text()
    lines = (src / "logup_gkr.rs").read_text().splitlines()
    require(lines[591].strip() == "for round_proof in round_proofs.iter() {", "Unexpected LogUp loop")
    (machine / "formal_callers/logup.rs").write_text(
        logup.replace("    // @rounds", "\n".join(lines[591:632])))
    top = (ROOT / "scripts/recursion/top.rs").read_text()
    require("let columns =" in lines[555] and "evaluate_mle_ext" in lines[589], "Unexpected LogUp input")
    (machine / "formal_callers/top.rs").write_text(
        top.replace("    // @digest", lines[548]).replace("    // @top", "\n".join(lines[555:590])))
    leaves = (ROOT / "scripts/recursion/leaves.rs").read_text()
    require("let numerator_eval_i" in lines[424], "Unexpected LogUp leaf correction")
    (machine / "formal_callers/leaves.rs").write_text(
        leaves.replace("    // @update", "\n".join(lines[424:430])))
    zero = (ROOT / "scripts/recursion/zero.rs").read_text()
    lines = (src / "zerocheck.rs").read_text().splitlines()
    for name, first, last in [("powers", 449, 457), ("term", 513, 535), ("plain", 561, 561),
                              ("modification", 600, 609), ("values", 566, 575), ("claims", 613, 622)]:
        zero = zero.replace(f"// @{name}", "\n".join(lines[first - 1:last]))
    (machine / "formal_callers/zero.rs").write_text(zero)
    shard = (ROOT / "scripts/recursion/shard.rs").read_text()
    lines = (src / "shard.rs").read_text().splitlines()
    binding = (ROOT / "scripts/recursion/binding.rs").read_text()
    require("jagged_hash_bind_in_circuit" in lines[319], "Unexpected geometry binding")
    (machine / "formal_callers/binding.rs").write_text(
        binding.replace("    // @bind", "\n".join(lines[317:356])))
    require("let has_prep_round" in lines[293], "Unexpected shard opening layout")
    (machine / "formal_callers/shard.rs").write_text(
        shard.replace("    // @claims", "\n".join(lines[293:304])))
    driver = (ROOT / "scripts/recursion/programs.rs").read_text()
    for name, file, start, end in [
        ("compose", "compress_jagged.rs", 343, 350), ("shrink", "wrap.rs", 438, 445)
    ]:
        block = (machine / file).read_text().splitlines()[start-1:end]
        driver = driver.replace(f"// @{name}_prefix", "\n".join(block))
    (machine / "formal_callers/programs.rs").write_text(driver)
    challenger = src / "challenger.rs"
    lines = challenger.read_text().splitlines(keepends=True)
    require("fn observe(" in lines[112], "Unexpected duplex implementation")
    lines.insert(113, "        crate::machine::formal_callers::observe(value.idx);\n")
    challenger.write_text("".join(lines))
    host = host_guards(src.parents[2] / "prover/src")
    (machine / "formal_callers.rs").write_text(template.replace("    // @host", host))
    with (machine / "mod.rs").open("a") as stream:
        stream.write("\npub mod formal_callers;\n")
    path = machine / "complete.rs"
    code = path.read_text()
    require(code.endswith("\n}\n"), "Unrecognized assert_complete body")
    capture = ("    super::formal_callers::record(*public_values, is_complete, "
               "builder.get_mut_operations().vec.len());\n")
    path.write_text(code[:-2] + capture + "}\n")
    (src / "bin").mkdir(exist_ok=True)
    (src / "bin/formal-callers.rs").write_text(
        "fn main() { zkm_recursion_circuit::machine::formal_callers::run(); }\n")


def run(repo, package, name):
    args = ["cargo", "run", "--locked", "-p", package, "--no-default-features", "--bin", name]
    env = dict(os.environ, CARGO_TARGET_DIR=str(WORK / "dsl-target"), CARGO_PROFILE_DEV_DEBUG="0")
    log = WORK / f"{name}.log"
    print(f"Extracting {CIRCUIT.package} with InnerConfig (log {log.relative_to(ROOT)})", flush=True)
    with log.open("w") as stream:
        result = subprocess.run(args, cwd=repo, env=env, stdout=subprocess.PIPE,
                                stderr=stream, text=True)
    require(result.returncode == 0, f"Ziren extraction failed. See {log}")
    for line in log.read_text().splitlines():
        if line.startswith("PASS "):
            print(line, flush=True)
    return result.stdout


if __name__ == "__main__":
    toolchain = tomllib.loads((P3 / "toolchain.toml").read_text())["extractor"]
    os.environ["RUSTUP_TOOLCHAIN"] = toolchain["rust_toolchain"]
    WORK.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=WORK) as directory:
        models = extract_complete(Path(directory))
    for path, model in models.items():
        require(model == (ROOT / path).read_text(), f"Stale extraction {path}")
        print(f"PASS reproduced {path}")
