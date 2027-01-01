"""Regenerate the recursion chips from the pinned Rust and compare them byte for byte."""
import argparse
import os
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory
import tomllib

sys.path.insert(0, str(Path(__file__).resolve().parent / "extractor"))
from render import MODULE, probe, render
from probe import unpack_ziren
from sources import CIRCUIT, P3, ROOT, WORK, require


def toolchain():
    pins = tomllib.loads((P3 / "toolchain.toml").read_text())["extractor"]
    os.environ["RUSTUP_TOOLCHAIN"] = pins["rust_toolchain"]


def check_layers(repo):
    """The shard verifier enters the Keccak layers only for a chip that the probe rejects."""
    code = (repo / CIRCUIT.directory / "src/shard.rs").read_text()
    branch = "let keccak = shard_chips.iter().position(|chip| is_layered_chip(&chip.name())).map("
    require(code.count(branch) == 1, "Unexpected condition for the Keccak layers")
    print("PASS the Keccak layers are entered only for a layered chip", flush=True)


def check_degrees(repo):
    """The prover builds Compress and Shrink with degree 3 and Wrap with degree 9, the extracted variants."""
    code = (repo / "crates/prover/src/lib.rs").read_text()
    for name, degree in (("Compress", 3), ("Shrink", 3), ("Wrap", 9)):
        constant = f"{name.upper()}_DEGREE"
        require(len(re.findall(rf"\bconst {constant}\b", code)) == 1
                and f"const {constant}: usize = {degree};" in code, f"Unexpected degree of {name}")
        require(code.count(f"pub type {name}Air<F> = RecursionAir<F, {constant}>;") == 1
                and len(re.findall(rf"\btype {name}Air\b", code)) == 1, f"Unexpected type of the {name} machine")
    for name in ("compress", "shrink", "wrap"):
        require(f"{name.capitalize()}Air::{name}_machine(" in code, f"The prover does not build the {name} machine")
    print("PASS the prover builds Compress and Shrink with degree 3 and Wrap with degree 9", flush=True)


def check_folder(repo):
    """Both verifiers fold the constraints of each chip with the first zerocheck sample."""
    def packed(path):
        return "".join((repo / path).read_text().split())

    circuit = packed(CIRCUIT.directory + "/src/zerocheck.rs")
    for marker in [
        "shard_chips.iter().zip(opened_values.chips.iter()).enumerate().ir_par_map_collect(builder,|builder,(i,(chip,opening))|{",
        "verify_opening_shape_jagged::<C,SC,A>(chip,opening).expect(",
        "letpadded_row_adjustment=Self::compute_padded_row_adjustment_jagged(builder,chip,opening,alpha,public_values,);",
        "letconstraint_eval_ext=Self::eval_constraints_jagged(builder,chip,opening,alpha,public_values);",
        "letpra_sym:SymbolicExt<C::F,C::EF>=padded_row_adjustment.into();",
        "letce_sym:SymbolicExt<C::F,C::EF>=constraint_eval_ext.into();",
        "letconstraint_eval:SymbolicExt<C::F,C::EF>=ce_sym-pra_sym*geq_val;",
        "None=>builder.eval(eq_sym*(constraint_eval+openings_batch)),",
    ]:
        require(circuit.count(marker) == 1, f"Unexpected recursive constraint folding at {marker}")
    start = circuit.index("pubfnverify_zerocheck_masked<")
    body = circuit[start:circuit.index("fnheight_bits<", start)]
    require(body.count("letalpha=") == 1 and body.index("letalpha=challenger.sample_ext(builder);")
            < body.index("letgkr_batch_open_ext=challenger.sample_ext(builder);"),
            "Unexpected folding challenge in the recursive zerocheck")
    native = packed("crates/pcs/src/shard_level/verifier.rs")
    for marker in [
        "let_alpha:Challenge<SC>=challenger.sample_algebra_element::<Challenge<SC>>();letgkr_batch_open:",
        "recompute_zerocheck_rlc_eval_host::<SC,A>(chips,zerocheck_proof,gkr_evaluations,public_values,_alpha,gkr_batch_open,lambda,opened_values,zk_real_heights,);",
        "letce=eval_constraints_shard_host::<Val<SC>,Challenge<SC>,A>(chip,opening,alpha,public_values,);",
        "letconstraint_eval=ce-pra*geq_val;",
        "rlc_eval=rlc_eval*lambda+zerocheck_eq_val*(constraint_eval+openings_batch);",
    ]:
        require(native.count(marker) == 1, f"Unexpected native constraint folding at {marker}")
    require(native.count("letpra=compute_padded_row_adjustment_shard_host::<Val<SC>,Challenge<SC>,A>("
                         "chip,opening,alpha,public_values,);") == 2,
            "Unexpected native padding adjustment")
    folder = packed("crates/pcs/src/shard_level/constraint_folder.rs").split("#[cfg(test)]")[0]
    require(folder.count("self.accumulator=self.accumulator*self.alpha+x;") == 2
            and folder.count("accumulator:EF::ZERO,") == 2
            and folder.count("chip.eval(&mutfolder);folder.accumulator}") == 2,
            "Unexpected native constraint folder")
    print("PASS both verifiers fold each chip's constraints with the first zerocheck sample", flush=True)


def check_leaves(repo):
    """Both verifiers evaluate every lookup of a chip, on the opened row and on the zero row,
    with the shared function, and use the first samples of the LogUp phase."""
    def packed(path):
        return "".join((repo / path).read_text().split())

    loop = ("chip.sends().iter().map(|s|(s,true)).chain(chip.receives().iter().map(|r|(r,false)))")
    circuit = packed(CIRCUIT.directory + "/src/logup_gkr.rs").split("#[cfg(test)]")[0]
    call = "interaction.eval::<SymbolicExt<C::F,C::EF>,Ext<C::F,C::EF>>("
    for marker in [
        "letbetas:Vec<SymbolicExt<C::F,C::EF>>=partial_lagrange_symbolic::<C>(&beta_seed_sym);",
        "letbeta_seed_sym:Vec<SymbolicExt<C::F,C::EF>>=beta_seed.iter().map(",
        f"for(interaction,is_send)in{loop}{{",
        "(false,_)=>(alpha_sym,betas.as_slice()),",
        f"let(real_numerator,real_denominator)={call}prep,main,lookup_alpha,lookup_betas,);",
        "letpadding_main:Vec<Ext<C::F,C::EF>>=vec![zero_ext;main.len()];",
        f"let(padding_numerator,padding_denominator)={call}padding_prep.as_deref(),&padding_main,"
        "lookup_alpha,lookup_betas,);",
        "letalpha=challenger.sample_ext(builder);letbeta_seed:Vec<Ext<C::F,C::EF>>=",
    ]:
        require(circuit.count(marker) == 1, f"Unexpected recursive lookup evaluation at {marker}")
    native = packed("crates/pcs/src/shard_level/verifier.rs").split("#[cfg(test)]")[0]
    call = "lookup.eval::<Challenge<SC>,Challenge<SC>>("
    for marker in [
        "crate::zerocheck_prover::eq_mle_table::<Challenge<SC>>(&beta_seed)",
        f"for(lookup,is_send)in{loop}{{",
        "crate::logup_gkr::GlobalChallenge::select(global,lookup.scope,(alpha,beta_powers),)",
        f"let(real_numerator,real_denominator)={call}prep.as_deref(),&main,a,betas);",
        "letpadding_main:Vec<Challenge<SC>>=vec![Challenge::<SC>::ZERO;main.len()];",
        f"let(padding_numerator,padding_denominator)={call}padding_prep.as_deref(),&padding_main,a,betas,);",
        "letalpha:Challenge<SC>=challenger.sample_algebra_element::<Challenge<SC>>();letbeta_seed:Vec<Challenge<SC>>=",
    ]:
        require(native.count(marker) == 1, f"Unexpected native lookup evaluation at {marker}")
    print("PASS both verifiers evaluate each lookup of a chip with the shared function", flush=True)


def check_heights(repo):
    """The source of the height model: both verifiers tie the observed height to the degree bits
    that the masks read."""
    def packed(path):
        return "".join((repo / path).read_text().split())

    lift = packed(CIRCUIT.directory + "/src/shard_proof_variable_lift.rs")
    start = lift.index("pubfnchip_height_bits_from_opened_degrees<")
    lift = lift[start:lift.index("pubfnchip_height_felts_from_opened_degrees<", start)]
    shard = packed(CIRCUIT.directory + "/src/shard.rs")
    zero = packed(CIRCUIT.directory + "/src/zerocheck.rs")
    builder = packed("crates/recursion/compiler/src/circuit/builder.rs")
    native = packed("crates/pcs/src/shard_level/verifier.rs")
    for text, markers in [
        (lift, ["letdegree:&[Ext<C::F,C::EF>]=opened_values.chips.get(idx).map(|c|c.degree.as_slice()).unwrap_or(&[]);",
                "fordindegree.iter(){acc_ext=builder.eval(acc_ext*two+*d);}",
                "C::ext2felt(builder,acc_ext)[0]",
                "letmutbits:Vec<Felt<C::F>>=builder.num2bits_v2_f(height_felt,bit_len);bits.reverse();"]),
        (shard, ["forbitinheight_bits.iter(){letnext:Felt<C::F>=builder.eval(*bit+acc*two);acc=next;}"
                 "challenger.observe(builder,acc);"]),
        (zero, ["letdegree=&opening.degree;",
                "builder.assert_ext_eq(*x*(*x-SymbolicExt::ONE),SymbolicExt::ZERO);",
                "ifi>=1{builder.assert_ext_eq(*x**degree_symbolic.first().unwrap(),SymbolicExt::ZERO,);}"]),
        (builder, ["self.assert_felt_eq(bit*(bit-C::F::ONE),C::F::ZERO);bit*C::F::from_u32(1<<i)}).sum();",
                   "self.assert_felt_eq(x,num);output}"]),
        (native, ["letexpected=height_bits::<Challenge<SC>>(h,self.max_log_row_count+1);"
                  "ifopening.quotient.first().map(|v|v.as_slice())!=Some(expected.as_slice()){returnErr(",
                  "ifh>1usize<<self.max_log_row_count{returnErr(",
                  "leth=proof.chip_heights.get(name.as_str()).copied().unwrap_or(0);"
                  "challenger.observe(Val::<SC>::from_u64(hasu64));"]),
    ]:
        for marker in markers:
            require(text.count(marker) == 1, f"Unexpected source of the chip heights at {marker}")
    print("PASS both verifiers observe the height whose bits the masks read", flush=True)


def check_kinds(repo, outputs):
    """The model has one operation for each kind the pinned compiler accepts, and the sample uses every one."""
    model = (ROOT / MODULE / "Model/Compiler.lean").read_text()
    start = model.index("inductive Ir where")
    kinds = set(re.findall(r"\| (\w+)", model[start:model.index("\n\n", start)]))
    compiler = (repo / "crates/recursion/compiler/src/circuit/compiler.rs").read_text()
    accepted = set(re.findall(r"DslIr::(\w+)", compiler)) - {"Parallel"}
    require(kinds == accepted, f"The model and the compiler differ in {sorted(kinds ^ accepted)}")
    sample = outputs[MODULE / "Generated/Compiled.lean"]
    sample = sample[sample.index("def coverageIr"):sample.index("def coverageOps")]
    used = set(re.findall(r"^  \.(\w+)", sample, re.M))
    require(used == kinds, f"The coverage program lacks {sorted(kinds - used)}")
    print(f"PASS the model and the coverage program have the {len(kinds)} kinds the compiler accepts", flush=True)


def main(write):
    toolchain()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as directory:
        repo = unpack_ziren(Path(directory))
        check_layers(repo)
        check_degrees(repo)
        check_folder(repo)
        check_leaves(repo)
        check_heights(repo)
        outputs = render(probe(repo))
        check_kinds(repo, outputs)
    for path, text in outputs.items():
        if write:
            (ROOT / path).write_text(text)
        require((ROOT / path).read_text() == text, f"Stale extraction {path}. Review it with --write.")
        print(f"PASS reproduced {path}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh the generated modules")
    main(parser.parse_args().write)
