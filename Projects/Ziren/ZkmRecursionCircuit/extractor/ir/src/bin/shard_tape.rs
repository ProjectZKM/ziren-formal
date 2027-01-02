//! Read the order in which the pinned shard verifier drives its challenger.
//! In each function every statement that mentions the challenger must match one
//! listed form exactly once. The order of the output is the order in the source.
use quote::ToTokens;
use std::{env, fs, path::Path};
use syn::{visit::Visit, Expr, Stmt};

fn text(tokens: impl ToTokens) -> String {
    let packed: String = tokens
        .to_token_stream()
        .to_string()
        .split_whitespace()
        .collect();
    packed.replace(",)", ")").replace(",}", "}")
}

struct Mentions(bool);

impl<'a> Visit<'a> for Mentions {
    fn visit_ident(&mut self, id: &'a syn::Ident) {
        self.0 |= matches!(id.to_string().as_str(), "challenger" | "_challenger");
    }
    fn visit_macro(&mut self, mac: &'a syn::Macro) {
        let body = mac.tokens.to_string();
        assert!(
            !body.contains("challenger"),
            "shard tape: challenger inside a macro"
        );
    }
}

fn mentions(s: &Stmt) -> bool {
    let mut m = Mentions(false);
    m.visit_stmt(s);
    m.0
}

/// A statement form, its tag and the forms allowed inside it when it is a loop.
/// An empty tag marks a branch that recursive shards do not take.
struct Form(&'static str, &'static str, &'static [Form]);

fn order(ss: &[Stmt], forms: &[Form], place: &str) -> Vec<(String, Vec<String>)> {
    let mut found: Vec<(String, Vec<String>)> = Vec::new();
    let mut used = vec![false; forms.len()];
    for s in ss.iter().filter(|s| mentions(s)) {
        let (key, body) = match s {
            Stmt::Expr(Expr::ForLoop(f), None) if f.attrs.is_empty() && f.label.is_none() => (
                format!("for{}in{}", text(&f.pat), text(&f.expr)),
                Some(&f.body.stmts[..]),
            ),
            Stmt::Expr(Expr::Block(b), None) if b.attrs.is_empty() && b.label.is_none() => {
                ("block".into(), Some(&b.block.stmts[..]))
            }
            _ => (text(s), None),
        };
        let i = forms
            .iter()
            .position(|f| key == f.0 || f.0.strip_suffix("...").is_some_and(|p| key.starts_with(p)))
            .unwrap_or_else(|| panic!("shard tape: unrecognized step in {place}: {key}"));
        assert!(!used[i], "shard tape: repeated step in {place}: {key}");
        used[i] = true;
        let Form(_, tag, inner) = &forms[i];
        let nested = match body {
            Some(body) if !tag.is_empty() => {
                let steps = order(body, inner, place);
                assert!(
                    steps.iter().all(|(_, n)| n.is_empty() || *n == ["word"]),
                    "shard tape: unexpected nesting in {place}"
                );
                steps.into_iter().map(|(t, _)| t).collect()
            }
            _ => Vec::new(),
        };
        if !tag.is_empty() {
            found.push(((*tag).into(), nested));
        }
    }
    assert!(
        used.iter().all(|u| *u),
        "shard tape: missing step in {place}"
    );
    found
}

struct Functions<'a>(&'a str, Vec<&'a syn::Block>);

impl<'a> Visit<'a> for Functions<'a> {
    fn visit_item_fn(&mut self, f: &'a syn::ItemFn) {
        if f.sig.ident == self.0 {
            self.1.push(&f.block);
        }
    }
    fn visit_impl_item_fn(&mut self, f: &'a syn::ImplItemFn) {
        if f.sig.ident == self.0 {
            self.1.push(&f.block);
        }
    }
    fn visit_item_mod(&mut self, _: &'a syn::ItemMod) {}
}

fn function<'a>(file: &'a syn::File, name: &'a str) -> &'a [Stmt] {
    let mut found = Functions(name, Vec::new());
    found.visit_file(file);
    let [block] = found.1[..] else {
        panic!("shard tape: expected one function {name}")
    };
    &block.stmts
}

fn flat(steps: Vec<(String, Vec<String>)>, place: &str) -> Vec<String> {
    steps
        .into_iter()
        .map(|(t, inner)| {
            assert!(inner.is_empty(), "shard tape: unexpected loop in {place}");
            t
        })
        .collect()
}

fn list(tags: &[String]) -> String {
    let items: Vec<String> = tags.iter().map(|t| format!(".{t}")).collect();
    format!("[{}]", items.join(", "))
}

fn split(steps: Vec<(String, Vec<String>)>, loops: &[&str]) -> (Vec<String>, Vec<Vec<String>>) {
    let tags = steps.iter().map(|(t, _)| t.clone()).collect();
    let inner = loops
        .iter()
        .map(|name| {
            steps
                .iter()
                .find(|(t, _)| t == name)
                .map(|(_, n)| n.clone())
                .expect("shard tape: missing loop")
        })
        .collect();
    (tags, inner)
}

/// The block of the evaluator closure that the jagged reduction calls.
fn closure(ss: &[Stmt]) -> &[Stmt] {
    let [Stmt::Expr(Expr::Closure(c), None)] = ss else {
        panic!("shard tape: changed jagged evaluator")
    };
    let Expr::Block(b) = &*c.body else {
        panic!("shard tape: changed jagged evaluator body")
    };
    &b.block.stmts
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let [_, dir] = &args[..] else {
        panic!("shard tape: expected the circuit source directory")
    };
    let load = |name: &str| {
        let source = fs::read_to_string(Path::new(dir).join(name))
            .unwrap_or_else(|_| panic!("shard tape: unreadable {name}"));
        syn::parse_file(&source).expect("shard tape: invalid Rust")
    };
    let (shard, gkr, zero) = (load("shard.rs"), load("logup_gkr.rs"), load("zerocheck.rs"));
    let (sum, pcs, stack) = (
        load("sumcheck.rs"),
        load("recursive_jagged_pcs.rs"),
        load("recursive_stacked_pcs.rs"),
    );
    let compress = load("machine/compress_jagged.rs");

    // Helpers have one meaning at every call site.
    let helper = |file, name, forms: &[Form]| order(function(file, name), forms, name);
    helper(
        &gkr,
        "sample_point",
        &[Form(
            "(0..num_variables).map(|_|challenger.sample_ext(builder)).collect()",
            "draw",
            &[],
        )],
    );
    helper(
        &gkr,
        "observe_ext_element",
        &[Form(
            "challenger.observe_slice(builder,felts);",
            "absorb",
            &[],
        )],
    );
    helper(
        &gkr,
        "observe_ext_slice",
        &[Form(
            "forvalueinslice",
            "each",
            &[Form(
                "observe_ext_element::<C,FC>(builder,challenger,*value);",
                "absorb",
                &[],
            )],
        )],
    );
    let sized = flat(
        helper(
            &gkr,
            "observe_length_prefixed_ext_slice",
            &[
                Form("challenger.observe(builder,len_felt);", "length", &[]),
                Form(
                    "observe_ext_slice::<C,FC>(builder,challenger,slice);",
                    "values",
                    &[],
                ),
            ],
        ),
        "observe_length_prefixed_ext_slice",
    );
    assert!(
        sized == ["length", "values"],
        "shard tape: changed length prefix"
    );
    helper(
        &sum,
        "observe_poly_coeffs",
        &[Form(
            "challenger.observe_slice(builder,coeffs_as_felts);",
            "absorb",
            &[],
        )],
    );
    let ordered = helper(
        &sum,
        "verify_sumcheck_with_order",
        &[
            Form(
                "observe_poly_coeffs::<C,FC>(builder,challenger,first_poly);",
                "first",
                &[],
            ),
            Form(
                "forround_polyinproof.univariate_polys.iter().skip(1)",
                "rest",
                &[
                    Form("letalpha=challenger.sample_ext(builder);", "draw", &[]),
                    Form(
                        "observe_poly_coeffs::<C,FC>(builder,challenger,round_poly);",
                        "absorb",
                        &[],
                    ),
                ],
            ),
            Form("letalpha=challenger.sample_ext(builder);", "last", &[]),
        ],
    );
    assert!(
        split(ordered, &["rest"])
            == (
                ["first", "rest", "last"].map(String::from).to_vec(),
                vec![["draw", "absorb"].map(String::from).to_vec()],
            ),
        "shard tape: changed sumcheck order"
    );
    helper(
        &sum,
        "verify_sumcheck",
        &[Form(
            "verify_sumcheck_with_order::<C,FC>(builder,challenger,proof,PointOrder::Reversed)",
            "all",
            &[],
        )],
    );
    let skip = helper(
        &sum,
        "verify_zerocheck_skip_sumcheck",
        &[
            Form(
                "observe_poly_coeffs::<C,FC>(builder,challenger,skip);",
                "first",
                &[],
            ),
            Form("letr0=challenger.sample_ext(builder);", "draw", &[]),
            Form(
                "forround_polyinproof.univariate_polys.iter().skip(1)",
                "rest",
                &[
                    Form(
                        "observe_poly_coeffs::<C,FC>(builder,challenger,round_poly);",
                        "absorb",
                        &[],
                    ),
                    Form("letalpha=challenger.sample_ext(builder);", "draw", &[]),
                ],
            ),
        ],
    );
    assert!(
        split(skip, &["rest"])
            == (
                ["first", "draw", "rest"].map(String::from).to_vec(),
                vec![["absorb", "draw"].map(String::from).to_vec()],
            ),
        "shard tape: changed skip sumcheck order"
    );

    let phases = flat(helper(&shard, "verify_shard", &[
        Form("forhinglobal.iter().flat_map(|g|g.h_star.iter())", "", &[]),
        Form("observe_shard_prologue::<C,FC>(builder,challenger,self.max_log_row_count,public_values,preceding_commitments,main_commitment,chip_height_bits,None);", "prologue", &[]),
        // Only the BN254 ring observes the main commitment itself. See `check_shard_callers`.
        Form("ifHV::observes_main_commitment(){...", "", &[]),
        Form("letglobal_sum=verify_logup_gkr::<C,SC,A,FC,EVPV>(builder,chip_metadata,logup_gkr_proof,shard_chips,opened_values,public_values,self.max_log_row_count,challenger,eval_public_values_fn,global);", "logup", &[]),
        Form("letkeccak=...", "", &[]),
        Form("ShardZerocheckVerifier::<C,SC,A>::verify_zerocheck::<FC>(builder,shard_chips,opened_values,&logup_gkr_proof.logup_evaluations,zerocheck_proof,self.max_log_row_count,public_values,challenger,keccak.as_ref());", "zerocheck", &[]),
        Form("let_prefix_sum_felts=jagged_verifier.verify_trusted_evaluations::<C,FC,JE>(builder,&commitments,&zerocheck_proof.point_and_eval.0,&evaluation_claims,evaluation_proof,insertion_points,challenger,jagged_evaluator_fn);", "opening", &[]),
    ]), "verify_shard");

    let (prologue, chip) = split(
        helper(
            &shard,
            "observe_shard_prologue",
            &[
                Form(
                    "forvalueinpublic_values.iter()",
                    "publics",
                    &[Form("challenger.observe(builder,*value);", "word", &[])],
                ),
                Form(
                    "forlimbinpreceding_commitments.iter().flatten()",
                    "preceding",
                    &[Form("challenger.observe(builder,*limb);", "word", &[])],
                ),
                Form(
                    "forlimbinmain_commitment.iter()",
                    "main",
                    &[Form("challenger.observe(builder,*limb);", "word", &[])],
                ),
                Form("challenger.observe(builder,num_chips);", "count", &[]),
                Form(
                    "for(i,(name,height_bits))inchip_height_bits.iter().enumerate()",
                    "chips",
                    &[
                        Form("challenger.observe(builder,acc);", "height", &[]),
                        Form("ifletSome(heights)=real_heights{...", "", &[]),
                        Form("challenger.observe(builder,len_felt);", "nameLength", &[]),
                        Form(
                            "forbyteinname_bytes",
                            "name",
                            &[Form("challenger.observe(builder,byte_felt);", "word", &[])],
                        ),
                    ],
                ),
            ],
        ),
        &["chips"],
    );

    let (logup, inner) = split(helper(&gkr, "verify_logup_gkr", &[
        Form("challenger.gkr_check_witness(builder,gkr_grinding_bits(),*witness);", "work", &[]),
        Form("letalpha=challenger.sample_ext(builder);", "alpha", &[]),
        Form("letbeta_seed:Vec<Ext<C::F,C::EF>>=(0..chip_metadata.beta_seed_dim).map(|_|challenger.sample_ext(builder)).collect();", "betas", &[]),
        Form("observe_ext_slice::<C,FC>(builder,challenger,numerator);", "nums", &[]),
        Form("observe_ext_slice::<C,FC>(builder,challenger,denominator);", "dens", &[]),
        Form("letmuteval_point:Vec<Ext<C::F,C::EF>>=sample_point::<C,FC>(builder,challenger,initial_num_variables);", "point", &[]),
        Form("forround_proofinround_proofs.iter()", "layers", &[
            Form("letlambda=challenger.sample_ext(builder);", "mix", &[]),
            Form("crate::sumcheck::verify_sumcheck::<C,FC>(builder,challenger,&round_proof.sumcheck_proof);", "rounds", &[]),
            Form("observe_ext_element::<C,FC>(builder,challenger,round_proof.numerator_0);", "n₀", &[]),
            Form("observe_ext_element::<C,FC>(builder,challenger,round_proof.numerator_1);", "n₁", &[]),
            Form("observe_ext_element::<C,FC>(builder,challenger,round_proof.denominator_0);", "d₀", &[]),
            Form("observe_ext_element::<C,FC>(builder,challenger,round_proof.denominator_1);", "d₁", &[]),
            Form("letlast_coordinate=challenger.sample_ext(builder);", "last", &[]),
        ]),
        Form("challenger.observe(builder,num_chips_felt);", "count", &[]),
        Form("forchip_evaluationinlogup_evaluations.chip_openings.values()", "openings", &[
            Form("observe_length_prefixed_ext_slice::<C,FC>(builder,challenger,chip_evaluation.preprocessed_trace_evaluations_full.as_deref().unwrap_or(&[]));", "prep", &[]),
            Form("observe_length_prefixed_ext_slice::<C,FC>(builder,challenger,chip_evaluation.main_trace_evaluations_full.as_deref().unwrap_or(&[]));", "main", &[]),
        ]),
    ]), &["layers", "openings"]);

    let (zerocheck, zero_side) = split(helper(&zero, "verify_zerocheck_masked", &[
        Form("letalpha=challenger.sample_ext(builder);", "folding", &[]),
        Form("letgkr_batch_open_ext=challenger.sample_ext(builder);", "batch", &[]),
        Form("letlambda=challenger.sample_ext(builder);", "mix", &[]),
        Form("letrho=zk_real_heights.map(|_|challenger.sample_ext(builder));", "", &[]),
        Form("letbinding=keccak.map(...", "", &[]),
        Form("crate::sumcheck::verify_zerocheck_skip_sumcheck::<C,FC>(builder,challenger,zerocheck_proof);", "rounds", &[]),
        Form("challenger.observe(builder,len_felt);", "count", &[]),
        Form("foropeninginopened_values.chips.iter()", "openings", &[
            Form("crate::logup_gkr::observe_length_prefixed_ext_slice::<C,FC>(builder,challenger,&opening.preprocessed.local);", "prep", &[]),
            Form("crate::logup_gkr::observe_length_prefixed_ext_slice::<C,FC>(builder,challenger,&opening.main.local);", "main", &[]),
        ]),
    ]), &["openings"]);

    let reduction = flat(helper(&pcs, "reduce_evaluations", &[
        Form("letz_col:Vec<Ext<C::F,C::EF>>=(0..num_col_variables).map(|_|challenger.sample_ext(builder)).collect();", "columns", &[]),
        Form("letrho=masked.then(||challenger.sample_ext(builder));", "", &[]),
        Form("crate::sumcheck::verify_sumcheck_with_order::<C,FC>(builder,challenger,sumcheck_proof,crate::sumcheck::PointOrder::Sample);", "outer", &[]),
        Form("let(jagged_eval,prefix_sum_felts)=jagged_evaluator_fn(builder,params,z_row,&z_col,sumcheck_point.as_slice(),jagged_eval_proof,challenger);", "evaluator", &[]),
    ]), "reduce_evaluations");
    let evaluator = flat(order(closure(function(&compress, "real_jagged_evaluator_fn")), &[
        Form("challenger.observe_slice(builder,jagged_eval_felts);", "claim", &[]),
        Form("crate::sumcheck::verify_sumcheck::<C,FC>(builder,challenger,partial_sumcheck_proof);", "inner", &[]),
    ], "real_jagged_evaluator_fn"), "real_jagged_evaluator_fn");
    let stacked = flat(helper(&stack, "verify_untrusted_evaluation", &[
        Form("whilepadded_point.len()<needed_total_dim{padded_point.push(challenger.sample_ext(builder));}", "samples", &[]),
        Form("self.recursive_pcs_verifier.verify_untrusted_evaluations(builder,commitments,stack_point,&proof.batch_evaluations,&proof.pcs_proof,challenger);", "whir", &[]),
    ]), "verify_untrusted_evaluation");
    // Another verifier in this file forwards to the function with the same name.
    let mut wrappers = Functions("verify_trusted_evaluations", Vec::new());
    wrappers.visit_file(&pcs);
    wrappers
        .1
        .retain(|b| text(b).contains("self.reduce_evaluations::<C,FC,JE>("));
    let [wrapper] = wrappers.1[..] else {
        panic!("shard tape: expected one jagged wrapper")
    };
    let phases_of_opening = flat(order(&wrapper.stmts, &[
        Form("let(jagged_eval,prefix_sum_felts,rho)=self.reduce_evaluations::<C,FC,JE>(builder,commitments,point,evaluation_claims,proof,insertion_points,challenger,jagged_evaluator_fn,false,None);", "reduction", &[]),
        Form("self.stacked_pcs_verifier.verify_untrusted_evaluation::<C,FC>(builder,original_commitments,&evaluation_point,pcs_proof,expected_eval_sym,challenger);", "stacked", &[]),
    ], "verify_trusted_evaluations"), "verify_trusted_evaluations");
    let mut opening = Vec::new();
    for phase in phases_of_opening {
        match phase.as_str() {
            "reduction" => {
                for step in &reduction {
                    match step.as_str() {
                        "evaluator" => opening.extend(evaluator.clone()),
                        _ => opening.push(step.clone()),
                    }
                }
            }
            _ => opening.extend(stacked.clone()),
        }
    }
    // The WHIR verifier must come last. Its own order is extracted separately.
    assert!(
        opening.pop().as_deref() == Some("whir") && !opening.iter().any(|t| t == "whir"),
        "shard tape: steps after the WHIR verifier"
    );

    println!(
        "-- Generated from the pinned shard verifier by shard_tape.rs.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Tape

@[expose] public section
namespace zkm_recursion_circuit.shard
open Spec.Ziren.Tape

def tapeOrder : Order where
  shard := {}
  prologue := {}
  chip := {}
  logup := {}
  layer := {}
  logupSide := {}
  zerocheck := {}
  zeroSide := {}
  opening := {}

end zkm_recursion_circuit.shard",
        list(&phases),
        list(&prologue),
        list(&chip[0]),
        list(&logup),
        list(&inner[0]),
        list(&inner[1]),
        list(&zerocheck),
        list(&zero_side[0]),
        list(&opening)
    );
}
