//! Read the order in which the pinned native verifier drives its challenger,
//! in the alphabet of the recursive shard verifier. In each function every
//! statement that mentions a challenger must match one listed form exactly once.
//! The order of the output is the order in the source.
use quote::ToTokens;
use std::{env, fs, path::Path};
use syn::{visit::Visit, Expr, Stmt};

fn text(tokens: impl ToTokens) -> String {
    let packed: String = tokens
        .to_token_stream()
        .to_string()
        .split_whitespace()
        .collect();
    packed.replace(",)", ")").replace(",}", "}").replace(",>", ">")
}

struct Mentions(bool);

impl<'a> Visit<'a> for Mentions {
    fn visit_ident(&mut self, id: &'a syn::Ident) {
        self.0 |= id.to_string().contains("challenger");
    }
    fn visit_macro(&mut self, mac: &'a syn::Macro) {
        let body = mac.tokens.to_string();
        assert!(
            !body.contains("challenger"),
            "native tape: challenger inside a macro"
        );
    }
}

fn mentions(s: &Stmt) -> bool {
    let mut m = Mentions(false);
    m.visit_stmt(s);
    m.0
}

/// A statement form, its tag and the forms allowed inside it when it is a loop.
/// An empty tag marks a statement without a step for a recursive shard: a
/// branch that such a shard does not take, or another name for the challenger.
struct Form(&'static str, &'static str, &'static [Form]);

fn key(s: &Stmt) -> (String, Option<&[Stmt]>) {
    match s {
        Stmt::Expr(Expr::ForLoop(f), None) if f.attrs.is_empty() && f.label.is_none() => (
            format!("for{}in{}", text(&f.pat), text(&f.expr)),
            Some(&f.body.stmts[..]),
        ),
        _ => (text(s), None),
    }
}

/// The tags in source order. A loop is written `tag(inner,...)`.
fn order(ss: &[Stmt], forms: &[Form], place: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut used = vec![false; forms.len()];
    for s in ss.iter().filter(|s| mentions(s)) {
        let (key, body) = key(s);
        let i = forms
            .iter()
            .position(|f| key == f.0 || f.0.strip_suffix("...").is_some_and(|p| key.starts_with(p)))
            .unwrap_or_else(|| panic!("native tape: unrecognized step in {place}: {key}"));
        assert!(!used[i], "native tape: repeated step in {place}: {key}");
        used[i] = true;
        let Form(_, tag, inner) = &forms[i];
        match body {
            _ if tag.is_empty() => {}
            Some(body) => found.push(format!("{tag}({})", order(body, inner, place).join(","))),
            None => found.push((*tag).into()),
        }
    }
    assert!(
        used.iter().all(|u| *u),
        "native tape: missing step in {place}"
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
    fn visit_item_mod(&mut self, m: &'a syn::ItemMod) {
        if !m.attrs.iter().any(|a| text(a) == "#[cfg(test)]") {
            syn::visit::visit_item_mod(self, m);
        }
    }
}

fn functions<'a>(file: &'a syn::File, name: &'a str) -> Vec<&'a [Stmt]> {
    let mut found = Functions(name, Vec::new());
    found.visit_file(file);
    found.1.iter().map(|b| &b.stmts[..]).collect()
}

fn function<'a>(file: &'a syn::File, name: &'a str) -> &'a [Stmt] {
    let [block] = functions(file, name)[..] else {
        panic!("native tape: expected one function {name}")
    };
    block
}

fn list(tags: &[String]) -> String {
    let items: Vec<String> = tags.iter().map(|t| format!(".{t}")).collect();
    format!("[{}]", items.join(", "))
}

/// Replace the loop `name(...)` by its tag and return what it contains.
fn open(steps: &mut [String], name: &str) -> Vec<String> {
    let step = steps
        .iter_mut()
        .find(|s| s.starts_with(&format!("{name}(")))
        .unwrap_or_else(|| panic!("native tape: missing loop {name}"));
    let inner = step[name.len() + 1..step.len() - 1].to_string();
    *step = name.into();
    let mut parts = vec![String::new()];
    let mut depth = 0;
    for c in inner.chars() {
        match c {
            ',' if depth == 0 => parts.push(String::new()),
            _ => {
                depth += (c == '(') as i32 - (c == ')') as i32;
                parts.last_mut().unwrap().push(c);
            }
        }
    }
    parts
}

/// Replace a call by the steps of the function it enters.
fn enter(steps: Vec<String>, call: &str, body: &[String]) -> Vec<String> {
    assert!(
        steps.iter().filter(|s| *s == call).count() == 1,
        "native tape: expected one {call}"
    );
    steps
        .into_iter()
        .flat_map(|s| if s == call { body.to_vec() } else { vec![s] })
        .collect()
}

/// An extension element is observed as its base coefficients.
const LIMBS: &[Form] = &[Form("challenger.observe(*basis);", "word", &[])];

/// The closure that verifies one shard, inside the span that wraps it.
struct Closure<'a>(Vec<&'a [Stmt]>);

impl<'a> Visit<'a> for Closure<'a> {
    fn visit_local(&mut self, l: &'a syn::Local) {
        if text(&l.pat) != "verify_one" {
            return syn::visit::visit_local(self, l);
        }
        let Some(syn::LocalInit { expr, .. }) = &l.init else {
            panic!("native tape: changed shard closure")
        };
        let Expr::Closure(outer) = &**expr else {
            panic!("native tape: changed shard closure")
        };
        let Expr::Block(b) = &*outer.body else {
            panic!("native tape: changed shard closure")
        };
        let [Stmt::Expr(Expr::MethodCall(call), None)] = &b.block.stmts[..] else {
            panic!("native tape: changed shard span")
        };
        assert!(
            call.method == "in_scope" && call.args.len() == 1 && !mentions(&Stmt::Expr((*call.receiver).clone(), None)),
            "native tape: changed shard span"
        );
        let Expr::Closure(inner) = &call.args[0] else {
            panic!("native tape: changed shard span")
        };
        let Expr::Block(b) = &*inner.body else {
            panic!("native tape: changed shard span")
        };
        self.0.push(&b.block.stmts);
    }
}

/// The names of the parameters of a function.
struct Inputs<'a>(&'a str, Vec<Vec<String>>);

impl<'a> Inputs<'a> {
    fn push(&mut self, sig: &'a syn::Signature) {
        if sig.ident == self.0 {
            self.1.push(sig.inputs.iter().map(text).collect());
        }
    }
}

impl<'a> Visit<'a> for Inputs<'a> {
    fn visit_item_fn(&mut self, f: &'a syn::ItemFn) {
        self.push(&f.sig);
    }
    fn visit_impl_item_fn(&mut self, f: &'a syn::ImplItemFn) {
        self.push(&f.sig);
    }
}

fn inputs(file: &syn::File, name: &str) -> Vec<String> {
    let mut found = Inputs(name, Vec::new());
    found.visit_file(file);
    let [inputs] = &found.1[..] else {
        panic!("native tape: expected one function {name}")
    };
    inputs.clone()
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let [_, dir] = &args[..] else {
        panic!("native tape: expected the source directory of the proof system")
    };
    let load = |name: &str| {
        let source = fs::read_to_string(Path::new(dir).join(name))
            .unwrap_or_else(|_| panic!("native tape: unreadable {name}"));
        syn::parse_file(&source).expect("native tape: invalid Rust")
    };
    let (machine, outer, shard) = (
        load("machine.rs"),
        load("verifier.rs"),
        load("shard_level/verifier.rs"),
    );
    let (prover, gkr, pcs) = (
        load("shard_level/prover.rs"),
        load("logup_gkr.rs"),
        load("jagged_pcs.rs"),
    );
    let (reduce, eval, export) = (
        load("jagged_sumcheck.rs"),
        load("jagged_eval_sumcheck.rs"),
        load("whir/export.rs"),
    );
    let helper = |file, name, forms: &[Form]| order(function(file, name), forms, name);
    let same = |found: Vec<String>, expected: &str, place: &str| {
        assert!(found.join(",") == expected, "native tape: changed {place}");
    };

    // Helpers have one meaning at every call site.
    same(
        helper(
            &gkr,
            "gkr_check_witness",
            &[Form(
                "challenger.check_witness(bits,from_f(witness))",
                "work",
                &[],
            )],
        ),
        "work",
        "grinding check",
    );
    same(
        helper(
            &prover,
            "observe_length_prefixed_ext",
            &[
                Form(
                    "challenger.observe(F::from_u64(data.len()asu64));",
                    "length",
                    &[],
                ),
                Form(
                    "forvindata.iter()",
                    "values",
                    &[Form("forbasisinv.as_basis_coefficients_slice()", "limbs", LIMBS)],
                ),
            ],
        ),
        "length,values(limbs(word))",
        "length prefix",
    );
    const FIRST: Form = Form(
        "forcin&p0.coefficients",
        "first",
        &[Form("forbasisinc.as_basis_coefficients_slice()", "limbs", LIMBS)],
    );
    same(
        helper(
            &shard,
            "verify_sumcheck_host",
            &[
                FIRST,
                Form(
                    "for(i,curr)inproof.univariate_polys.iter().enumerate().skip(1)",
                    "rest",
                    &[
                        Form("letalpha:EF=challenger.sample_algebra_element::<EF>();", "draw", &[]),
                        Form(
                            "forcin&curr.coefficients",
                            "absorb",
                            &[Form("forbasisinc.as_basis_coefficients_slice()", "limbs", LIMBS)],
                        ),
                    ],
                ),
                Form("letalpha_last:EF=challenger.sample_algebra_element::<EF>();", "last", &[]),
            ],
        ),
        "first(limbs(word)),rest(draw,absorb(limbs(word))),last",
        "sumcheck order",
    );
    same(
        helper(
            &shard,
            "verify_zerocheck_skip_sumcheck_host",
            &[
                Form(
                    "forcin&skip.coefficients",
                    "first",
                    &[Form("forbasisinc.as_basis_coefficients_slice()", "limbs", LIMBS)],
                ),
                Form("letr0:EF=challenger.sample_algebra_element::<EF>();", "draw", &[]),
                Form(
                    "for(i,poly)inproof.univariate_polys.iter().enumerate().skip(1)",
                    "rest",
                    &[
                        Form(
                            "forcin&poly.coefficients",
                            "absorb",
                            &[Form("forbasisinc.as_basis_coefficients_slice()", "limbs", LIMBS)],
                        ),
                        Form("letalpha:EF=challenger.sample_algebra_element::<EF>();", "draw", &[]),
                    ],
                ),
            ],
        ),
        "first(limbs(word)),draw,rest(absorb(limbs(word)),draw)",
        "skip sumcheck order",
    );
    same(
        helper(
            &reduce,
            "observe_round_poly_evals",
            &[
                Form("challenger.observe_algebra_element(c0);", "c0", &[]),
                Form("challenger.observe_algebra_element(c1);", "c1", &[]),
                Form("challenger.observe_algebra_element(c2);", "c2", &[]),
            ],
        ),
        "c0,c1,c2",
        "round polynomial",
    );
    same(
        helper(
            &reduce,
            "verify_jagged_reduction_masked",
            &[Form(
                "for(round_idx,round)inproof.rounds.iter().enumerate()",
                "rounds",
                &[
                    Form("observe_round_poly_evals(challenger,[p0,p1,p2]);", "absorb", &[]),
                    Form("letr_i:InnerChallenge=challenger.sample_algebra_element();", "draw", &[]),
                ],
            )],
        ),
        "rounds(absorb,draw)",
        "jagged reduction",
    );
    let mut evaluator = helper(
        &eval,
        "replay_jagged_evaluation_transcript",
        &[
            Form("challenger.observe_algebra_element(psp.claimed_sum);", "claim", &[]),
            Form(
                "forpolyin&psp.univariate_polys",
                "inner",
                &[
                    Form(
                        "for&cin&poly.coefficients",
                        "absorb",
                        &[Form("challenger.observe_algebra_element(c);", "word", &[])],
                    ),
                    Form("let_alpha:InnerChallenge=challenger.sample_algebra_element();", "draw", &[]),
                ],
            ),
        ],
    );
    same(open(&mut evaluator, "inner"), "absorb(word),draw", "jagged evaluation");

    // The caller of the shard verifier.
    let keys = functions(&machine, "observe_into");
    assert!(keys.len() == 2, "native tape: expected the two keys");
    let key = keys
        .iter()
        .map(|block| {
            order(
                block,
                &[
                    Form("challenger.observe(self.commit.clone());", "commitment", &[]),
                    Form("challenger.observe(self.pc_start);", "pc", &[]),
                    Form("challenger.observe(Val::<SC>::ZERO);", "zero", &[]),
                ],
                "observe_into",
            )
        })
        .reduce(|a, b| {
            assert!(a == b, "native tape: the keys are observed differently");
            a
        })
        .unwrap();
    let proofs = function(&machine, "verify_shard_proofs");
    let mut caller = order(
        proofs,
        &[
            Form("vk.observe_into(challenger);", "key", &[]),
            Form("letbase_challenger=&*challenger;", "", &[]),
            Form("letfailed_shard=tracing::debug_span!(\"verifyshardproofs\").in_scope(||{...", "shards", &[]),
        ],
        "verify_shard_proofs",
    );
    let mut closure = Closure(Vec::new());
    for s in proofs {
        closure.visit_stmt(s);
    }
    let [one] = closure.0[..] else {
        panic!("native tape: expected one shard closure")
    };
    let each = order(
        one,
        &[
            Form("letmutshard_challenger=base_challenger.clone();", "", &[]),
            Form(
                "shard_challenger.observe_slice(&shard_proof.public_values[0..self.num_pv_elts()]);",
                "publics",
                &[],
            ),
            Form(
                "Verifier::verify_shard(&self.config,vk,&chips,prep_chip_dims,&mutshard_challenger,shard_proof,self.recursion_pins(),has_pv_buses,self.global_round().as_slice(),None,self.max_log_row_count).map_err(MachineVerificationError::InvalidShardProof)",
                "shard",
                &[],
            ),
        ],
        "verify_shard_proofs",
    );
    caller = enter(caller, "shards", &each);
    same(
        helper(
            &outer,
            "verify_shard",
            &[Form(
                "shard_verifier.verify_shard::<SC,A>(vk,chips,prep_chip_dims,jagged_whir_proof.as_ref(),challenger,num_pv_elts,pinned,machine_has_pv_buses,preceding_rounds,global_challenge).map_err(...",
                "all",
                &[],
            )],
        ),
        "all",
        "shard wrapper",
    );

    // The prologue is written inside the shard verifier, before the lookups.
    let mut phases = helper(&shard, "verify_shard", &[
        Form("for&hinglobal_challenge.iter().flat_map(|g|g.h_star.iter())", "", &[]),
        Form("for&pvinproof.public_values.iter()", "publics", &[Form("challenger.observe(pv);", "word", &[])]),
        Form("for&cinproof.preceding_rounds.iter().flat_map(|round|round.commitment.iter())", "preceding", &[Form("challenger.observe(c);", "word", &[])]),
        Form("for&cinproof.main_commitment.iter()", "main", &[Form("challenger.observe(c);", "word", &[])]),
        Form("challenger.observe(num_chips);", "count", &[]),
        Form("for(i,chip)inchips.iter().enumerate()", "chips", &[
            Form("challenger.observe(Val::<SC>::from_u64(hasu64));", "height", &[]),
            Form("ifletSome(heights)=zk_real_heights.as_ref(){...", "", &[]),
            Form("challenger.observe(len_felt);", "nameLength", &[]),
            Form("forbyteinname.bytes()", "name", &[Form("challenger.observe(Val::<SC>::from_u64(byteasu64));", "word", &[])]),
        ]),
        // Only the BN254 ring observes the main commitment itself. See `check_shard_callers`.
        Form("ifSC::OBSERVES_MAIN_COMMITMENT{...", "", &[]),
        Form("let(global_sum,mutzk_claims):(Challenge<SC>,Vec<crate::zk_mask::ZkCellClaim<Challenge<SC>>>)=match(zk_real_heights.as_deref(),zk_layout.as_ref()){(Some(heights),Some(layout))=>{ifglobal_challenge.is_some(){returnErr(JaggedShardVerifyError::LogupGkr(\"azkshardhasnogloballookups\".into()));}letclaims=crate::shard_level::row_gkr::zk::verify_logup_gkr_zk_host::<SC,A>(&proof.logup_gkr_proof,chips,&proof.opened_values,max_log_row_count,beta_seed_dim,&proof.public_values,machine_has_pv_buses,challenger,heights,layout)?;(Challenge::<SC>::ZERO,claims)}_=>(verify_logup_gkr_host::<SC,A>(&proof.logup_gkr_proof,chips,&proof.opened_values,max_log_row_count,beta_seed_dim,&proof.public_values,machine_has_pv_buses,global_challenge,challenger,None)?,Vec::new())};", "logup", &[]),
        Form("letkeccak=verify_keccak_layers::<SC,A>(chips,&proof.opened_values,&proof.logup_gkr_proof.logup_evaluations,challenger)?;", "", &[]),
        Form("letzerocheck_mask=verify_zerocheck_host::<SC,A>(chips,&proof.zerocheck_proof,&proof.logup_gkr_proof.logup_evaluations,&proof.public_values,max_log_row_count,challenger,&proof.opened_values,zk_real_heights.as_deref(),keccak.as_ref())?;", "zerocheck", &[]),
        Form("verify_jagged_pcs_host::<SC,A>(_vk,chips,prep_chip_dims,&proof.zerocheck_proof.point_and_eval.0,&proof.evaluation_proof,&proof.logup_gkr_proof.logup_evaluations,&proof.opened_values,&proof.main_commitment,&proof.chip_heights,&layout,challenger,pinned.map(|_|proof.padding_row_heights.first().map_or(0,|h|h.len())),global_challenge.is_some(),&zk_claims)?;", "opening", &[]),
    ]);
    let chip = open(&mut phases, "chips");
    for words in ["publics", "preceding", "main"] {
        same(open(&mut phases, words), "word", "prologue");
    }
    let start = phases
        .iter()
        .position(|t| t == "logup")
        .expect("native tape: missing lookups");
    let prologue: Vec<String> = phases.drain(..start).collect();
    assert!(!prologue.is_empty(), "native tape: missing prologue");
    phases.insert(0, "prologue".into());
    let mut chip = chip;
    same(open(&mut chip, "name"), "word", "chip name");

    let lookups = function(&shard, "verify_logup_gkr_host");
    let mut logup = order(lookups, &[
        Form("if!crate::logup_gkr::gkr_check_witness(challenger,crate::logup_gkr::gkr_grinding_bits(),proof.witness){...", "work", &[]),
        Form("letalpha:Challenge<SC>=challenger.sample_algebra_element::<Challenge<SC>>();", "alpha", &[]),
        Form("letbeta_seed:Vec<Challenge<SC>>=(0..beta_seed_dim).map(|_|challenger.sample_algebra_element::<Challenge<SC>>()).collect();", "betas", &[]),
        Form("for&ninnumerator.iter()", "nums", &[Form("forbasisinn.as_basis_coefficients_slice()", "limbs", LIMBS)]),
        Form("for&dindenominator.iter()", "dens", &[Form("forbasisind.as_basis_coefficients_slice()", "limbs", LIMBS)]),
        Form("letmuteval_point:Vec<Challenge<SC>>=(0..initial_num_variables).map(|_|challenger.sample_algebra_element::<Challenge<SC>>()).collect();", "point", &[]),
        Form("for(i,round_proof)inproof.round_proofs.iter().enumerate()", "layers", &[
            Form("letlambda:Challenge<SC>=challenger.sample_algebra_element::<Challenge<SC>>();", "mix", &[]),
            Form("verify_sumcheck_host::<Val<SC>,Challenge<SC>,SC::Challenger>(&round_proof.sumcheck_proof,challenger,expected_sumcheck_vars,3)?;", "rounds", &[]),
            Form("forein...", "claims", &[Form("forbasisine.as_basis_coefficients_slice()", "limbs", LIMBS)]),
            Form("letline:Challenge<SC>=challenger.sample_algebra_element::<Challenge<SC>>();", "last", &[]),
        ]),
        Form("crate::shard_level::prover::observe_logup_gkr_openings::<Val<SC>,Challenge<SC>,SC::Challenger>(challenger,chips.len(),&proof.logup_evaluations);", "tail", &[]),
    ], "verify_logup_gkr_host");
    for limbs in ["nums", "dens"] {
        same(open(&mut logup, limbs), "limbs(word)", "lookup output");
    }
    let mut layer = open(&mut logup, "layers");
    same(open(&mut layer, "claims"), "limbs(word)", "layer claims");
    // The four claims of a layer are observed in the order of the array.
    let rounds = lookups
        .iter()
        .find_map(|s| match s {
            Stmt::Expr(Expr::ForLoop(f), None) if text(&f.pat) == "(i,round_proof)" => Some(&f.body.stmts[..]),
            _ => None,
        })
        .expect("native tape: missing layers");
    let claims: Vec<String> = rounds
        .iter()
        .find_map(|s| match s {
            Stmt::Expr(Expr::ForLoop(f), None) if text(&f.pat) == "e" => match &*f.expr {
                Expr::Array(a) => Some(a.elems.iter().map(text).collect::<Vec<_>>()),
                _ => panic!("native tape: changed layer claims"),
            },
            _ => None,
        })
        .expect("native tape: missing layer claims")
        .iter()
        .map(|name| {
            let fields = [
                ("numerator_0", "n₀"),
                ("numerator_1", "n₁"),
                ("denominator_0", "d₀"),
                ("denominator_1", "d₁"),
            ];
            let bound: Vec<&str> = fields
                .iter()
                .filter(|(field, _)| {
                    rounds
                        .iter()
                        .any(|s| text(s) == format!("let{name}=round_proof.{field};"))
                })
                .map(|(_, tag)| *tag)
                .collect();
            let binders = rounds
                .iter()
                .filter(|s| text(s).starts_with(&format!("let{name}=")) || text(s).starts_with(&format!("letmut{name}")))
                .count();
            assert!(bound.len() == 1 && binders == 1, "native tape: unbound layer claim {name}");
            bound[0].to_string()
        })
        .collect();
    let layer = enter(layer, "claims", &claims);
    let mut tail = helper(&prover, "observe_logup_gkr_openings", &[
        Form("challenger.observe(F::from_u64(num_chipsasu64));", "count", &[]),
        Form("foropeninginlogup_evaluations.chip_openings.values()", "openings", &[
            Form("observe_length_prefixed_ext::<F,EF,Challenger>(challenger,opening.preprocessed_trace_evaluations_full.as_deref().unwrap_or(&[]));", "prep", &[]),
            Form("observe_length_prefixed_ext::<F,EF,Challenger>(challenger,opening.main_trace_evaluations_full.as_deref().unwrap_or(&[]));", "main", &[]),
        ]),
    ]);
    let logup_side = open(&mut tail, "openings");
    let logup = enter(logup, "tail", &tail);

    let mut tail = helper(&prover, "observe_zerocheck_openings", &[
        Form("challenger.observe(F::from_u64(num_chipsasu64));", "count", &[]),
        Form("for(prep,main)inper_chip", "openings", &[
            Form("observe_length_prefixed_ext::<F,EF,Challenger>(challenger,prep);", "prep", &[]),
            Form("observe_length_prefixed_ext::<F,EF,Challenger>(challenger,main);", "main", &[]),
        ]),
    ]);
    let zero_side = open(&mut tail, "openings");
    let zerocheck = enter(helper(&shard, "verify_zerocheck_host", &[
        Form("let_alpha:Challenge<SC>=challenger.sample_algebra_element::<Challenge<SC>>();", "folding", &[]),
        Form("letgkr_batch_open:Challenge<SC>=challenger.sample_algebra_element::<Challenge<SC>>();", "batch", &[]),
        Form("letlambda:Challenge<SC>=challenger.sample_algebra_element::<Challenge<SC>>();", "mix", &[]),
        Form("letrho:Option<Challenge<SC>>=zk_real_heights.is_some().then(||challenger.sample_algebra_element::<Challenge<SC>>());", "", &[]),
        Form("letbinding=keccak.map(|(k,claims)|(*k,ZerocheckBinding::new::<Val<SC>,_>(claims,challenger)));", "", &[]),
        Form("verify_zerocheck_skip_sumcheck_host::<Val<SC>,Challenge<SC>,SC::Challenger>(zerocheck_proof,challenger,max_log_row_count).map_err(...", "rounds", &[]),
        Form("crate::shard_level::prover::observe_zerocheck_openings::<Val<SC>,Challenge<SC>,SC::Challenger,_>(challenger,chips.len(),opened_values.chips.iter().map(|c|(c.preprocessed.local.as_slice(),c.main.local.as_slice())));", "tail", &[]),
    ]), "tail", &tail);

    // A recursive shard reaches the opening through the inner challenger,
    // which has observed the commitment in the prologue.
    same(helper(&shard, "verify_jagged_pcs_host", &[
        Form("ifTypeId::of::<SC::Challenger>()!=TypeId::of::<crate::jagged_pcs::JaggedChallenger>(){...", "", &[]),
        Form("letchallenger_any:&mutdynAny=challenger;", "", &[]),
        Form("letlb_challenger=challenger_any.downcast_mut::<crate::jagged_pcs::JaggedChallenger>().expect(...", "", &[]),
        Form("if!crate::jagged_pcs::jagged::verify_jagged_no_observe_with_profile(&chip_infos,&r_row_per_chip,&z_row_inner,&preceding_rounds,&bundle,&opened_main,lb_challenger,<SCascrate::WhirRing>::WHIR_PROFILE,zk_claims){...", "all", &[]),
    ]), "all", "opening wrapper");
    same(helper(&pcs, "verify_jagged_no_observe_with_profile", &[
        Form("verify_jagged_inner_generic(chip_infos,r_row_per_chip,z_row,bundle,challenger,jagged_mmcs(),true,profile,preceding_rounds,opened_main,zk_claims)", "all", &[]),
    ]), "all", "opening without commitment");
    assert!(
        inputs(&pcs, "verify_jagged_inner_generic")[4..7]
            .iter()
            .map(|p| p.split(':').next().unwrap())
            .eq(["challenger", "mmcs", "skip_commit_observe"]),
        "native tape: changed opening parameters"
    );
    same(helper(&pcs, "verify_jagged_inner_generic", &[
        Form("verify_jagged_inner_generic_result::<Challenger,MT>(chip_infos,r_row_per_chip,z_row,bundle,challenger,mmcs,skip_commit_observe,profile,preceding_rounds,opened_main,zk_claims).is_ok()", "all", &[]),
    ]), "all", "opening result");
    assert!(
        inputs(&pcs, "verify_jagged_inner_generic_result")[4..7]
            .iter()
            .map(|p| p.split(':').next().unwrap())
            .eq(["challenger", "mmcs", "skip_commit_observe"]),
        "native tape: changed opening parameters"
    );
    // The capture of inputs for tests only reads the challenger.
    assert!(
        inputs(&export, "capture")[0] == "challenger:&Challenger",
        "native tape: changed capture"
    );
    let mut opening = helper(&pcs, "verify_jagged_inner_generic_result", &[
        Form("if!skip_commit_observe{challenger.observe(bundle.commit.original_commitment.clone());}", "", &[]),
        Form("letz_col:Vec<InnerChallenge>=(0..num_col_vars).map(|_|challenger.sample_algebra_element()).collect();", "columns", &[]),
        Form("letjagged_rho:Option<InnerChallenge>=masked.then(||challenger.sample_algebra_element());", "", &[]),
        Form("letred_result=crate::jagged_sumcheck::verify_jagged_reduction_masked(&bundle.reduction,&packing,r_row_per_chip,opened_main,&z_col,z_row,masked,challenger);", "outer", &[]),
        Form("crate::jagged_eval_sumcheck::replay_jagged_evaluation_transcript(&bundle.jagged_eval,challenger);", "evaluator", &[]),
        Form("whileextended_z_star.len()<target_dim{letr:InnerChallenge=challenger.sample_algebra_element();extended_z_star.push(r);}", "samples", &[]),
        Form("crate::whir::export::capture(challenger,||{...", "", &[]),
        Form("letres=crate::whir::jagged::verify_whir_rounds_for_profile::<Challenger,MT>(profile,mmcs,config,bundle.commit.log_stacking_height,&commitments,&areas,&extended_z_star,whir_proof,q_at_z_adj,masks,challenger);", "whir", &[]),
    ]);
    opening = enter(opening, "evaluator", &evaluator);
    // The WHIR verifier must come last. Its own order is extracted separately.
    assert!(
        opening.pop().as_deref() == Some("whir") && !opening.iter().any(|t| t == "whir"),
        "native tape: steps after the WHIR verifier"
    );

    println!(
        "-- Generated from the pinned native verifier by native_tape.rs.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Tape

@[expose] public section
namespace zkm_pcs.shard_level
open Spec.Ziren.Tape

def nativeCaller : Caller where
  key := {}
  steps := {}

def nativeOrder : Order where
  shard := {}
  prologue := {}
  chip := {}
  logup := {}
  layer := {}
  logupSide := {}
  zerocheck := {}
  zeroSide := {}
  opening := {}

end zkm_pcs.shard_level",
        list(&key),
        list(&caller),
        list(&phases),
        list(&prologue),
        list(&chip),
        list(&logup),
        list(&layer),
        list(&logup_side),
        list(&zerocheck),
        list(&zero_side),
        list(&opening)
    );
}
