//! Translate the sizes and proof entries used by RecursiveStackedWhirVerifier::verify.
//! Arithmetic is read from the source. Statement shapes and operand names are fixed,
//! and every read of a proof field must belong to one of the recognized sites.
use std::{collections::BTreeMap, env, fs};
use syn::{
    parse::Parser, parse_quote, punctuated::Punctuated, visit::Visit, BinOp, Expr, Item, Lit, Stmt,
    Token,
};

type Names = Vec<(Expr, &'static str)>;

macro_rules! names {
    ($($rust:expr => $lean:literal),* $(,)?) => { vec![$((parse_quote!($rust), $lean)),*] };
}

/// Natural-number arithmetic over the listed operands. Subtraction is truncated in Lean.
fn translate(e: &Expr, names: &Names) -> String {
    if let Some((_, lean)) = names.iter().find(|(rust, _)| rust == e) {
        return (*lean).into();
    }
    match e {
        Expr::Paren(p) if p.attrs.is_empty() => format!("({})", translate(&p.expr, names)),
        Expr::Binary(b) if b.attrs.is_empty() => {
            let op = match b.op {
                BinOp::Add(_) => "+",
                BinOp::Sub(_) => "-",
                BinOp::Shl(_) => "<<<",
                _ => panic!("WHIR layout: unsupported operation"),
            };
            format!(
                "{} {op} {}",
                translate(&b.left, names),
                translate(&b.right, names)
            )
        }
        Expr::Lit(syn::ExprLit {
            attrs,
            lit: Lit::Int(n),
        }) if attrs.is_empty() && matches!(n.suffix(), "" | "usize") => n.base10_digits().into(),
        _ => panic!("WHIR layout: unsupported operand"),
    }
}

fn only<T>(items: impl IntoIterator<Item = T>, what: &str) -> T {
    let mut items = items.into_iter();
    let first = items
        .next()
        .unwrap_or_else(|| panic!("WHIR layout: missing {what}"));
    assert!(items.next().is_none(), "WHIR layout: ambiguous {what}");
    first
}

fn untyped(pat: &syn::Pat) -> &syn::Pat {
    match pat {
        syn::Pat::Type(p) if p.attrs.is_empty() => &p.pat,
        _ => pat,
    }
}

fn binding<'a>(ss: &'a [Stmt], pat: syn::Pat, what: &str) -> &'a Expr {
    only(
        ss.iter().filter_map(|s| match s {
            Stmt::Local(l) if l.attrs.is_empty() && *untyped(&l.pat) == pat => {
                let init = l.init.as_ref()?;
                init.diverge.is_none().then_some(&*init.expr)
            }
            _ => None,
        }),
        what,
    )
}

fn exact(ss: &[Stmt], stmt: Stmt, what: &str) {
    only(ss.iter().filter(|s| **s == stmt), what);
}

/// The right-hand side of the assertion that fixes `left`.
fn asserted(ss: &[Stmt], left: Expr, what: &str) -> Expr {
    only(
        ss.iter().filter_map(|s| match s {
            Stmt::Macro(m) if m.attrs.is_empty() && m.mac.path.is_ident("assert_eq") => {
                let args = Punctuated::<Expr, Token![,]>::parse_terminated
                    .parse2(m.mac.tokens.clone())
                    .expect("WHIR layout: invalid assertion");
                (args.len() == 3 && args[0] == left).then(|| args[1].clone())
            }
            _ => None,
        }),
        what,
    )
}

fn loop_body<'a>(ss: &'a [Stmt], pat: syn::Pat, iter: Expr, what: &str) -> (usize, &'a [Stmt]) {
    only(
        ss.iter().enumerate().filter_map(|(i, s)| match s {
            Stmt::Expr(Expr::ForLoop(f), None)
                if f.attrs.is_empty() && f.label.is_none() && *f.pat == pat && *f.expr == iter =>
            {
                Some((i, &f.body.stmts[..]))
            }
            _ => None,
        }),
        what,
    )
}

/// `(0..count).map(|_| challenger.sample_bits(builder, prev_domain_log)).collect()`
fn sampled(e: &Expr) -> &Expr {
    let parts = || {
        let Expr::MethodCall(collect) = e else {
            return None;
        };
        let Expr::MethodCall(map) = &*collect.receiver else {
            return None;
        };
        let Expr::Paren(range) = &*map.receiver else {
            return None;
        };
        let Expr::Range(r) = &*range.expr else {
            return None;
        };
        let count = r.end.as_deref()?;
        let whole: Expr = parse_quote!((0..#count)
            .map(|_| challenger.sample_bits(builder, prev_domain_log)).collect());
        (*e == whole).then_some(count)
    };
    parts().expect("WHIR layout: changed query sampling")
}

fn entry(e: &Expr, base: Expr, what: &str) -> Expr {
    match e {
        Expr::Index(i) if i.attrs.is_empty() && *i.expr == base => (*i.index).clone(),
        Expr::Reference(r) if r.attrs.is_empty() && r.mutability.is_none() => {
            entry(&r.expr, base, what)
        }
        _ => panic!("WHIR layout: changed {what}"),
    }
}

/// Reads of proof fields, witness checks and the roots passed to the Merkle check.
#[derive(Default)]
struct Reads {
    fields: BTreeMap<String, usize>,
    work: Vec<(Expr, Expr)>,
    roots: Vec<Expr>,
}

impl<'a> Visit<'a> for Reads {
    fn visit_expr_field(&mut self, e: &'a syn::ExprField) {
        if *e.base == parse_quote!(proof) {
            let syn::Member::Named(name) = &e.member else {
                panic!("WHIR layout: unnamed proof field")
            };
            *self.fields.entry(name.to_string()).or_default() += 1;
        }
        syn::visit::visit_expr_field(self, e)
    }
    fn visit_expr_method_call(&mut self, e: &'a syn::ExprMethodCall) {
        if e.method == "check_witness" {
            assert!(
                *e.receiver == parse_quote!(challenger)
                    && e.args.len() == 3
                    && e.args[0] == parse_quote!(builder),
                "WHIR layout: changed witness check"
            );
            self.work.push((e.args[1].clone(), e.args[2].clone()));
        }
        syn::visit::visit_expr_method_call(self, e)
    }
    fn visit_expr_call(&mut self, e: &'a syn::ExprCall) {
        if *e.func == parse_quote!(merkle_bind_leaf::<C, HV>) {
            assert!(
                e.args.len() == 5 && e.args[3] == parse_quote!(bits),
                "WHIR layout: changed Merkle check"
            );
            self.roots.push(e.args[4].clone());
        }
        syn::visit::visit_expr_call(self, e)
    }
    fn visit_macro(&mut self, mac: &'a syn::Macro) {
        // Assertions can inspect proof lengths. The recognized sites match them in full.
        let args = Punctuated::<Expr, Token![,]>::parse_terminated.parse2(mac.tokens.clone());
        if mac.path.is_ident("assert_eq") {
            for arg in &args.expect("WHIR layout: invalid assertion") {
                self.visit_expr(arg);
            }
        }
    }
}

fn reads(ss: &[Stmt]) -> Reads {
    let mut result = Reads::default();
    ss.iter().for_each(|s| result.visit_stmt(s));
    result
}

fn methods<'a>(file: &'a syn::File, name: &'static str) -> &'a syn::ImplItemFn {
    only(
        file.items
            .iter()
            .filter_map(|item| match item {
                Item::Impl(i) => Some(&i.items),
                _ => None,
            })
            .flatten()
            .filter_map(|item| match item {
                syn::ImplItem::Fn(f) if f.sig.ident == name => Some(f),
                _ => None,
            }),
        name,
    )
}

fn extract(source: &str) -> String {
    let file = syn::parse_file(source).expect("WHIR layout: invalid Rust");
    // The PCS layer takes the stripe counts from the evaluations it also interpolates.
    let forward: syn::Block = parse_quote!({
        let counts: Vec<usize> = batch_evaluations.iter().map(|r| r.len()).collect();
        self.verify::<C, FC, HV>(
            builder,
            commitments,
            &counts,
            stack_point,
            batch_evaluations,
            proof,
            challenger,
        );
    });
    assert!(
        methods(&file, "verify_untrusted_evaluations").block == forward,
        "WHIR layout: changed call from the PCS layer"
    );

    let body = &methods(&file, "verify").block.stmts[..];
    let (at, round) = loop_body(
        body,
        parse_quote!((r, round_cfg)),
        parse_quote!(self.config.round_parameters.iter().enumerate()),
        "round loop",
    );
    let (before, after) = (&body[..at], &body[at + 1..]);

    exact(
        before,
        parse_quote!(let lsh = self.log_stacking_height as usize;),
        "stack height",
    );
    exact(before, parse_quote!(let n = lsh;), "dimension");
    exact(
        before,
        parse_quote!(let ff = self.config.round_parameters[0].folding_factor;),
        "first folding factor",
    );
    exact(
        before,
        parse_quote!(let num_rounds = self.config.round_parameters.len();),
        "round count",
    );
    exact(
        before,
        parse_quote!(let mut folded_vars = 0usize;),
        "folded variables",
    );
    exact(
        before,
        parse_quote!(let folds: Vec<usize> =
            self.config.round_parameters.iter().map(|rp| rp.folding_factor).collect();),
        "folding schedule",
    );
    for left in [
        parse_quote!(batch_evaluations.len()),
        parse_quote!(commitments.len()),
    ] {
        assert!(
            asserted(before, left, "batch count") == parse_quote!(round_stripe_counts.len()),
            "WHIR layout: changed batch count"
        );
    }
    let (_, stripes) = loop_body(
        before,
        parse_quote!((evals, &cnt)),
        parse_quote!(batch_evaluations.iter().zip(round_stripe_counts)),
        "stripe counts",
    );
    assert!(
        asserted(stripes, parse_quote!(evals.len()), "stripe count") == parse_quote!(cnt),
        "WHIR layout: changed stripe count"
    );

    let dims = names! {
        n => "n", lsh => "n", ff => "first.fold", final_log => "final", rem => "rem",
        folded_vars => "folded",
        folds.iter().sum::<usize>() => "(cfg.rounds.map RoundParams.fold).sum",
        self.config.starting_log_inv_rate => "cfg.startRate",
        self.config.round_parameters[r + 1].folding_factor => "next.fold",
        round_cfg.folding_factor => "c.fold", round_cfg.log_inv_rate => "c.rate",
        round_cfg.ood_samples => "c.ood", round_cfg.num_queries => "c.queries",
        self.config.final_queries => "cfg.finalQueries",
    };
    let entries = names! { r => "r", self.config.round_parameters.len() => "rounds" };
    let work = names! {
        self.config.batch_pow_bits => "cfg.batchPow", self.config.final_pow_bits => "cfg.finalPow",
        proof.batch_grinding_witness => "p.batchWitness", proof.final_pow => "p.finalWitness",
        round_cfg.pow_bits => "c.foldPow", round_cfg.queries_pow_bits => "c.queryPow",
    };

    let final_log = translate(
        binding(before, parse_quote!(final_log), "final size"),
        &dims,
    );
    let poly = translate(
        &asserted(
            before,
            parse_quote!(proof.final_poly.len()),
            "final polynomial length",
        ),
        &dims,
    );
    let start = translate(
        &asserted(
            before,
            parse_quote!(self.config.starting_ood_samples),
            "initial OOD count",
        ),
        &dims,
    );
    let first = translate(
        binding(before, parse_quote!(mut prev_domain_log), "first domain"),
        &dims,
    );

    let updates = |op: fn(&BinOp) -> bool, left: Expr| -> Expr {
        only(
            round.iter().filter_map(|s| match s {
                Stmt::Expr(Expr::Binary(b), Some(_)) if op(&b.op) && *b.left == left => {
                    Some((*b.right).clone())
                }
                _ => None,
            }),
            "round update",
        )
    };
    let advance = translate(
        &updates(
            |op| matches!(op, BinOp::AddAssign(_)),
            parse_quote!(folded_vars),
        ),
        &dims,
    );
    let next = only(
        round.iter().filter_map(|s| match s {
            Stmt::Expr(Expr::Assign(a), Some(_)) if *a.left == parse_quote!(prev_domain_log) => {
                Some(&*a.right)
            }
            _ => None,
        }),
        "domain update",
    );
    let next = translate(next, &dims);
    let rem = translate(
        binding(round, parse_quote!(rem), "remaining variables"),
        &dims,
    );

    let messages = translate(
        &asserted(round, parse_quote!(msgs.len()), "message count"),
        &dims,
    );
    let samples = translate(
        &asserted(round, parse_quote!(ood_answers.len()), "OOD count"),
        &dims,
    );
    let queries = translate(
        sampled(binding(round, parse_quote!(index_bit_vecs), "queries")),
        &dims,
    );
    let last_queries = translate(
        sampled(binding(
            after,
            parse_quote!(final_index_bits),
            "final queries",
        )),
        &dims,
    );

    let selected = binding(round, parse_quote!(msgs), "messages");
    let Expr::If(choice) = selected else {
        panic!("WHIR layout: changed messages")
    };
    let last: syn::Block = parse_quote!({ &proof.final_sumcheck_polys });
    assert!(
        *choice.cond == parse_quote!(r + 1 == num_rounds) && choice.then_branch == last,
        "WHIR layout: changed final messages"
    );
    let Some((_, other)) = &choice.else_branch else {
        panic!("WHIR layout: missing messages")
    };
    let Expr::Block(other) = &**other else {
        panic!("WHIR layout: changed messages")
    };
    let [Stmt::Expr(other, None)] = &other.block.stmts[..] else {
        panic!("WHIR layout: changed messages")
    };
    let message = entry(other, parse_quote!(proof.round_sumcheck_polys), "messages");
    let answer = entry(
        binding(round, parse_quote!(ood_answers), "OOD answers"),
        parse_quote!(proof.round_ood_answers),
        "OOD answers",
    );
    let opening = entry(
        binding(round, parse_quote!(openings), "query openings"),
        parse_quote!(proof.round_query_openings),
        "query openings",
    );
    let root = only(
        round.iter().filter_map(|s| match s {
            Stmt::Expr(Expr::MethodCall(m), Some(_))
                if m.method == "observe" && *m.receiver == parse_quote!(challenger) =>
            {
                Some(&m.args[1])
            }
            _ => None,
        }),
        "commitment",
    );
    let root = entry(root, parse_quote!(proof.round_commitments), "commitment");
    let Expr::MethodCall(expect) = binding(after, parse_quote!(final_openings), "final openings")
    else {
        panic!("WHIR layout: changed final openings")
    };
    let Expr::MethodCall(get) = &*expect.receiver else {
        panic!("WHIR layout: changed final openings")
    };
    assert!(
        expect.method == "expect"
            && get.method == "get"
            && *get.receiver == parse_quote!(proof.round_query_openings),
        "WHIR layout: changed final openings"
    );
    let last_opening = &get.args[0];

    let (initial, inner, terminal) = (reads(before), reads(round), reads(after));
    let bound = |r: &Reads| {
        let [first, folded] = &r.roots[..] else {
            panic!("WHIR layout: changed Merkle roots")
        };
        assert!(
            *first == parse_quote!(commitment),
            "WHIR layout: changed first commitment"
        );
        entry(
            folded,
            parse_quote!(proof.round_commitments),
            "authenticated root",
        )
    };
    let (previous, last_root) = (bound(&inner), bound(&terminal));

    let mut fields = BTreeMap::new();
    for part in [&initial, &inner, &terminal] {
        for (name, count) in &part.fields {
            *fields.entry(name.as_str()).or_insert(0) += count;
        }
    }
    let expected: BTreeMap<&str, usize> = [
        ("batch_grinding_witness", 1),
        ("final_poly", 5),
        ("final_pow", 1),
        ("final_sumcheck_polys", 1),
        ("folding_pow", 2),
        ("round_commitments", 3),
        ("round_ood_answers", 1),
        ("round_query_openings", 2),
        ("round_sumcheck_polys", 1),
    ]
    .into();
    assert!(
        fields == expected,
        "WHIR layout: unrecognized proof reads {fields:?}"
    );

    let [(batch_bits, batch)] = &initial.work[..] else {
        panic!("WHIR layout: changed batch work")
    };
    let [(final_bits, final_witness)] = &terminal.work[..] else {
        panic!("WHIR layout: changed final work")
    };
    let [(fold_bits, _), (query_bits, _)] = &inner.work[..] else {
        panic!("WHIR layout: changed round work")
    };
    let widths = {
        let parts = || {
            let Expr::MethodCall(default) = fold_bits else {
                return None;
            };
            let Expr::MethodCall(copied) = &*default.receiver else {
                return None;
            };
            let Expr::MethodCall(get) = &*copied.receiver else {
                return None;
            };
            (default.method == "unwrap_or"
                && copied.method == "copied"
                && get.method == "get"
                && get.args.len() == 1
                && get.args[0] == parse_quote!(var))
            .then_some(&*get.receiver)
        };
        translate(parts().expect("WHIR layout: changed folding work"), &work)
    };

    let index = |e: &Expr| translate(e, &entries);
    format!(
        "-- Generated from the pinned WHIR verifier by whir_layout.rs.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Layout

@[expose] public section
namespace zkm_recursion_circuit.whir
open Spec.Ziren.Whir

def finalLog (cfg : Config) (n : Nat) : Nat := {final_log}
def polyLength (final : Nat) : Nat := {poly}
def startSamples : Nat := {start}

def firstDomain (cfg : Config) (first : RoundParams) (n : Nat) : Nat := {first}
def advance (folded : Nat) (c : RoundParams) : Nat := folded + {advance}
def remaining (n folded : Nat) : Nat := {rem}
def nextDomain (rem : Nat) (next c : RoundParams) : Nat := {next}

def roundMessages (c : RoundParams) : Nat := {messages}
def roundSamples (c : RoundParams) : Nat := {samples}
def roundQueries (c : RoundParams) : Nat := {queries}
def lastQueries (cfg : Config) : Nat := {last_queries}

def messageEntry (r : Nat) : Nat := {}
def rootEntry (r : Nat) : Nat := {}
def answerEntry (r : Nat) : Nat := {}
def openingEntry (r : Nat) : Nat := {}
def previousRoot (r : Nat) : Nat := {}
def finalOpening (rounds : Nat) : Nat := {}
def finalRoot (rounds : Nat) : Nat := {}

variable {{E : Type}}

def batchWork (cfg : Config) (p : ProofData E) : Work := ⟨{}, {}⟩
def finalWork (cfg : Config) (p : ProofData E) : Work := ⟨{}, {}⟩
def foldWidths (c : RoundParams) : List Nat := {widths}
def queryWidth (c : RoundParams) : Nat := {}

end zkm_recursion_circuit.whir\n",
        index(&message),
        index(&root),
        index(&answer),
        index(&opening),
        index(&previous),
        index(last_opening),
        index(&last_root),
        translate(batch_bits, &work),
        translate(batch, &work),
        translate(final_bits, &work),
        translate(final_witness, &work),
        translate(query_bits, &work),
    )
}

fn main() {
    let [_, path]: [String; 2] = env::args()
        .collect::<Vec<_>>()
        .try_into()
        .expect("WHIR layout: expected whir_circuit.rs");
    let source = fs::read_to_string(path).expect("WHIR layout: unreadable verifier");
    print!("{}", extract(&source));
}
