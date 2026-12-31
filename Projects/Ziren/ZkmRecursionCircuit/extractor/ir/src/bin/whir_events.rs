//! Project the events of the pinned WHIR verifier onto its nested loop structure.
//! Each recognized statement consumes one tag. Other statements must leave
//! the challenger and transcript control flow alone.
use proc_macro2::{TokenStream, TokenTree};
use std::{env, fs};
use syn::{ext::IdentExt, parse_quote, visit::Visit, Expr, Item, Pat, Stmt};

struct Other;

impl<'a> Visit<'a> for Other {
    fn visit_ident(&mut self, id: &'a syn::Ident) {
        match id.unraw().to_string().as_str() {
            "challenger" | "_batch" | "pow_flat" | "folded_vars" | "prev_domain_log" => {
                panic!("WHIR transcript: unrecognized use of {id}")
            }
            _ => {}
        }
    }

    fn visit_pat_ident(&mut self, p: &'a syn::PatIdent) {
        match p.ident.unraw().to_string().as_str() {
            "batch_evaluations" | "proof" | "num_rounds" | "r" | "round_cfg" | "msgs" | "poly"
            | "var" | "c0" | "c1" | "c2" | "pow" | "query_pow" | "ood_answers" | "rem" | "lsh"
            | "ff" | "n" => panic!("WHIR transcript: changed binding {}", p.ident),
            _ => syn::visit::visit_pat_ident(self, p),
        }
    }

    fn visit_attribute(&mut self, _: &'a syn::Attribute) {
        panic!("WHIR transcript: unsupported statement attribute")
    }

    fn visit_expr(&mut self, e: &'a Expr) {
        assert!(
            !matches!(
                e,
                Expr::Return(_)
                    | Expr::Break(_)
                    | Expr::Continue(_)
                    | Expr::Try(_)
                    | Expr::Verbatim(_)
            ),
            "WHIR transcript: unsupported control flow"
        );
        syn::visit::visit_expr(self, e)
    }

    fn visit_macro(&mut self, mac: &'a syn::Macro) {
        // syn leaves macro arguments as token trees, including nested groups.
        fn check(tokens: TokenStream) {
            for t in tokens {
                match t {
                    TokenTree::Group(g) => check(g.stream()),
                    TokenTree::Ident(id) => Other.visit_ident(&id),
                    _ => {}
                }
            }
        }
        assert!(
            mac.path.is_ident("vec") || mac.path.is_ident("assert_eq"),
            "WHIR transcript: unsupported macro"
        );
        check(mac.tokens.clone());
    }
}

fn loop_at(ss: &[Stmt], pat: Pat, iter: Expr) -> (usize, &[Stmt]) {
    let mut found = ss.iter().enumerate().filter_map(|(i, s)| match s {
        Stmt::Expr(Expr::ForLoop(f), None)
            if f.attrs.is_empty() && f.label.is_none() && *f.pat == pat && *f.expr == iter =>
        {
            Some((i, &f.body.stmts[..]))
        }
        _ => None,
    });
    let result = found.next().expect("WHIR transcript: missing loop");
    assert!(found.next().is_none(), "WHIR transcript: ambiguous loop");
    result
}

// The vocabulary relates ASTs to tags. Only traversal of the source determines
// order. Anchors protect operand bindings and updates of mutable counters.
fn tags(ss: &[Stmt], vocabulary: &[(&str, Stmt)], mut anchors: &[Stmt]) -> String {
    let mut events = Vec::new();
    for s in ss {
        if let Some((tag, _)) = vocabulary.iter().find(|(_, stmt)| stmt == s) {
            assert!(
                !events.contains(tag),
                "WHIR transcript: duplicate event {tag}"
            );
            events.push(*tag);
        } else if anchors.first() == Some(s) {
            anchors = &anchors[1..];
        } else {
            Other.visit_stmt(s);
        }
    }
    assert!(
        anchors.is_empty(),
        "WHIR transcript: changed operand source"
    );
    assert!(
        events.len() == vocabulary.len(),
        "WHIR transcript: missing event"
    );
    format!("[{}]", events.join(", "))
}

macro_rules! vocabulary {
    ($($tag:ident => { $($stmt:tt)+ })+) => {
        &[$((concat!(".", stringify!($tag)), parse_quote!($($stmt)+))),+]
    };
}

fn extract(source: &str) -> String {
    let file = syn::parse_file(source).expect("WHIR transcript: invalid Rust");
    let mut methods = file
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Impl(imp)
                if imp.trait_.is_none()
                    && *imp.self_ty == parse_quote!(RecursiveStackedWhirVerifier<HVOuter>) =>
            {
                Some(imp)
            }
            _ => None,
        })
        .flat_map(|imp| &imp.items)
        .filter_map(|item| match item {
            syn::ImplItem::Fn(f) if f.sig.ident == "verify" => Some(f),
            _ => None,
        });
    let f = methods.next().expect("WHIR transcript: missing verifier");
    assert!(
        methods.next().is_none() && f.sig.inputs.last() == Some(&parse_quote!(challenger: &mut FC)),
        "WHIR transcript: ambiguous verifier or changed challenger"
    );
    let body = &f.block.stmts;
    let (r, round) = loop_at(
        body,
        parse_quote!((r, round_cfg)),
        parse_quote!(self.config.round_parameters.iter().enumerate()),
    );
    let (m, msg) = loop_at(
        round,
        parse_quote!((var, poly)),
        parse_quote!(msgs.iter().enumerate()),
    );
    let [increment, stop, layer @ .., advance, stage] = &round[m + 1..] else {
        panic!("WHIR transcript: missing layer boundary")
    };
    assert!(
        *increment == parse_quote!(folded_vars += round_cfg.folding_factor;)
            && *stop
                == parse_quote!(if r + 1 == num_rounds {
                    break;
                }),
        "WHIR transcript: changed final round boundary"
    );
    assert!(
        *advance
            == parse_quote!(prev_domain_log =
            (rem - self.config.round_parameters[r + 1].folding_factor) + round_cfg.log_inv_rate;)
            && *stage == parse_quote!(prev_round0 = false;),
        "WHIR transcript: changed domain transition"
    );
    let (o, sample) = loop_at(layer, parse_quote!(ans), parse_quote!(ood_answers.iter()));
    let sample_loop = &layer[o];
    assert!(
        sample.len() == 3 && sample[2] == parse_quote!(ood_points.push(pt);),
        "WHIR transcript: changed OOD loop"
    );

    let initial = tags(
        &body[..r],
        vocabulary! {
            batchWork => {
                challenger.check_witness(builder, self.config.batch_pow_bits, proof.batch_grinding_witness);
            }
            discard => { let _batch = challenger.sample_ext(builder); }
            evaluations => {
                for round in batch_evaluations {
                    for &e in round {
                        observe_ext_element::<C, FC>(builder, challenger, e);
                    }
                }
            }
            lambda => { let lambda = challenger.sample_ext(builder); }
        },
        &[
            parse_quote!(let lsh = self.log_stacking_height as usize;),
            parse_quote!(let ff = self.config.round_parameters[0].folding_factor;),
            parse_quote!(let num_rounds = self.config.round_parameters.len();),
            parse_quote!(let n = lsh;),
            parse_quote!(let mut prev_domain_log = (lsh - ff) + self.config.starting_log_inv_rate;),
            parse_quote!(let mut pow_flat = 0usize;),
            parse_quote!(let mut folded_vars = 0usize;),
        ],
    );
    let messages: Stmt = parse_quote!(let msgs: &[[Ext<C::F, C::EF>; 3]] = if r + 1 == num_rounds {
        &proof.final_sumcheck_polys
    } else {
        &proof.round_sumcheck_polys[r]
    };);
    tags(&round[..m], &[], &[messages]);
    let message = tags(
        msg,
        vocabulary! {
            a => { observe_ext_element::<C, FC>(builder, challenger, c0); }
            b => { observe_ext_element::<C, FC>(builder, challenger, c1); }
            c => { observe_ext_element::<C, FC>(builder, challenger, c2); }
            challenge => { let rc = challenger.sample_ext(builder); }
            work => {
                challenger.check_witness(
                    builder, round_cfg.pow_bits.get(var).copied().unwrap_or(0), pow,
                );
            }
        },
        &[
            parse_quote!(let (c0, c1, c2) = (poly[0], poly[1], poly[2]);),
            parse_quote!(let pow = proof.folding_pow[pow_flat];),
            parse_quote!(pow_flat += 1;),
        ],
    );
    let ood = tags(
        sample,
        vocabulary! {
            answer => { observe_ext_element::<C, FC>(builder, challenger, *ans); }
            point => {
                let pt: Vec<Ext<C::F, C::EF>> =
                    (0..rem).map(|_| challenger.sample_ext(builder)).collect();
            }
        },
        &[],
    );
    let layer = tags(
        layer,
        vocabulary! {
            commitment => { challenger.observe(builder, proof.round_commitments[r]); }
            queries => {
                let index_bit_vecs: Vec<Vec<C::Bit>> = (0..round_cfg.num_queries)
                    .map(|_| challenger.sample_bits(builder, prev_domain_log)).collect();
            }
            queryWork => { challenger.check_witness(builder, round_cfg.queries_pow_bits, query_pow); }
            rho => { let round_batch = challenger.sample_ext(builder); }
            samples => { #sample_loop }
        },
        &[
            parse_quote!(let rem = n - folded_vars;),
            parse_quote!(let ood_answers = &proof.round_ood_answers[r];),
            parse_quote!(let query_pow = proof.folding_pow[pow_flat];),
            parse_quote!(pow_flat += 1;),
            parse_quote!(let g_prev = C::F::two_adic_generator(prev_domain_log);),
        ],
    );
    let terminal = tags(
        &body[r + 1..],
        vocabulary! {
            finalWork => { challenger.check_witness(builder, self.config.final_pow_bits, proof.final_pow); }
            indices => {
                let final_index_bits: Vec<Vec<C::Bit>> = (0..self.config.final_queries)
                    .map(|_| challenger.sample_bits(builder, prev_domain_log)).collect();
            }
            polynomial => {
                for c in proof.final_poly.iter() {
                    observe_ext_element::<C, FC>(builder, challenger, *c);
                }
            }
        },
        &[parse_quote!(let g_final = C::F::two_adic_generator(prev_domain_log);)],
    );

    format!(
        "module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Transcript

@[expose] public section
namespace zkm_recursion_circuit.whir
open Spec.Ziren.Whir

def transcriptOrder : Order where
  initial := {initial}
  message := {message}
  ood := {ood}
  layer := {layer}
  terminal := {terminal}

end zkm_recursion_circuit.whir\n"
    )
}

fn main() {
    let [_, path]: [String; 2] = env::args()
        .collect::<Vec<_>>()
        .try_into()
        .expect("WHIR transcript: expected whir_circuit.rs");
    let source = fs::read_to_string(path).expect("WHIR transcript: unreadable verifier");
    print!("{}", extract(&source));
}
