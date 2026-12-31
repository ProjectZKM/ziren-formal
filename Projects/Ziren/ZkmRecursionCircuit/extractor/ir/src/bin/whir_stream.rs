//! Translate the order in which the WHIR proof mirror is written and read, and the
//! literals of the host conversion. Each loop nest is matched in full. Only the order
//! of fields and the listed literals can vary without a change to this file.
use std::{env, fs};
use syn::{parse_quote, visit::Visit, Block, Expr, Item, Lit, Member, Stmt};

fn function<'a>(file: &'a syn::File, name: &str) -> &'a syn::ItemFn {
    let mut found = file.items.iter().filter_map(|item| match item {
        Item::Fn(f) if f.sig.ident == name => Some(f),
        _ => None,
    });
    let result = found
        .next()
        .unwrap_or_else(|| panic!("WHIR stream: missing {name}"));
    assert!(found.next().is_none(), "WHIR stream: ambiguous {name}");
    result
}

fn list(tags: &[&str]) -> String {
    let items: Vec<String> = tags.iter().map(|t| format!(".{t}")).collect();
    format!("[{}]", items.join(", "))
}

/// The unique struct expression with this name.
struct Literals<'a>(&'a str, Vec<&'a syn::ExprStruct>);

impl<'a> Visit<'a> for Literals<'a> {
    fn visit_expr_struct(&mut self, e: &'a syn::ExprStruct) {
        if e.path.is_ident(self.0) {
            self.1.push(e);
        }
        syn::visit::visit_expr_struct(self, e)
    }
}

fn literal<'a>(e: &'a Expr, name: &'a str) -> &'a syn::ExprStruct {
    let mut visit = Literals(name, Vec::new());
    visit.visit_expr(e);
    let [found] = visit.1[..] else {
        panic!("WHIR stream: expected one {name}")
    };
    found
}

/// Struct fields evaluate in the order in which they are written.
fn fields<'a>(e: &syn::ExprStruct, table: &[(&'a str, &str, Expr)]) -> Vec<&'a str> {
    assert!(
        e.attrs.is_empty() && e.rest.is_none(),
        "WHIR stream: unsupported struct update"
    );
    let mut tags = Vec::new();
    for field in &e.fields {
        let Member::Named(name) = &field.member else {
            panic!("WHIR stream: unnamed field")
        };
        let Some((tag, _, expr)) = table.iter().find(|(_, field, _)| name == field) else {
            panic!("WHIR stream: unknown field {name}")
        };
        assert!(
            field.attrs.is_empty() && field.expr == *expr,
            "WHIR stream: changed read of {name}"
        );
        tags.push(*tag);
    }
    assert!(tags.len() == table.len(), "WHIR stream: missing field");
    tags
}

/// Each statement writes one field.
fn statements<'a>(ss: &[Stmt], table: &[(&'a str, Stmt)]) -> Vec<&'a str> {
    let tags: Vec<&str> = ss
        .iter()
        .map(|s| {
            table
                .iter()
                .find(|(_, stmt)| stmt == s)
                .unwrap_or_else(|| panic!("WHIR stream: unrecognized write"))
                .0
        })
        .collect();
    let unique: std::collections::BTreeSet<_> = tags.iter().collect();
    assert!(
        tags.len() == table.len() && unique.len() == tags.len(),
        "WHIR stream: missing or repeated write"
    );
    tags
}

fn tail(block: &Block) -> &Expr {
    match block.stmts.last() {
        Some(Stmt::Expr(e, None)) => e,
        _ => panic!("WHIR stream: missing result"),
    }
}

fn read(file: &syn::File) -> (String, String) {
    let f = function(file, "read_stacked_whir_from_stream");
    assert!(
        f.block.stmts.len() == 1,
        "WHIR stream: unexpected reader statement"
    );
    let Expr::Struct(proof) = tail(&f.block) else {
        panic!("WHIR stream: missing proof variable")
    };
    assert!(
        proof.path.is_ident("RecursiveStackedWhirProof"),
        "WHIR stream: changed proof variable"
    );
    let leaf = literal(tail(&f.block), "RecursiveWhirLeafOpening");
    let leaves = fields(
        leaf,
        &[
            (
                "rows",
                "values",
                parse_quote!(l
                    .values
                    .iter()
                    .map(|row| row.iter().map(|v| v.read(builder)).collect())
                    .collect()),
            ),
            (
                "values",
                "ef_values",
                parse_quote!(l.ef_values.iter().map(|v| v.read(builder)).collect()),
            ),
            (
                "path",
                "path",
                parse_quote!(l.path.iter().map(|d| d.read(builder)).collect()),
            ),
        ],
    );
    let slots = fields(
        proof,
        &[
            (
                "messages",
                "round_sumcheck_polys",
                parse_quote!(host
                    .round_sumcheck_polys
                    .iter()
                    .map(|r| r
                        .iter()
                        .map(|m| core::array::from_fn(|i| m[i].read(builder)))
                        .collect())
                    .collect()),
            ),
            (
                "answers",
                "round_ood_answers",
                parse_quote!(host
                    .round_ood_answers
                    .iter()
                    .map(|r| r.iter().map(|a| a.read(builder)).collect())
                    .collect()),
            ),
            (
                "roots",
                "round_commitments",
                parse_quote!(host
                    .round_commitments
                    .iter()
                    .map(|d| d.read(builder))
                    .collect()),
            ),
            (
                "openings",
                "round_query_openings",
                parse_quote!(host
                    .round_query_openings
                    .iter()
                    .map(|op| RecursiveWhirMerkleOpening {
                        leaves: op.leaves.iter().map(|l| #leaf).collect(),
                    })
                    .collect()),
            ),
            (
                "poly",
                "final_poly",
                parse_quote!(host.final_poly.iter().map(|c| c.read(builder)).collect()),
            ),
            (
                "last",
                "final_sumcheck_polys",
                parse_quote!(host
                    .final_sumcheck_polys
                    .iter()
                    .map(|m| core::array::from_fn(|i| m[i].read(builder)))
                    .collect()),
            ),
            (
                "folding",
                "folding_pow",
                parse_quote!(host.folding_pow.iter().map(|p| p.read(builder)).collect()),
            ),
            (
                "finalWitness",
                "final_pow",
                parse_quote!(host.final_pow.read(builder)),
            ),
            (
                "evaluations",
                "batch_evaluations",
                parse_quote!(host
                    .batch_evaluations
                    .iter()
                    .map(|r| r.iter().map(|e| e.read(builder)).collect())
                    .collect()),
            ),
            (
                "batchWitness",
                "batch_grinding_witness",
                parse_quote!(host.batch_grinding_witness.read(builder)),
            ),
        ],
    );
    (list(&slots), list(&leaves))
}

fn write(file: &syn::File) -> (String, String) {
    let f = function(file, "write_stacked_whir_to_stream");
    let openings: Expr = parse_quote!(&host.round_query_openings);
    let body = f
        .block
        .stmts
        .iter()
        .find_map(|s| match s {
            Stmt::Expr(Expr::ForLoop(outer), None) if *outer.expr == openings => {
                match &outer.body.stmts[..] {
                    [Stmt::Expr(Expr::ForLoop(inner), None)] => Some(&inner.body),
                    _ => None,
                }
            }
            _ => None,
        })
        .expect("WHIR stream: missing leaf writes");
    let leaves = statements(
        &body.stmts,
        &[
            (
                "rows",
                parse_quote!(for row in &l.values {
                    for v in row {
                        v.write(witness);
                    }
                }),
            ),
            (
                "values",
                parse_quote!(for v in &l.ef_values {
                    v.write(witness);
                }),
            ),
            (
                "path",
                parse_quote!(for d in &l.path {
                    d.write(witness);
                }),
            ),
        ],
    );
    let slots = statements(
        &f.block.stmts,
        &[
            (
                "messages",
                parse_quote!(for r in &host.round_sumcheck_polys {
                    for m in r {
                        for c in m {
                            c.write(witness);
                        }
                    }
                }),
            ),
            (
                "answers",
                parse_quote!(for r in &host.round_ood_answers {
                    for a in r {
                        a.write(witness);
                    }
                }),
            ),
            (
                "roots",
                parse_quote!(for d in &host.round_commitments {
                    d.write(witness);
                }),
            ),
            (
                "openings",
                parse_quote!(for op in &host.round_query_openings {
                    for l in &op.leaves #body
                }),
            ),
            (
                "poly",
                parse_quote!(for c in &host.final_poly {
                    c.write(witness);
                }),
            ),
            (
                "last",
                parse_quote!(for m in &host.final_sumcheck_polys {
                    for c in m {
                        c.write(witness);
                    }
                }),
            ),
            (
                "folding",
                parse_quote!(for p in &host.folding_pow {
                    p.write(witness);
                }),
            ),
            ("finalWitness", parse_quote!(host.final_pow.write(witness);)),
            (
                "evaluations",
                parse_quote!(for r in &host.batch_evaluations {
                    for e in r {
                        e.write(witness);
                    }
                }),
            ),
            (
                "batchWitness",
                parse_quote!(host.batch_grinding_witness.write(witness);),
            ),
        ],
    );
    (list(&slots), list(&leaves))
}

/// Unsuffixed integers in source order, including those in macro arguments.
#[derive(Default)]
struct Numbers(Vec<syn::LitInt>);

impl<'a> Visit<'a> for Numbers {
    fn visit_lit(&mut self, lit: &'a Lit) {
        if let Lit::Int(n) = lit {
            assert!(n.suffix().is_empty(), "WHIR stream: typed literal");
            self.0.push(n.clone());
        }
    }
    fn visit_macro(&mut self, mac: &'a syn::Macro) {
        for token in mac.tokens.clone() {
            self.tokens(token);
        }
    }
}

impl Numbers {
    fn tokens(&mut self, token: proc_macro2::TokenTree) {
        match token {
            proc_macro2::TokenTree::Group(g) => g.stream().into_iter().for_each(|t| self.tokens(t)),
            proc_macro2::TokenTree::Literal(l) => {
                if let Lit::Int(n) = Lit::new(l) {
                    self.visit_lit(&Lit::Int(n));
                }
            }
            _ => {}
        }
    }
}

/// The conversion is matched in full. The named literals are copied from the source.
fn lift(file: &syn::File) -> [String; 8] {
    let f = function(file, "lift_stacked_whir");
    let mut numbers = Numbers::default();
    numbers.visit_block(&f.block);
    // The first entry is the tuple field in the length assertion. The last is the remainder.
    let [_, len, a, b, c, caps, cap, first, least, _] = &numbers.0[..] else {
        panic!("WHIR stream: changed literals in the conversion")
    };
    let expected: Block = parse_quote!({
        let whir = &proof.whir_proof;
        let conv_msgs = |msgs: &[zkm_pcs::whir::proof::SumcheckPoly<InnerChallenge>]| {
            msgs.iter()
                .map(|p| {
                    assert_eq!(p.0.len(), #len, "whir sumcheck message must be degree 2");
                    [p.0[#a], p.0[#b], p.0[#c]]
                })
                .collect::<Vec<_>>()
        };
        RecursiveStackedWhirProof {
            round_sumcheck_polys: whir.round_sumcheck_polys.iter().map(|r| conv_msgs(r)).collect(),
            round_ood_answers: whir.round_ood_answers.clone(),
            round_commitments: whir
                .round_commitments
                .iter()
                .map(|c| {
                    let roots = c.roots();
                    assert_eq!(roots.len(), #caps, "whir round commitment must be a height-0 cap");
                    roots[#cap]
                })
                .collect(),
            round_query_openings: whir
                .round_query_openings
                .iter()
                .enumerate()
                .map(|(i, op)| RecursiveWhirMerkleOpening {
                    leaves: op
                        .leaves
                        .iter()
                        .map(|l| {
                            if i == #first {
                                RecursiveWhirLeafOpening {
                                    values: l.values.clone(),
                                    ef_values: Vec::new(),
                                    path: l.proof.clone(),
                                }
                            } else {
                                use p3_field::BasedVectorSpace;
                                const D: usize = zkm_recursion_core::D;
                                assert!(
                                    (#least..=ef_leaf_matrices).contains(&l.values.len()),
                                    "whir ef leaf of {} matrices, at most {ef_leaf_matrices} expected",
                                    l.values.len()
                                );
                                assert!(
                                    l.values.iter().all(|m| m.len() % D == 0),
                                    "whir ef leaf matrix of whole extension elements"
                                );
                                let flat: Vec<InnerVal> = l.values.concat();
                                let ef_values = flat
                                    .as_chunks::<D>()
                                    .0
                                    .iter()
                                    .map(|c| {
                                        <InnerChallenge as BasedVectorSpace<InnerVal>>::
                                            from_basis_coefficients_iter(c.iter().copied())
                                        .expect("EF parse")
                                    })
                                    .collect();
                                RecursiveWhirLeafOpening {
                                    values: Vec::new(),
                                    ef_values,
                                    path: l.proof.clone(),
                                }
                            }
                        })
                        .collect(),
                })
                .collect(),
            final_poly: whir.final_poly.clone(),
            final_sumcheck_polys: conv_msgs(&whir.final_sumcheck_polys),
            folding_pow: whir.folding_pow.iter().map(|p| p.0).collect(),
            final_pow: whir.final_pow.0,
            batch_evaluations: proof.batch_evaluations.clone(),
            batch_grinding_witness: proof.batch_grinding_witness,
        }
    });
    assert!(*f.block == expected, "WHIR stream: changed host conversion");
    [len, a, b, c, caps, cap, first, least].map(|n| n.base10_digits().to_string())
}

fn extract(source: &str) -> String {
    let file = syn::parse_file(source).expect("WHIR stream: invalid Rust");
    let (read, read_leaf) = read(&file);
    let (write, write_leaf) = write(&file);
    let [len, a, b, c, caps, cap, first, least] = lift(&file);
    format!(
        "-- Generated from the pinned WHIR proof reader, writer and host conversion by whir_stream.rs.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Stream

@[expose] public section
namespace zkm_recursion_circuit.whir.stream
open Spec.Ziren.Whir.Stream

def readOrder : List Slot := {read}
def readLeafOrder : List LeafSlot := {read_leaf}
def writeOrder : List Slot := {write}
def writeLeafOrder : List LeafSlot := {write_leaf}

def messageLength : Nat := {len}
def messageEntries : Nat × Nat × Nat := ({a}, {b}, {c})
def capLength : Nat := {caps}
def capEntry : Nat := {cap}
def baseRound : Nat := {first}
def leastMatrices : Nat := {least}

end zkm_recursion_circuit.whir.stream\n"
    )
}

fn main() {
    let [_, path]: [String; 2] = env::args()
        .collect::<Vec<_>>()
        .try_into()
        .expect("WHIR stream: expected whir_circuit.rs");
    let source = fs::read_to_string(path).expect("WHIR stream: unreadable proof mirror");
    print!("{}", extract(&source));
}
