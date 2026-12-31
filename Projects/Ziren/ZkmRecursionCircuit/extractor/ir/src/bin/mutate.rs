//! Test-only mutations on the parsed source. Never write to the checkout.
use quote::ToTokens;
use std::{env, io::Read};
use syn::{parse_quote, visit_mut::VisitMut, BinOp, Expr, ExprBinary, ExprMethodCall};

struct Mutation(String, usize);

impl VisitMut for Mutation {
    fn visit_block_mut(&mut self, block: &mut syn::Block) {
        let first: syn::Stmt = parse_quote!(observe_ext_element::<C, FC>(builder, challenger, c0););
        let discarded: syn::Stmt = parse_quote!(let _batch = challenger.sample_ext(builder););
        let ss = &mut block.stmts;
        match self.0.as_str() {
            "observations" => {
                if let Some(i) = ss.iter().position(|s| *s == first) {
                    ss.swap(i, i + 1);
                    self.1 += 1;
                }
            }
            "hidden" | "no-discard" | "unknown" => {
                if let Some(i) = ss.iter().position(|s| *s == discarded) {
                    match self.0.as_str() {
                        "hidden" => ss.insert(i, parse_quote!(hidden!(challenger);)),
                        "no-discard" => {
                            ss.remove(i);
                        }
                        _ => ss[i] = parse_quote!(let _batch = challenger.other(builder);),
                    }
                    self.1 += 1;
                }
            }
            _ => {}
        }
        syn::visit_mut::visit_block_mut(self, block)
    }
    fn visit_expr_field_mut(&mut self, e: &mut syn::ExprField) {
        if matches!(&e.member, syn::Member::Named(id) if id == "is_complete")
            && matches!(&*e.base, Expr::Path(p)
                if (self.0 == "shrink" && p.path.is_ident("inner"))
                    || (self.0 == "host" && p.path.is_ident("pv")))
        {
            e.member = parse_quote!(contains_execution_shard);
            self.1 += 1;
        }
        syn::visit_mut::visit_expr_field_mut(self, e)
    }

    fn visit_expr_method_call_mut(&mut self, e: &mut ExprMethodCall) {
        if self.0 == "query-width"
            && self.1 == 0
            && *e == parse_quote!(challenger.sample_bits(builder, prev_domain_log))
        {
            e.args[1] = parse_quote!(n);
            self.1 += 1;
        }
        if self.0 == "complete" && e.method == "assert_felt_ne" {
            e.method = parse_quote!(assert_felt_eq);
            self.1 += 1;
        }
        syn::visit_mut::visit_expr_method_call_mut(self, e)
    }
    fn visit_expr_binary_mut(&mut self, e: &mut ExprBinary) {
        if self.1 == 0
            && matches!(self.0.as_str(), "mix" | "mix-unsupported")
            && *e == parse_quote!(cc * round_batch)
        {
            e.op = if self.0 == "mix" {
                parse_quote!(+)
            } else {
                parse_quote!(/)
            };
            self.1 += 1;
        }
        if self.0 == "sum"
            && matches!(e.op, BinOp::Add(_))
            && matches!(&*e.right, Expr::Path(x) if x.path.is_ident("current"))
            && matches!(&*e.left, Expr::Unary(x) if matches!(&*x.expr, Expr::Path(p) if p.path.is_ident("sum")))
        {
            e.op = parse_quote!(-);
            self.1 += 1;
        }
        if self.0 == "position"
            && matches!(e.op, BinOp::Eq(_))
            && matches!(&*e.left, Expr::Path(x) if x.path.is_ident("_i"))
        {
            e.right = parse_quote!(2);
            self.1 += 1;
        }
        syn::visit_mut::visit_expr_binary_mut(self, e)
    }
}

fn main() {
    let mut source = String::new();
    std::io::stdin().read_to_string(&mut source).unwrap();
    let mut file = syn::parse_file(&source).unwrap();
    let mut mutation = Mutation(env::args().nth(1).unwrap(), 0);
    mutation.visit_file_mut(&mut file);
    assert_eq!(mutation.1, 1, "expected one mutation");
    println!("{}", file.into_token_stream());
}
