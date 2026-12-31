//! Native comparison and source mutation controls. These run in temporary directories.
use super::*;
use syn::visit_mut::{self, VisitMut};

/// Compile the original guard, iteration, folds and insert with instrumented map access.
pub fn native(fits: &ImplItemFn, allocate: &ImplItemFn) {
    let [_, _, _, tag, _, previous, checks, write, done] = allocate.block.stmts.as_slice() else {
        panic!("unexpected quota boundary")
    };
    let slice = quote! {
        impl Quota { #fits }

        fn reserve(n: &Namespace, all: &mut Entries, a: Allocation, restore: bool) -> Result<(),u16> {
            #tag
            #previous
            #checks
            #write
            #done
        }
    };
    println!("{slice}");
}

#[derive(Default)]
pub struct Mutation {
    pub tolerance: bool,
    pub count: usize,
}

impl VisitMut for Mutation {
    fn visit_lit_float_mut(&mut self, value: &mut syn::LitFloat) {
        if self.tolerance {
            *value = syn::parse_quote!(2e-9);
            self.count += 1;
        }
    }
    fn visit_expr_method_call_mut(&mut self, c: &mut syn::ExprMethodCall) {
        if !self.tolerance && c.method == "reserve_job" {
            check_job_arguments(c);
            c.args[5] = syn::parse_quote!(true);
            self.count += 1;
        }
        visit_mut::visit_expr_method_call_mut(self, c);
    }
}
