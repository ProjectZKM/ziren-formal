//! Preserve the source initializers, the single-shard guard and the
//! sequential suffix through commit, with the parallel results as inputs.
use quote::ToTokens;
use std::{env, fs, path::Path};
use syn::{parse_quote, visit_mut::VisitMut, Expr, File, Item, ItemFn, Pat, Stmt};

fn read(path: &Path) -> File {
    syn::parse_file(&fs::read_to_string(path).unwrap()).unwrap()
}

fn function<'a>(file: &'a mut File, name: &str) -> &'a mut ItemFn {
    let mut items = file.items.iter_mut().filter_map(|i| match i {
        Item::Fn(f) if f.sig.ident == name => Some(f),
        _ => None,
    });
    let f = items.next().expect("missing function");
    assert!(items.next().is_none());
    f
}

fn binding(stmts: &[Stmt], name: &str) -> usize {
    let mut matches = stmts.iter().enumerate().filter_map(|(i, s)| {
        let Stmt::Local(local) = s else { return None };
        let pat = match &local.pat {
            Pat::Type(ty) => &ty.pat,
            p => p,
        };
        matches!(pat, Pat::Ident(p) if p.ident == name).then_some(i)
    });
    let i = matches.next().expect("missing binding");
    assert!(matches.next().is_none());
    i
}

// Source-level control experiments run on the disposable AST only.
struct Change(String, usize);
impl VisitMut for Change {
    fn visit_expr_assign_mut(&mut self, a: &mut syn::ExprAssign) {
        match self.0.as_str() {
            "pc" if matches!(&*a.left, Expr::Field(f)
                if matches!(&f.member, syn::Member::Named(n) if n == "next_pc")) =>
            {
                *a.right = parse_quote!(start_pc);
                self.1 += 1;
            }
            "shard"
                if matches!(&*a.left, Expr::Path(p) if p.path.is_ident("current_shard"))
                    && matches!(&*a.right, Expr::MethodCall(_)) =>
            {
                *a.right = parse_quote!(builder.eval(current_shard - C::F::ONE));
                self.1 += 1;
            }
            _ => {}
        }
        syn::visit_mut::visit_expr_assign_mut(self, a)
    }

    // Controls that change an assertion and leave the committed row alone.
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        let to: Option<Expr> = match (self.0.as_str(), e.to_token_stream().to_string().as_str()) {
            ("lookahead", "C :: F :: from_u32 (4)") => Some(parse_quote!(C::F::from_u32(8))),
            ("entry", "start_pc - vk_legacy . pc_start") => Some(parse_quote!(start_pc - start_pc)),
            ("finalize", "! contains_memory_finalize") => {
                Some(parse_quote!(contains_memory_finalize))
            }
            _ => None,
        };
        if let Some(to) = to {
            *e = to;
            self.1 += 1;
            return;
        }
        syn::visit_mut::visit_expr_mut(self, e)
    }
}

/// Records the lane origin right after the source binds it.
struct Origin(usize);
impl VisitMut for Origin {
    fn visit_block_mut(&mut self, b: &mut syn::Block) {
        let at = b.stmts.iter().position(|s| {
            matches!(s, Stmt::Local(l) if matches!(&l.pat, Pat::Ident(p) if p.ident == "lane_origin"))
        });
        if let Some(i) = at {
            b.stmts
                .insert(i + 1, parse_quote!(formal_origin = Some(lane_origin);));
            self.0 += 1;
        }
        syn::visit_mut::visit_block_mut(self, b)
    }
}

fn main() {
    let args: Vec<_> = env::args().collect();
    let machine = Path::new(&args[1]);
    let mut core = read(&machine.join("core_jagged.rs"));
    let mut driver = read(Path::new(&args[2]));
    let f = function(&mut core, "verify_core_jagged");
    if let Some(control) = args.get(3) {
        let mut change = Change(control.clone(), 0);
        change.visit_block_mut(&mut f.block);
        assert_eq!(change.1, 1);
    }
    let mut origin = Origin(0);
    origin.visit_block_mut(&mut f.block);
    assert_eq!(origin.0, 1);
    let body = &f.block.stmts;
    let a = binding(body, "initial_shard");
    let b = binding(body, "global_chain_end") + 1;
    let c = binding(body, "shards_chain_end") + 1;
    assert!(a < b && b < c);
    let Stmt::Local(key) = &body[binding(body, "vk_digest")] else {
        unreachable!()
    };
    assert!(
        matches!(&*key.init.as_ref().unwrap().expr, Expr::MethodCall(call)
        if call.method == "hash"
        && matches!(&*call.receiver, Expr::Path(p) if p.path.is_ident("vk_legacy"))
        && call.args.len() == 1 && matches!(&call.args[0], Expr::Path(p)
            if p.path.is_ident("builder")))
    );
    let Stmt::Macro(arity) = &body[b] else {
        panic!("missing arity guard")
    };
    assert!(arity.mac.path.is_ident("assert_eq"));
    let operands = arity
        .mac
        .parse_body_with(syn::punctuated::Punctuated::<Expr, syn::Token![,]>::parse_terminated)
        .unwrap();
    assert!(
        matches!(&operands[0], Expr::MethodCall(call) if call.method == "len"
        && call.args.is_empty() && matches!(&*call.receiver, Expr::Path(p)
            if p.path.is_ident("shard_proof_tuples")))
    );
    assert!(matches!(&operands[1], Expr::Lit(v)
        if matches!(&v.lit, syn::Lit::Int(n) if n.base10_parse::<u32>().unwrap() == 1)));
    assert!(matches!(&body[c], Stmt::Expr(Expr::MethodCall(m), _)
        if m.method == "cycle_tracker_v2_enter"));
    assert!(matches!(body.last(), Some(Stmt::Expr(Expr::Call(call), _))
        if matches!(&*call.func, Expr::Path(p)
        if p.path.segments.last().unwrap().ident == "commit_recursion_public_values")));
    let init = &body[a..=b];
    let mut suffix = body[c..].to_vec();
    let completion = suffix.len() - 2;
    assert!(
        matches!(&suffix[completion], Stmt::Expr(Expr::Call(call), _)
        if matches!(&*call.func, Expr::Path(p) if p.path.is_ident("assert_complete")))
    );
    suffix.insert(
        completion,
        parse_quote!(formal_end = builder.get_mut_operations().vec.len();),
    );
    let project = function(&mut driver, "project");
    project.block.stmts.extend_from_slice(init);
    project.block.stmts.extend(suffix);
    project
        .block
        .stmts
        .push(Stmt::Expr(parse_quote!((vk_digest, formal_origin, formal_end)), None));
    fs::write(
        machine.join("formal_normalize.rs"),
        driver.into_token_stream().to_string(),
    )
    .unwrap();
}
