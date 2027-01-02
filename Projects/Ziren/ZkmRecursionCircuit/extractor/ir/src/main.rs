//! A syntax-directed cut at the output of parallel shard verification.
//! This tool does not translate expressions. The original Rust builder does.
mod tails;
use quote::ToTokens;
use std::{env, fs, path::Path};
use syn::{parse_quote, visit::Visit, BinOp, Expr, File, Item, ItemFn, Lit, Pat, Stmt};

fn read(path: &Path) -> File {
    syn::parse_file(&fs::read_to_string(path).unwrap()).unwrap()
}

fn function<'a>(file: &'a mut File, name: &str) -> &'a mut ItemFn {
    let mut found = file.items.iter_mut().filter_map(|item| match item {
        Item::Fn(f) if f.sig.ident == name => Some(f),
        _ => None,
    });
    let f = found.next().expect("missing function");
    assert!(found.next().is_none(), "ambiguous function");
    f
}

fn binding(stmt: &Stmt, name: &str) -> bool {
    let Stmt::Local(local) = stmt else {
        return false;
    };
    let pat = match &local.pat {
        Pat::Type(ty) => &*ty.pat,
        p => p,
    };
    matches!(pat, Pat::Ident(id) if id.ident == name)
}

fn var(expr: &Expr, name: &str) -> bool {
    matches!(expr, Expr::Path(p) if p.path.is_ident(name))
}

fn assignment(stmt: &Stmt) -> Option<&syn::Member> {
    let Stmt::Expr(Expr::Assign(a), _) = stmt else {
        return None;
    };
    let Expr::Field(field) = &*a.left else {
        return None;
    };
    var(&field.base, "_compress_public_values").then_some(&field.member)
}

// A two-case fold is valid only when the position is inspected as "first" or "later".
#[derive(Default)]
struct IndexUses {
    first: usize,
    later: usize,
}
impl<'ast> Visit<'ast> for IndexUses {
    fn visit_expr_binary(&mut self, e: &'ast syn::ExprBinary) {
        if var(&e.left, "_i")
            && matches!(&*e.right, Expr::Lit(l) if matches!(&l.lit, Lit::Int(n) if n.base10_digits() == "0"))
        {
            match e.op {
                BinOp::Eq(_) => {
                    self.first += 1;
                    return;
                }
                BinOp::Gt(_) => {
                    self.later += 1;
                    return;
                }
                _ => {}
            }
        }
        syn::visit::visit_expr_binary(self, e)
    }
    fn visit_ident(&mut self, id: &'ast syn::Ident) {
        assert!(id != "_i", "unsupported dependence on child position");
    }
    fn visit_macro(&mut self, m: &'ast syn::Macro) {
        // Macro bodies are token trees, not parsed expressions.
        fn check(ts: proc_macro2::TokenStream) {
            for t in ts {
                match t {
                    proc_macro2::TokenTree::Group(g) => check(g.stream()),
                    proc_macro2::TokenTree::Ident(id) => assert!(id != "_i"),
                    _ => {}
                }
            }
        }
        check(m.tokens.clone())
    }
}

fn fold(source: &mut File, driver: &mut File) {
    let stmts = &function(source, "verify_compress_jagged").block.stmts;
    let start = stmts
        .iter()
        .position(|s| binding(s, "_reduce_public_values_stream"))
        .unwrap();
    let cut = stmts
        .iter()
        .position(|s| binding(s, "_verify_pubvals"))
        .unwrap();
    let init = &stmts[start..cut];
    let Stmt::Expr(Expr::ForLoop(mut loop_), None) = stmts[cut + 1].clone() else {
        panic!("expected aggregation immediately after the shard interface")
    };
    let Pat::Tuple(pat) = &*loop_.pat else {
        panic!("expected enumerated child")
    };
    assert!(pat.elems.len() == 2 && matches!(&pat.elems[0], Pat::Ident(p) if p.ident == "_i"));
    let Expr::MethodCall(enumerate) = &*loop_.expr else {
        panic!("missing enumerate")
    };
    let Expr::MethodCall(iter) = &*enumerate.receiver else {
        panic!("missing iterator")
    };
    assert!(
        enumerate.method == "enumerate"
            && enumerate.args.is_empty()
            && iter.args.is_empty()
            && iter.method == "into_iter"
            && var(&iter.receiver, "_verify_pubvals")
    );
    let mut uses = IndexUses::default();
    uses.visit_block(&loop_.body);
    // The initialization of the accumulator, and the digests a later child has to keep.
    assert_eq!((uses.first, uses.later), (1, 1));
    let tail = &stmts[cut + 2..];
    let end = tail
        .iter()
        .position(|s| matches!(assignment(s), Some(syn::Member::Named(n)) if n == "digest"))
        .unwrap();
    let writes = &tail[..end];
    assert!(!writes.is_empty());
    for stmt in writes {
        let Stmt::Expr(Expr::Assign(a), _) = stmt else {
            panic!("unsupported output step")
        };
        assert!(
            assignment(stmt).is_some() && matches!(&*a.right, Expr::Path(_)),
            "snapshot must only copy registers"
        );
    }
    loop_.body.stmts.push(parse_quote!({
        let mut snapshot = *_compress_public_values;
        let _compress_public_values = &mut snapshot;
        #(#writes)*
        snapshots.push((builder.get_mut_operations().vec.len(), snapshot));
    }));
    *function(driver, "fold").block = parse_quote!({
        let mut snapshots = Vec::new();
        #(#init)*
        let _verify_pubvals = vks_and_proofs;
        #loop_
        snapshots
    });
}

fn main() {
    let args: Vec<_> = env::args_os().collect();
    let machine = Path::new(&args[1]);
    let mut driver = read(Path::new(&args[2]));
    fold(&mut read(&machine.join("compress_jagged.rs")), &mut driver);
    fs::write(
        machine.join("formal_callers/fold.rs"),
        driver.into_token_stream().to_string(),
    )
    .unwrap();
    if args.len() > 3 {
        let probes = Path::new(&args[2]).parent().unwrap();
        let isolated = args[3] == "--callers";
        assert!(isolated || args[3] == "--record");
        tails::install(machine, probes, isolated);
        let path = machine.join("complete.rs");
        let mut source = read(&path);
        function(&mut source, "assert_complete").block.stmts.push(parse_quote!(
            super::formal_callers::record(*public_values, is_complete, builder.get_mut_operations().vec.len());
        ));
        fs::write(path, source.into_token_stream().to_string()).unwrap();
    }
}
