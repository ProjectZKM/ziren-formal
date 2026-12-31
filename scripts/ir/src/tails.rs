//! Extract statement suffixes and the rejecting completion disjuncts.
use super::{binding, function, read, var};
use quote::ToTokens;
use std::{fs, path::Path};
use syn::{parse_quote, BinOp, Expr, ImplItem, Item, Member, Stmt};

fn sets(stmt: &Stmt, base: &str, name: &str) -> bool {
    let Stmt::Expr(Expr::Assign(a), _) = stmt else {
        return false;
    };
    matches!(&*a.left, Expr::Field(f) if var(&f.base, base)
        && matches!(&f.member, Member::Named(n) if n == name))
}

// Disjunction permits projecting a necessary condition for acceptance.
// Do not descend under negation, conjunction, closures or nested branches.
fn completion<'a>(e: &'a Expr, row: &str, found: &mut Vec<&'a Expr>) {
    match e {
        Expr::Paren(e) => completion(&e.expr, row, found),
        Expr::Binary(b) if matches!(b.op, BinOp::Or(_)) => {
            completion(&b.left, row, found);
            completion(&b.right, row, found);
        }
        Expr::Binary(b)
            if matches!(b.op, BinOp::Ne(_))
                && matches!(&*b.left, Expr::Field(f) if var(&f.base, row)
                && matches!(&f.member, Member::Named(n) if n == "is_complete")) =>
        {
            assert!(
                matches!(&*b.right, Expr::Path(p) if p.qself.is_none()
                && p.path.segments.len() == 2 && p.path.segments[0].ident == "KoalaBear"
                && p.path.segments[1].ident == "ONE"),
                "unsupported host completion constant"
            );
            found.push(&b.right);
        }
        _ => {}
    }
}

fn invalid(stmts: &[Stmt]) -> bool {
    let [Stmt::Expr(Expr::Return(r), _)] = stmts else {
        return false;
    };
    let Some(Expr::Call(err)) = r.expr.as_deref() else {
        return false;
    };
    if !var(&err.func, "Err") || err.args.len() != 1 {
        return false;
    }
    let Expr::Call(reason) = &err.args[0] else {
        return false;
    };
    matches!(&*reason.func, Expr::Path(p) if p.path.segments.len() == 2
        && p.path.segments[0].ident == "MachineVerificationError"
        && p.path.segments[1].ident == "InvalidPublicValues")
}

fn guard(path: &Path, name: &str, row: &str) -> Expr {
    let file = read(path);
    let mut methods = file
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Impl(i) => Some(&i.items),
            _ => None,
        })
        .flatten()
        .filter_map(|item| match item {
            ImplItem::Fn(m) if m.sig.ident == name => Some(m),
            _ => None,
        });
    let method = methods.next().expect("missing verifier");
    assert!(methods.next().is_none(), "ambiguous verifier");
    let mut found = Vec::new();
    for s in &method.block.stmts {
        if let Stmt::Expr(Expr::If(i), _) = s {
            if i.else_branch.is_none() && i.attrs.is_empty() && invalid(&i.then_branch.stmts) {
                completion(&i.cond, row, &mut found);
            }
        }
    }
    assert_eq!(
        found.len(),
        1,
        "expected one rejecting completion disjunct in {name}"
    );
    found[0].clone()
}

fn suffix(path: &Path, name: &str, start: impl Fn(&Stmt) -> bool) -> Vec<Stmt> {
    let mut file = read(path);
    let stmts = &function(&mut file, name).block.stmts;
    let mut positions = stmts.iter().enumerate().filter(|(_, s)| start(s));
    let (i, _) = positions.next().expect("missing tail");
    assert!(positions.next().is_none(), "ambiguous tail");
    stmts[i..].to_vec()
}

pub(super) fn install(machine: &Path, probes: &Path, isolated: bool) {
    let mut callers = read(&probes.join("callers.rs"));
    if isolated {
        callers.items.push(parse_quote!(
            pub fn run() {
                emit_callers();
            }
        ));
    } else {
        callers.items.extend(read(&probes.join("machine.rs")).items);
    }
    let mut shrink = read(&probes.join("shrink.rs"));
    let compose = suffix(
        &machine.join("compress_jagged.rs"),
        "verify_compress_jagged",
        |s| sets(s, "_compress_public_values", "is_complete"),
    );
    let normalize = suffix(&machine.join("core_jagged.rs"), "verify_core_jagged", |s| {
        sets(s, "recursion_public_values", "is_complete")
    });
    let tail = suffix(
        &machine.join("wrap.rs"),
        "verify_wrap_jagged_core_with",
        |s| binding(s, "public_values"),
    );
    function(&mut callers, "compose")
        .block
        .stmts
        .extend(compose);
    function(&mut callers, "normalize")
        .block
        .stmts
        .extend(normalize);
    function(&mut shrink, "tail").block.stmts.extend(tail);
    let prover = machine.ancestors().nth(4).unwrap().join("prover/src");
    let guards = [
        (
            "compressedVerifier",
            "verify.rs",
            "verify_compressed",
            "public_values",
        ),
        (
            "shrinkVerifier",
            "verify.rs",
            "verify_shrink",
            "public_values",
        ),
        (
            "compactVerifier",
            "shrink/compact.rs",
            "verify_shrink_with",
            "pv",
        ),
        ("zkVerifier", "compress/zk.rs", "verify_zk_compressed", "pv"),
    ]
    .map(|(key, file, name, row)| {
        let rhs = guard(&prover.join(file), name, row);
        quote::quote!((#key, #rhs))
    });
    *function(&mut callers, "host_guards").block = parse_quote!({ [#(#guards),*] });
    fs::write(
        machine.join("formal_callers.rs"),
        callers.into_token_stream().to_string(),
    )
    .unwrap();
    fs::write(
        machine.join("formal_callers/shrink.rs"),
        shrink.into_token_stream().to_string(),
    )
    .unwrap();
}
