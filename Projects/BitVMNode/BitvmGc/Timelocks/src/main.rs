//! Lower the side-effect-free successful paths of the pinned Rust validator.
//! No source spans, line numbers or diagnostic strings are used for extraction.
use std::{collections::BTreeSet, env, fs, path::PathBuf};
use syn::{
    BinOp, Block, Expr, FnArg, ImplItem, Item, Lit, Pat, ReturnType, Signature, Stmt, Type, UnOp,
};

fn ty(t: &Type) -> String {
    match t {
        Type::Reference(r) if r.mutability.is_none() => ty(&r.elem),
        Type::Path(t) if t.path.is_ident("u32") => "Nat".into(),
        Type::Path(t) if t.path.is_ident("str") => "String".into(),
        Type::Path(t) if t.path.segments.len() == 1 => {
            let p = &t.path.segments[0];
            if p.ident == "Result" {
                let syn::PathArguments::AngleBracketed(a) = &p.arguments else {
                    panic!()
                };
                assert!(
                    a.args.len() == 1
                        && matches!(&a.args[0], syn::GenericArgument::Type(Type::Tuple(t)) if t.elems.is_empty())
                );
                "Prop".into()
            } else {
                p.ident.to_string()
            }
        }
        _ => panic!("unsupported Rust type"),
    }
}

fn variable(pat: &Pat) -> String {
    let Pat::Ident(p) = pat else {
        panic!("expected simple binding")
    };
    assert!(p.by_ref.is_none() && p.mutability.is_none() && p.subpat.is_none());
    p.ident.to_string()
}

fn variants(p: &Pat) -> Vec<String> {
    match p {
        Pat::Or(o) => o.cases.iter().flat_map(variants).collect(),
        Pat::Path(p) if p.path.segments.len() == 2 && p.path.segments[0].ident == "Network" => {
            vec![p.path.segments[1].ident.to_string()]
        }
        _ => panic!("unsupported network branch"),
    }
}

fn expr(e: &Expr) -> String {
    match e {
        Expr::Path(p) if p.path.is_ident("self") => "this".into(),
        Expr::Path(p) => p.path.get_ident().expect("expected local name").to_string(),
        Expr::Field(f) => {
            let syn::Member::Named(id) = &f.member else {
                panic!()
            };
            format!("({}.{}.val)", expr(&f.base), id)
        }
        Expr::Reference(r) if r.mutability.is_none() => expr(&r.expr),
        Expr::Paren(p) => expr(&p.expr),
        Expr::Lit(l) => match &l.lit {
            Lit::Int(n) => n.base10_parse::<u32>().unwrap().to_string(),
            Lit::Str(s) => format!("{:?}", s.value()),
            _ => panic!("unsupported literal"),
        },
        Expr::Binary(b) => {
            let op = match b.op {
                BinOp::BitAnd(_) => "&&&",
                BinOp::Ne(_) => "≠",
                BinOp::Lt(_) => "<",
                BinOp::Eq(_) => "=",
                _ => panic!("unsupported binary operation"),
            };
            format!("({} {op} {})", expr(&b.left), expr(&b.right))
        }
        Expr::Unary(u) if matches!(u.op, UnOp::Not(_)) => {
            format!("({} ^^^ 4294967295)", expr(&u.expr))
        }
        Expr::Call(c) => {
            let name = expr(&c.func);
            if name == "Ok" {
                assert!(
                    c.args.len() == 1 && matches!(&c.args[0], Expr::Tuple(t) if t.elems.is_empty())
                );
                return "True".into();
            }
            let args = c.args.iter().map(expr).collect::<Vec<_>>().join(" ");
            format!("({name} {args})")
        }
        Expr::MethodCall(c) => {
            let lhs = expr(&c.receiver);
            let op = c.method.to_string();
            if c.args.is_empty() {
                return format!("({op} {lhs})");
            }
            assert_eq!(c.args.len(), 1);
            let rhs = expr(&c.args[0]);
            match op.as_str() {
                "saturating_add" => format!("(min 4294967295 ({lhs} + {rhs}))"),
                "saturating_sub" => format!("({lhs} - {rhs})"),
                "saturating_mul" => format!("(min 4294967295 ({lhs} * {rhs}))"),
                "max" => format!("(max {lhs} {rhs})"),
                _ => panic!("unsupported method {op}"),
            }
        }
        Expr::Struct(s) if s.rest.is_none() => {
            let fields = s
                .fields
                .iter()
                .map(|f| {
                    let syn::Member::Named(id) = &f.member else {
                        panic!()
                    };
                    format!("{id} := ⟨{}, by decide⟩", expr(&f.expr))
                })
                .collect::<Vec<_>>()
                .join(",\n    ");
            format!("{{\n    {fields} }}")
        }
        Expr::Match(m) => {
            let mut arms = Vec::new();
            for a in &m.arms {
                assert!(a.guard.is_none());
                for v in variants(&a.pat) {
                    arms.push(format!("| .{v} => {}", expr(&a.body)));
                }
            }
            format!(
                "(match {} with\n    {})",
                expr(&m.expr),
                arms.join("\n    ")
            )
        }
        _ => panic!("unsupported expression"),
    }
}

// A question-mark propagates failure. Each bail! excludes its branch.
// Unroll only literal arrays of tuples whose bindings are local to the body.
fn success(stmts: &[Stmt]) -> String {
    let Some((head, tail)) = stmts.split_first() else {
        return "True".into();
    };
    let guard = match head {
        Stmt::Local(l) => {
            let init = l.init.as_ref().unwrap();
            assert!(init.diverge.is_none());
            return format!(
                "(let {} := {};\n    {})",
                variable(&l.pat),
                expr(&init.expr),
                success(tail)
            );
        }
        Stmt::Expr(Expr::Try(t), Some(_)) => expr(&t.expr),
        Stmt::Expr(Expr::If(i), _) if i.else_branch.is_none() => {
            assert!(
                matches!(i.then_branch.stmts.as_slice(), [Stmt::Macro(m)] if m.mac.path.is_ident("bail"))
            );
            format!("(¬ {})", expr(&i.cond))
        }
        Stmt::Expr(Expr::ForLoop(f), _) => {
            let Pat::Tuple(p) = f.pat.as_ref() else {
                panic!()
            };
            let Expr::Array(a) = f.expr.as_ref() else {
                panic!()
            };
            let body = success(&f.body.stmts);
            let mut terms = vec!["True".into()];
            for tuple in &a.elems {
                let Expr::Tuple(t) = tuple else { panic!() };
                assert_eq!(t.elems.len(), p.elems.len());
                let mut inner = body.clone();
                for (binding, value) in p.elems.iter().zip(&t.elems).rev() {
                    inner = format!("(let {} := {}; {inner})", variable(binding), expr(value));
                }
                terms.push(inner);
            }
            terms.join(" ∧\n      ")
        }
        Stmt::Expr(e, None) if tail.is_empty() => return expr(e),
        _ => panic!("unsupported validator statement"),
    };
    format!("({guard} ∧\n    {})", success(tail))
}

fn function(sig: &Signature, block: &Block) {
    let ReturnType::Type(_, result) = &sig.output else {
        panic!()
    };
    let args = sig
        .inputs
        .iter()
        .map(|arg| match arg {
            FnArg::Receiver(r) if r.mutability.is_none() => "(this : ProtocolTimingBudget)".into(),
            FnArg::Typed(t) => format!("({} : {})", variable(&t.pat), ty(&t.ty)),
            _ => panic!("unsupported parameter"),
        })
        .collect::<Vec<_>>()
        .join(" ");
    println!(
        "def {} {args} : {} :=\n  {}\n",
        sig.ident,
        ty(result),
        success(&block.stmts)
    );
}

fn main() {
    let repo = PathBuf::from(env::args().nth(1).unwrap());
    let parse =
        |name: &str| syn::parse_file(&fs::read_to_string(repo.join(name)).unwrap()).unwrap();
    let api = parse("crates/goat/src/constants.rs");
    let file = parse("crates/bitvm-gc/src/timelocks.rs");
    println!("-- Generated by extract-timelocks.\nnamespace BitVM.Timelocks\n\nset_option linter.unusedVariables false\n");
    for item in api.items.iter().chain(&file.items) {
        if let Item::Struct(s) = item {
            if s.ident == "TimelockConfig" || s.ident == "ProtocolTimingBudget" {
                println!("\nstructure {} where", s.ident);
                for f in &s.fields {
                    assert_eq!(ty(&f.ty), "Nat");
                    println!("  {} : Fin 4294967296", f.ident.as_ref().unwrap());
                }
            }
        }
    }
    let mut networks = BTreeSet::new();
    for item in &file.items {
        match item {
            Item::Const(k)
                if matches!(
                    ty(&k.ty).as_str(),
                    "TimelockConfig" | "ProtocolTimingBudget" | "Nat"
                ) =>
            {
                println!("def {} : {} := {}\n", k.ident, ty(&k.ty), expr(&k.expr))
            }
            Item::Fn(f) if f.sig.ident == "default_timelock_config" => {
                let [Stmt::Expr(Expr::Match(m), None)] = f.block.stmts.as_slice() else {
                    panic!()
                };
                for a in &m.arms {
                    networks.extend(variants(&a.pat));
                }
            }
            _ => {}
        }
    }
    assert_eq!(networks.len(), 5, "review the network enumeration");
    println!(
        "inductive Network where\n  | {}\n",
        networks.into_iter().collect::<Vec<_>>().join(" | ")
    );
    for item in &file.items {
        if let Item::Impl(i) = item {
            assert_eq!(ty(&i.self_ty), "ProtocolTimingBudget");
            for m in &i.items {
                let ImplItem::Fn(f) = m else { panic!() };
                function(&f.sig, &f.block);
            }
        }
    }
    let mut root = None;
    for item in &file.items {
        if let Item::Fn(f) = item {
            match f.sig.ident.to_string().as_str() {
                "validate_timelock_config" => root = Some(f),
                "estimated_block_interval_secs" | "default_pegin_abandon_buffer_blocks" => (),
                _ => function(&f.sig, &f.block),
            }
        }
    }
    let f = root.unwrap();
    function(&f.sig, &f.block);
    println!("end BitVM.Timelocks");
}
