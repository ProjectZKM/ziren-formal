//! Rust AST projections for the scheduler's quota decisions.
mod controls;
mod workload;
use quote::quote;
use std::{env, fs, path::PathBuf};
use syn::visit_mut::VisitMut;
use syn::{BinOp, Expr, ImplItem, ImplItemFn, Item, Lit, Pat, Stmt, UnOp};

fn method<'a>(file: &'a syn::File, ty: &str, name: &str) -> &'a ImplItemFn {
    let mut results = file.items.iter().filter_map(|item| {
        let Item::Impl(i) = item else { return None };
        let syn::Type::Path(t) = i.self_ty.as_ref() else {
            return None;
        };
        if !t.path.is_ident(ty) {
            return None;
        }
        i.items.iter().find_map(|f| match f {
            ImplItem::Fn(f) if f.sig.ident == name => Some(f),
            _ => None,
        })
    });
    let result = results.next().expect("missing method");
    assert!(results.next().is_none());
    result
}

fn name(e: &Expr) -> &syn::Ident {
    let Expr::Path(p) = e else {
        panic!("expected identifier")
    };
    p.path.get_ident().unwrap()
}

fn call<'a>(e: &'a Expr, method: &str) -> &'a syn::ExprMethodCall {
    let Expr::MethodCall(c) = e else {
        panic!("expected {method}")
    };
    assert_eq!(c.method, method);
    c
}

fn binding(p: &Pat) -> String {
    match p {
        Pat::Ident(i) if i.by_ref.is_none() && i.subpat.is_none() => i.ident.to_string(),
        Pat::Tuple(t) => format!(
            "({})",
            t.elems.iter().map(binding).collect::<Vec<_>>().join(", ")
        ),
        _ => panic!("unsupported binding"),
    }
}

fn init(s: &syn::Local) -> &Expr {
    let i = s.init.as_ref().unwrap();
    assert!(i.diverge.is_none());
    i.expr.as_ref()
}

fn expr(e: &Expr) -> String {
    match e {
        Expr::Path(p) if p.path.is_ident("self") => "q".into(),
        Expr::Path(_) => name(e).to_string(),
        Expr::Field(f) => {
            let syn::Member::Named(field) = &f.member else {
                panic!()
            };
            let id = if field == "namespace" {
                "space".into()
            } else {
                field.to_string()
            };
            let base = expr(&f.base);
            if base == "incoming" && id == "cleaned" {
                return "cleaned".into();
            }
            format!("{base}.{id}")
        }
        Expr::Reference(r) if r.mutability.is_none() => expr(&r.expr),
        Expr::Paren(p) => expr(&p.expr),
        Expr::Lit(l) => match &l.lit {
            Lit::Float(v) => format!(
                "(Float.ofBits {})",
                v.base10_parse::<f64>().unwrap().to_bits()
            ),
            Lit::Int(v) => v.base10_parse::<u16>().unwrap().to_string(),
            Lit::Str(v) => format!("{:?}", v.value()),
            Lit::Bool(b) => b.value.to_string(),
            _ => panic!("unsupported literal"),
        },
        Expr::Binary(b) => {
            let (x, y) = (expr(&b.left), expr(&b.right));
            let op = match b.op {
                BinOp::And(_) => "&&",
                BinOp::Or(_) => "||",
                BinOp::Eq(_) => "==",
                BinOp::Ne(_) => "!=",
                BinOp::Add(_) => "+",
                BinOp::Le(_) => return format!("(Float.le {x} {y})"),
                _ => panic!("unsupported operator"),
            };
            format!("({x} {op} {y})")
        }
        Expr::Unary(u) if matches!(u.op, UnOp::Not(_)) => format!("(!{})", expr(&u.expr)),
        Expr::Tuple(t) => format!(
            "({})",
            t.elems.iter().map(expr).collect::<Vec<_>>().join(", ")
        ),
        Expr::Closure(c) => {
            let args = c.inputs.iter().map(binding).collect::<Vec<_>>().join(" ");
            format!("(fun {args} => {})", expr(&c.body))
        }
        Expr::MethodCall(c) => {
            let lhs = expr(&c.receiver);
            if c.method == "fits_quota" {
                assert!(lhs == "q.fleet" && c.args.len() == 5);
                return "available".into();
            }
            if c.method == "reserve_job" {
                check_job_arguments(c);
                return format!("(reserve {})", expr(&c.args[5]));
            }
            let args = c.args.iter().map(expr).collect::<Vec<_>>();
            match (c.method.to_string().as_str(), args.as_slice()) {
                ("lock" | "clone" | "cloned" | "as_deref" | "as_ref" | "values", []) => lhs,
                ("get", [key]) if lhs == "n.tag_quotas" => format!("({lhs} {key})"),
                ("get", [key]) if lhs == "all" => {
                    format!("(all.find? (fun row => row.id == {key}))")
                }
                ("unwrap_or", [value]) => format!("({lhs}.getD {value})"),
                ("unwrap_or_default", []) => format!("({lhs}.getD {{}})"),
                ("fits", [g, c]) => format!("(fits {lhs} {g} {c})"),
                ("is_none_or", [pred]) => format!("({lhs}.all {pred})"),
                ("filter", [pred]) => format!("({lhs}.filter {pred})"),
                ("fold", [z, f]) => format!("({lhs}.foldl {f} {z})"),
                ("state", []) => format!("{lhs}.state"),
                ("is_err", []) => format!("(!{lhs})"),
                ("allocate", [a, mode]) => format!("(allocate n all {a} {mode})"),
                _ => panic!("unsupported method {}", c.method),
            }
        }
        Expr::Await(a) => expr(&a.base),
        Expr::Call(c) if name(&c.func) == "Some" && c.args.len() == 1 => {
            format!("(some {})", expr(&c.args[0]))
        }
        Expr::Call(c) if name(&c.func) == "terminal" && c.args.len() == 1 => {
            format!("(terminal {})", expr(&c.args[0]))
        }
        _ => panic!("unsupported expression {}", quote!(#e)),
    }
}

fn check_job_arguments(c: &syn::ExprMethodCall) {
    assert_eq!(c.args.len(), 6);
    assert_eq!(expr(&c.receiver), "q.fleet");
    for (arg, field) in c.args.iter().take(3).zip(["r.space", "r.tag", "r.id"]) {
        assert_eq!(expr(arg), field);
    }
    for (arg, field) in c.args.iter().skip(3).zip(["gpus", "cpus"]) {
        let a = call(arg, field);
        assert!(a.args.is_empty() && name(&a.receiver) == "r");
    }
}

fn decision(stmts: &[Stmt], tail: &str) -> String {
    let Some((head, rest)) = stmts.split_first() else {
        return tail.into();
    };
    match head {
        Stmt::Expr(Expr::Return(r), _) if rest.is_empty() => {
            let Expr::Call(c) = r.expr.as_deref().unwrap() else {
                panic!()
            };
            assert_eq!(c.args.len(), 1);
            match name(&c.func).to_string().as_str() {
                "Ok" => {
                    assert!(matches!(&c.args[0],Expr::Tuple(t) if t.elems.is_empty()));
                    ".replay".into()
                }
                "Err" => {
                    let Expr::Call(f) = &c.args[0] else { panic!() };
                    assert_eq!(name(&f.func), "refuse");
                    format!(".denied {}", expr(&f.args[0]))
                }
                _ => panic!("unexpected outcome"),
            }
        }
        Stmt::Local(l) => format!(
            "let {} := {}\n  {}",
            binding(&l.pat),
            expr(init(l)),
            decision(rest, tail)
        ),
        Stmt::Expr(Expr::If(i), _) if i.else_branch.is_none() => {
            let yes = decision(&i.then_branch.stmts, tail);
            let no = decision(rest, tail);
            if let Expr::Let(p) = i.cond.as_ref() {
                let Pat::TupleStruct(pattern) = p.pat.as_ref() else {
                    panic!()
                };
                assert!(pattern.path.is_ident("Some") && pattern.elems.len() == 1);
                format!(
                    "match {} with\n  | some {} => ({yes})\n  | none => {no}",
                    expr(&p.expr),
                    binding(&pattern.elems[0])
                )
            } else {
                format!("if {} then {yes} else\n  {no}", expr(&i.cond))
            }
        }
        _ => panic!("unsupported decision {}", quote!(#head)),
    }
}

fn quota(fits: &ImplItemFn, allocate: &ImplItemFn) {
    let [Stmt::Expr(body, None)] = fits.block.stmts.as_slice() else {
        panic!()
    };
    println!(
        "def fits (q : Limits) (gpus cpus : Float) : Bool :=\n  {}\n",
        expr(body)
    );
    let [Stmt::Expr(Expr::Try(_), _), Stmt::Local(ns), Stmt::Expr(Expr::If(_), _), Stmt::Local(tag), Stmt::Local(lock), old, Stmt::Expr(Expr::If(admit), _), Stmt::Expr(insert, _), Stmt::Expr(Expr::Call(done), None)] =
        allocate.block.stmts.as_slice()
    else {
        panic!("review allocation boundary")
    };
    assert_eq!(binding(&ns.pat), "n");
    assert_eq!(binding(&tag.pat), "tag_quota");
    assert_eq!(binding(&lock.pat), "all");
    assert_eq!(expr(&call(init(lock), "lock").receiver), "q.allocations");
    assert!(admit.else_branch.is_none());
    let write = call(insert, "insert");
    assert_eq!(expr(&write.receiver), "all");
    assert_eq!(expr(&write.args[0]), "a.id");
    assert_eq!(expr(&write.args[1]), "a");
    assert_eq!(name(&done.func), "Ok");
    let params = "(n : Namespace) (all : List Allocation) (a : Allocation)";
    println!(
        "def checkLimits {params} : Admission :=\n  let tag_quota := {}\n  {}\n",
        expr(init(tag)),
        decision(&admit.then_branch.stmts, ".write")
    );
    println!("def allocate {params} (restore : Bool) : Admission :=\n  let next : Admission := if {} then checkLimits n all a else .write\n  {}\n",
             expr(&admit.cond),decision(std::slice::from_ref(old),"next"));
}

fn main() {
    let repo = PathBuf::from(env::args().nth(1).unwrap());
    let parse =
        |name: &str| syn::parse_file(&fs::read_to_string(repo.join(name)).unwrap()).unwrap();
    let models = parse("crates/fleet-proto/src/models.rs");
    let fleet = parse("crates/fleet-scheduler/src/fleet.rs");
    let jobs = parse("crates/fleet-scheduler/src/workloads.rs");
    let mut fits = method(&models, "Quota", "fits").clone();
    let allocate = method(&fleet, "Scheduler", "allocate");
    let mut place = method(&jobs, "WorkloadController", "place_jobs").clone();
    match env::args().nth(2).as_deref() {
        Some("--native") => return controls::native(&fits, allocate),
        Some("--change-epsilon") => {
            let mut change = controls::Mutation {
                tolerance: true,
                count: 0,
            };
            change.visit_impl_item_fn_mut(&mut fits);
            assert_eq!(change.count, 2);
        }
        Some("--change-mode") => {
            let mut change = controls::Mutation::default();
            change.visit_impl_item_fn_mut(&mut place);
            assert_eq!(change.count, 1);
        }
        None => (),
        _ => panic!("unknown control"),
    }
    println!("-- Generated by quota-slice.\nimport Projects.ZkmFleet.Quota.Model\n\nnamespace Fleet.Quota\n");
    quota(&fits, allocate);
    workload::reservation(method(&fleet, "Scheduler", "reserve_job"));
    workload::place(&place);
    workload::report(&jobs, method(&jobs, "WorkloadController", "report"));
    println!("end Fleet.Quota");
}
