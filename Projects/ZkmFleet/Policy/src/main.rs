//! Translate the two candidate pools and their shared runtime predicate.
use quote::quote;
use syn::visit_mut::VisitMut;

struct AllowEqual(usize);
impl VisitMut for AllowEqual {
    fn visit_expr_binary_mut(&mut self, node: &mut syn::ExprBinary) {
        if matches!(node.op, BinOp::Lt(_)) {
            self.0 += 1;
            node.op = syn::parse_quote!(<=);
        }
        syn::visit_mut::visit_expr_binary_mut(self, node);
    }
}
use syn::{visit::Visit, BinOp, Expr, Item, ItemFn, Local, Pat, Stmt, UnOp};

fn name(id: impl ToString) -> String {
    match id.to_string().as_str() {
        "namespace" => "space".into(),
        s => s.to_owned(),
    }
}

fn body(block: &syn::Block) -> String {
    let [Stmt::Expr(e, None)] = &block.stmts[..] else {
        panic!("expected a single expression")
    };
    term(e)
}

fn term(e: &Expr) -> String {
    match e {
        Expr::Block(b) => body(&b.block),
        Expr::Path(p) => name(p.path.get_ident().unwrap()),
        Expr::Field(f) => {
            let syn::Member::Named(id) = &f.member else {
                panic!()
            };
            format!("{}.{}", term(&f.base), name(id))
        }
        Expr::Reference(r) if r.mutability.is_none() => term(&r.expr),
        Expr::Unary(u) => match u.op {
            UnOp::Not(_) => format!("(!{})", term(&u.expr)),
            UnOp::Deref(_) => term(&u.expr),
            _ => panic!("unsupported unary operator"),
        },
        Expr::Closure(c) => {
            let [Pat::Ident(p)] = c.inputs.iter().collect::<Vec<_>>()[..] else {
                panic!()
            };
            format!("(fun {} => {})", name(&p.ident), term(&c.body))
        }
        Expr::Cast(c) if matches!(&*c.ty, syn::Type::Path(p) if p.path.is_ident("f64")) => {
            format!("(UInt64.toFloat {})", term(&c.expr))
        }
        Expr::Binary(b) => {
            let (x, y) = (term(&b.left), term(&b.right));
            match b.op {
                BinOp::And(_) => format!("({x} && {y})"),
                BinOp::Eq(_) => format!("({x} == {y})"),
                BinOp::Lt(_) => format!("(decide ({x} < {y}))"),
                BinOp::Le(_) => format!("(decide ({x} ≤ {y}))"),
                BinOp::Sub(_) => format!("({x} - {y})"),
                BinOp::Ge(_) => format!("(Float.le {y} {x})"),
                _ => panic!("unsupported binary operator"),
            }
        }
        Expr::MethodCall(m) => {
            let x = term(&m.receiver);
            let args: Vec<_> = m.args.iter().map(term).collect();
            match (m.method.to_string().as_str(), args.as_slice()) {
                ("iter" | "cloned" | "collect", []) => x,
                ("contains", [y]) => format!("(List.contains {x} {y})"),
                ("filter", [p]) => format!("(List.filter {p} {x})"),
                ("is_none_or", [p]) => format!("(Option.all {p} {x})"),
                _ => panic!("unsupported method {}", m.method),
            }
        }
        Expr::Call(c) if term(&c.func) == "takeable" && c.args.len() == 2 => {
            format!("(takeable {} {})", term(&c.args[0]), term(&c.args[1]))
        }
        _ => panic!("unsupported term {}", quote!(#e)),
    }
}

struct Find<'a>(&'static str, Option<&'a Local>);
impl<'a> Visit<'a> for Find<'a> {
    fn visit_local(&mut self, l: &'a Local) {
        if let Pat::Type(t) = &l.pat {
            if matches!(&*t.pat,Pat::Ident(i) if i.ident==self.0) {
                assert!(self.1.replace(l).is_none());
            }
        }
        syn::visit::visit_local(self, l);
    }
}

fn local<'a>(f: &'a ItemFn, id: &'static str) -> &'a Local {
    let mut find = Find(id, None);
    find.visit_block(&f.block);
    find.1.unwrap()
}

fn value(l: &Local) -> String {
    let init = l.init.as_ref().unwrap();
    assert!(init.diverge.is_none());
    term(&init.expr)
}

fn main() {
    let mut args = std::env::args().skip(1);
    let source = std::fs::read_to_string(args.next().unwrap()).unwrap();
    let file = syn::parse_file(&source).unwrap();
    let function = |id: &str| {
        let mut fs = file.items.iter().filter_map(|i| match i {
            Item::Fn(f) if f.sig.ident == id => Some(f),
            _ => None,
        });
        let f = fs.next().unwrap();
        assert!(fs.next().is_none());
        f
    };
    let takeable = function("takeable");
    let mode = args.next();
    let mut eligible = local(function("plan"), "eligible").clone();
    if mode.as_deref() == Some("--allow-equal") {
        let mut change = AllowEqual(0);
        change.visit_local_mut(&mut eligible);
        assert_eq!(change.0, 1);
    }
    let pool = local(function("choose_victims"), "pool");
    if mode.as_deref() == Some("--native") {
        println!(
            "{}",
            quote! {
                #takeable
                fn global(request:&Request)->Vec<PreemptionCandidate> { #eligible eligible }
                #[allow(unused_mut)] fn node(candidates:&[PreemptionCandidate],ip:&String,namespace:&str,priority:i32,
                        now:f64,selected:&HashSet<String>)->Vec<String> {
                    #pool pool.into_iter().map(|c| c.id.clone()).collect()
                }
            }
        );
        return;
    }
    println!("import Projects.ZkmFleet.Policy.Model\n\nnamespace Fleet.Policy\n");
    println!(
        "def takeable (c : Candidate) (now : Float) : Bool :=\n  {}\n",
        body(&takeable.block)
    );
    println!(
        "def eligible (request : Request) : List Candidate :=\n  {}\n",
        value(&eligible)
    );
    println!("def pool (candidates : List Candidate) (ip space : String) (priority : Int)\n    (now : Float) (selected : List String) : List Candidate :=\n  {}\n",value(pool));
    println!("end Fleet.Policy");
}
