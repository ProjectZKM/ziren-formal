//! Projections of successful storage, placement and reported cleanup effects.
use super::*;
use syn::visit::Visit;

fn returned(stmt: &Stmt, variant: &str) {
    let Stmt::Expr(Expr::Return(r), _) = stmt else {
        panic!("expected early return")
    };
    let Expr::Call(c) = r.expr.as_deref().unwrap() else {
        panic!()
    };
    assert_eq!(name(&c.func), variant);
}

// Resource arguments on a normalized job key must reach admission unchanged.
fn resource_fields(e: &Expr) {
    let Expr::Struct(s) = e else {
        panic!("expected allocation construction")
    };
    assert!(s.path.is_ident("Allocation") && s.fields.len() == 5 && s.rest.is_none());
    for field in &s.fields {
        let syn::Member::Named(id) = &field.member else {
            panic!()
        };
        match id.to_string().as_str() {
            "id" | "gpus" | "cpus" => assert_eq!(name(&field.expr), id),
            "namespace" => assert_eq!(expr(&field.expr), "n.id"),
            "tag" => {
                let convert = call(&field.expr, "map");
                assert_eq!(name(&convert.receiver), "tag");
                let Expr::Path(p) = &convert.args[0] else {
                    panic!()
                };
                assert!(
                    p.path.segments.len() == 2
                        && p.path.segments[0].ident == "str"
                        && p.path.segments[1].ident == "to_owned"
                );
            }
            _ => panic!("review allocation record"),
        }
    }
}

pub fn reservation(r: &ImplItemFn) {
    let [Stmt::Local(ops), Stmt::Local(id), Stmt::Local(ns), Stmt::Local(row), Stmt::Local(previous), Stmt::Expr(Expr::If(quick), _), Stmt::Expr(Expr::Try(check), _), Stmt::Expr(Expr::If(failure), _), Stmt::Expr(Expr::Call(ok), None)] =
        r.block.stmts.as_slice()
    else {
        panic!("review reservation")
    };
    assert_eq!(binding(&id.pat), "id");
    assert_eq!(binding(&ns.pat), "n");
    assert_eq!(binding(&row.pat), "a");
    resource_fields(init(row));
    let Expr::Await(guard) = init(ops) else {
        panic!()
    };
    assert_eq!(expr(&call(&guard.base, "lock").receiver), "q.quota_ops");
    let get = call(&call(init(previous), "cloned").receiver, "get");
    assert_eq!(expr(&call(&get.receiver, "lock").receiver), "q.allocations");
    let old_key = expr(&get.args[0]);
    assert_eq!(binding(&previous.pat), "previous");
    assert!(quick.else_branch.is_none() && quick.then_branch.stmts.len() == 1);
    returned(&quick.then_branch.stmts[0], "Ok");
    assert_eq!(expr(&call(&check.expr, "allocate").receiver), "q");
    let Expr::Let(err) = failure.cond.as_ref() else {
        panic!()
    };
    assert!(matches!(err.pat.as_ref(),Pat::TupleStruct(p) if p.path.is_ident("Err")));
    let Expr::Await(save) = err.expr.as_ref() else {
        panic!()
    };
    let store = call(&save.base, "reserve");
    assert_eq!(expr(&store.receiver), "q.store");
    assert_eq!(expr(&store.args[0]), "a");
    assert!(failure.else_branch.is_none());
    returned(failure.then_branch.stmts.last().unwrap(), "Err");
    assert_eq!(name(&ok.func), "Ok");
    println!(
        "def reserveJob (n : Namespace) (all : List Allocation) (a : Allocation)
    (stored restore : Bool) : Bool :=
  let previous := all.find? (fun row => row.id == {old_key})
  if {} then true else {}.ok && stored\n",
        expr(&quick.cond),
        expr(&check.expr)
    );
}

#[derive(Default)]
struct Calls(Vec<String>);
impl<'ast> Visit<'ast> for Calls {
    fn visit_expr_method_call(&mut self, c: &'ast syn::ExprMethodCall) {
        self.0.push(c.method.to_string());
        syn::visit::visit_expr_method_call(self, c);
    }
}
fn calls(s: &Stmt, name: &str) -> usize {
    let mut seen = Calls::default();
    seen.visit_stmt(s);
    seen.0.iter().filter(|x| *x == name).count()
}

fn branch(stmts: &[Stmt], key: &str) -> usize {
    let indices: Vec<_> = stmts
        .iter()
        .enumerate()
        .filter(|(_, s)| calls(s, key) > 0)
        .map(|(ix, _)| ix)
        .collect();
    assert_eq!(indices.len(), 1, "review {key} dispatch");
    indices[0]
}

fn body_with<'a>(m: &'a ImplItemFn, key: &str) -> &'a [Stmt] {
    let mut bodies = m.block.stmts.iter().filter_map(|s| match s {
        Stmt::Expr(Expr::ForLoop(f), _)
            if calls(s, key) > 0
                && (key != "release_job"
                    || matches!(f.pat.as_ref(),Pat::Ident(p) if p.ident=="incoming")) =>
        {
            Some(f.body.stmts.as_slice())
        }
        _ => None,
    });
    let body = bodies.next().expect("expected job loop");
    assert!(bodies.next().is_none());
    body
}

fn invocation(e: &Expr) -> &syn::ExprMethodCall {
    match e {
        Expr::Try(t) => invocation(&t.expr),
        Expr::Await(a) => invocation(&a.base),
        Expr::MethodCall(c) => c,
        _ => panic!("unexpected effect {}", quote!(#e)),
    }
}

fn indented(s: &str) -> String {
    s.lines()
        .map(|l| format!("  {l}"))
        .collect::<Vec<_>>()
        .join("\n")
}

fn placement(stmts: &[Stmt], tail: Option<&str>) -> String {
    let Some((head, rest)) = stmts.split_first() else {
        return tail.expect("missing decision").into();
    };
    let Stmt::Expr(e, _) = head else {
        panic!("unexpected placement statement")
    };
    let field = match e {
        Expr::If(i) if i.else_branch.is_none() => {
            let next = placement(rest, tail);
            let yes = placement(&i.then_branch.stmts, Some(&next));
            return format!(
                "if {} then\n{}\nelse\n{}",
                expr(&i.cond),
                indented(&yes),
                indented(&next)
            );
        }
        Expr::Continue(c) if rest.is_empty() && c.label.is_none() => return "⟨r, false⟩".into(),
        Expr::Assign(a) => match expr(&a.left).as_str() {
            "r.quota_held" => format!("quota_held := {}", expr(&a.right)),
            "r.worker" => {
                let present = match a.right.as_ref() {
                    Expr::Path(p) if p.path.is_ident("None") => false,
                    Expr::Call(c) if name(&c.func) == "Some" && expr(&c.args[0]) == "worker" => {
                        true
                    }
                    _ => panic!("unexpected worker assignment"),
                };
                format!("worker := {present}")
            }
            _ => panic!("unexpected assignment"),
        },
        _ => {
            let c = invocation(e);
            match c.method.to_string().as_str() {
                "command" => {
                    assert!(rest.is_empty() && c.args.len() == 3);
                    assert!(
                        matches!(&c.args[1],Expr::Path(p) if p.path.segments.last().unwrap().ident=="LaunchJob")
                    );
                    assert_eq!(expr(&c.args[0]), "worker");
                    let Expr::Call(payload) = &c.args[2] else {
                        panic!()
                    };
                    assert!(
                        matches!(&*payload.func,Expr::Path(p) if p.path.segments.len()==2 &&
                            p.path.segments[0].ident=="message" && p.path.segments[1].ident=="launch")
                    );
                    assert_eq!(expr(&payload.args[0]), "r");
                    return "⟨r, true⟩".into();
                }
                "set_state" => {
                    assert_eq!(name(&c.receiver), "r");
                    format!("state := {}", expr(&c.args[0]))
                }
                "insert" | "save" | "preempt_for" | "set_detail" => return placement(rest, tail),
                other => panic!("unexpected placement effect {other}"),
            }
        }
    };
    format!("let r := {{ r with {field} }}\n{}", placement(rest, tail))
}

pub fn place(m: &ImplItemFn) {
    let body = body_with(m, "fits_quota");
    let start = branch(body, "fits_quota");
    let cut = &body[start..];
    assert_eq!(branch(cut, "command"), cut.len() - 1);
    assert_eq!(calls(&cut[branch(cut, "reserve_job")], "reserve_job"), 1);
    println!(
        "def place (r : Job) (available : Bool) (reserve : Bool → Bool) : Placement :=\n{}\n",
        indented(&placement(cut, None))
    );
}

fn terminal(file: &syn::File) {
    let term = file
        .items
        .iter()
        .find_map(|f| match f {
            Item::Fn(f) if f.sig.ident == "terminal" => Some(f),
            _ => None,
        })
        .unwrap();
    let [Stmt::Expr(Expr::Macro(m), None)] = term.block.stmts.as_slice() else {
        panic!()
    };
    assert!(m.mac.path.is_ident("matches"));
    let (input, options) = m
        .mac
        .parse_body_with(|input: syn::parse::ParseStream| {
            let e = input.parse::<Expr>()?;
            input.parse::<syn::Token![,]>()?;
            Ok((e, Pat::parse_multi(input)?))
        })
        .unwrap();
    let Pat::Or(opts) = options else { panic!() };
    let clauses = opts
        .cases
        .iter()
        .map(|p| {
            let Pat::Lit(s) = p else { panic!() };
            let Lit::Str(t) = &s.lit else { panic!() };
            format!("({} == {:?})", expr(&input), t.value())
        })
        .collect::<Vec<_>>()
        .join(" || ");
    println!("def terminal (state : String) : Bool :=\n  {clauses}\n");
}

pub fn report(file: &syn::File, m: &ImplItemFn) {
    terminal(file);
    let body = body_with(m, "release_job");
    let which = branch(body, "release_job");
    let Stmt::Expr(Expr::If(i), _) = &body[which] else {
        panic!()
    };
    let [Stmt::Expr(Expr::If(release), _), stmt] = i.then_branch.stmts.as_slice() else {
        panic!()
    };
    assert!(
        release.else_branch.is_none()
            && calls(stmt, "reserve_job") == 0
            && calls(stmt, "release_job") == 0
    );
    let (_, alt) = i.else_branch.as_ref().unwrap();
    let Expr::If(resume) = alt.as_ref() else {
        panic!()
    };
    assert!(resume.else_branch.is_none());
    let event = |branch: &syn::ExprIf, method: &str, held: bool| {
        let [Stmt::Expr(Expr::Try(effect), _), Stmt::Expr(Expr::Assign(flag), _)] =
            branch.then_branch.stmts.as_slice()
        else {
            panic!()
        };
        assert_eq!(expr(&flag.left), "r.quota_held");
        assert_eq!(expr(&flag.right), held.to_string());
        let c = invocation(&effect.expr);
        assert_eq!(c.method, method);
        assert_eq!(expr(&c.receiver), "q.fleet");
        if held {
            check_job_arguments(c);
            format!(".reserve {}", expr(&c.args[5]))
        } else {
            assert_eq!(expr(&c.args[0]), "r.space");
            assert_eq!(expr(&c.args[1]), "r.id");
            ".release".into()
        }
    };
    println!(
        "def reconcile (r : Job) (cleaned : Bool) : Reconcile :=
  if {} then
    if {} then {} else .retain
  else if {} then {} else .retain\n",
        expr(&i.cond),
        expr(&release.cond),
        event(release, "release_job", false),
        expr(&resume.cond),
        event(resume, "reserve_job", true)
    );
}
