//! Project the batch-job guards from the abstract syntax of the pinned crates.
use std::{collections::BTreeSet, env, fs, path::Path};
use syn::{
    parse_quote as p,
    visit::{self, Visit},
    BinOp, Block, Expr, Item, LitStr, Pat, Stmt, Token,
};

fn read(root: &Path, file: &str) -> syn::File {
    syn::parse_file(&fs::read_to_string(root.join(file)).unwrap()).unwrap()
}

fn name(pat: &Pat) -> &syn::Ident {
    let Pat::Ident(i) = pat else {
        panic!("expected a simple name")
    };
    &i.ident
}

fn method(file: &syn::File, key: &str) -> Block {
    let mut matches = file.items.iter().filter_map(|item| {
        let Item::Impl(i) = item else { return None };
        i.items.iter().find_map(|m| {
            let syn::ImplItem::Fn(f) = m else { return None };
            (f.sig.ident == key).then_some(f.block.clone())
        })
    });
    let result = matches.next().unwrap_or_else(|| panic!("missing {key}"));
    assert!(matches.next().is_none());
    result
}

fn local<'a>(block: &'a Block, key: &str) -> &'a Expr {
    block
        .stmts
        .iter()
        .find_map(|s| match s {
            Stmt::Local(l) if matches!(&l.pat,Pat::Ident(i) if i.ident==key) => {
                Some(&*l.init.as_ref().unwrap().expr)
            }
            _ => None,
        })
        .unwrap_or_else(|| panic!("missing local {key}"))
}

fn for_body(block: &Block, it: Expr) -> &Block {
    block
        .stmts
        .iter()
        .find_map(|s| match s {
            Stmt::Expr(Expr::ForLoop(l), _) if *l.expr == it => Some(&l.body),
            _ => None,
        })
        .expect("expected job loop")
}

fn result(block: &Block) -> &Expr {
    let Some(Stmt::Expr(expr, None)) = block.stmts.last() else {
        panic!("missing return")
    };
    expr
}

fn filter(e: &Expr) -> &Expr {
    match e {
        Expr::Block(b) => filter(result(&b.block)),
        Expr::MethodCall(m) if m.method == "filter" => {
            let Expr::Closure(c) = &m.args[0] else {
                panic!()
            };
            &c.body
        }
        Expr::MethodCall(m) => filter(&m.receiver),
        _ => panic!("no filter found"),
    }
}

// Atomic observations at the time a guard executes. State tests in the
// report release guard refer to the reconciled record, after status updates.
fn atom(e: &Expr) -> &'static str {
    let atoms: [(Expr, &str); 27] = [
        (p!(r.purged), "purged"),
        (p!(is_safe_id(&incoming.id)), "safeId"),
        (p!(incoming.status.is_object()), "objectStatus"),
        (p!(accepted.contains(&incoming.state())), "accepted"),
        (p!(r.worker.as_deref() == Some(worker_id)), "workerMatches"),
        (p!(r.lease == incoming.lease), "leaseMatches"),
        (p!(r.lease == c.lease()), "leaseMatches"),
        (p!(r.quota_held), "held"),
        (p!(terminal(r.state())), "terminal"),
        (p!(r.state() == "preempted"), "preempted"),
        (p!(incoming.cleaned), "cleaned"),
        (p!(c.cleaned()), "cleaned"),
        (p!(r.stop.is_some()), "stopping"),
        (p!(r.stop.is_none()), "!stopping"),
        (p!(c.is(NodeOperation::LaunchJob)), "launch"),
        (
            p!(matches!(
                NodeOperation::try_from(c.operation),
                Ok(NodeOperation::CancelJob | NodeOperation::PreemptJob)
            )),
            "stopCommand",
        ),
        (p!(c.worker == worker_id), "commandWorkerMatches"),
        (p!(c.done), "commandDone"),
        (p!(c.error.is_some()), "failed"),
        (p!(c.error.is_none()), "!failed"),
        (p!(r.worker.is_some()), "assigned"),
        (p!(r.state() == "queued"), "queued"),
        (p!(o.done), "commandDone"),
        (p!(o.worker == worker), "commandWorkerMatches"),
        (p!(o.is(operation)), "operationMatches"),
        (p!(o.parameters == c.parameters), "parametersMatch"),
        (p!(operation == NodeOperation::LaunchJob), "launch"),
    ];
    for (expr, label) in atoms {
        if &expr == e {
            return label;
        }
    }
    panic!("unknown atomic condition {e:?}")
}

#[derive(Default)]
struct Rules {
    fields: BTreeSet<String>,
    rules: Vec<(String, String)>,
}

impl Rules {
    fn lower(&mut self, e: &Expr) -> String {
        match e {
            Expr::Paren(g) => return self.lower(&g.expr),
            Expr::Unary(u) if matches!(u.op, syn::UnOp::Not(_)) => {
                return format!("(!{})", self.lower(&u.expr))
            }
            Expr::Binary(b) => match b.op {
                BinOp::And(_) | BinOp::Or(_) => {
                    let op = if matches!(b.op, BinOp::And(_)) {
                        "&&"
                    } else {
                        "||"
                    };
                    return format!("({} {op} {})", self.lower(&b.left), self.lower(&b.right));
                }
                BinOp::Ne(_) => {
                    let mut eq = b.clone();
                    eq.op = BinOp::Eq(Default::default());
                    return format!("(!{})", self.lower(&Expr::Binary(eq)));
                }
                _ => (),
            },
            _ => (),
        }
        let label = atom(e);
        let field = label.trim_start_matches('!');
        self.fields.insert(field.into());
        if label == field {
            format!("f.{field}")
        } else {
            format!("(!f.{field})")
        }
    }

    fn emit(&mut self, label: &str, e: &Expr) {
        let body = self.lower(e);
        self.rules.push((label.into(), body));
    }

    fn releases(&mut self, block: &Block, label: &str, mut guards: Vec<Expr>) {
        for (idx, s) in block.stmts.iter().enumerate() {
            let Stmt::Expr(expr, _) = s else { continue };
            if let Expr::If(branch) = expr {
                let mut path = guards.clone();
                // This projection starts from a resolved job/command lookup.
                if !matches!(&*branch.cond, Expr::Let(_)) {
                    path.push(*branch.cond.clone());
                }
                self.releases(&branch.then_branch, label, path);
                if matches!(
                    branch.then_branch.stmts.last(),
                    Some(Stmt::Expr(Expr::Continue(_) | Expr::Return(_), _))
                ) {
                    let cond = &branch.cond;
                    guards.push(p!(!(#cond)));
                }
            }
            if *expr == p!(self.fleet.release_job(&r.namespace, &r.id).await?) {
                let Stmt::Expr(next, _) = &block.stmts[idx + 1] else {
                    panic!()
                };
                assert_eq!(*next, p!(r.quota_held = false));
                let expr = guards
                    .iter()
                    .map(|g| self.lower(g))
                    .collect::<Vec<_>>()
                    .join(" && ");
                let target = match (label, self.rules.len()) {
                    ("report", 0) => "releaseReport",
                    ("result", 1) => "releaseLaunch",
                    ("result", 2) => "releaseStop",
                    _ => panic!("unexpected release site"),
                };
                self.rules.push((target.into(), expr));
            }
        }
    }
}

// Only the two launch fields used for matching are projected.
struct Payload(Vec<(String, Expr)>);
impl syn::parse::Parse for Payload {
    fn parse(input: syn::parse::ParseStream) -> syn::Result<Self> {
        let items;
        syn::braced!(items in input);
        let mut output = vec![];
        while !items.is_empty() {
            let key = items.parse::<LitStr>()?.value();
            items.parse::<Token![:]>()?;
            output.push((key, items.parse()?));
            if items.is_empty() {
                break;
            }
            items.parse::<Token![,]>()?;
        }
        Ok(Self(output))
    }
}

fn replay_fields(proto: &syn::File, place: &Block) -> Vec<&'static str> {
    let body = for_body(place, p!(assigned));
    let [Stmt::Expr(Expr::Try(call), _)] = body.stmts.as_slice() else {
        panic!("unexpected replay")
    };
    let Expr::MethodCall(call) = &*call.expr else {
        panic!()
    };
    assert_eq!(call.method, "command");
    assert_eq!(*call.receiver, p!(self));
    assert_eq!(call.args.len(), 3);
    assert_eq!(call.args[0], p!(r.worker.as_deref().unwrap()));
    assert_eq!(call.args[1], p!(NodeOperation::LaunchJob));
    assert_eq!(call.args[2], p!(message::launch(&r)));
    let launch = proto
        .items
        .iter()
        .find_map(|item| {
            let Item::Mod(m) = item else { return None };
            if m.ident != "command" {
                return None;
            }
            m.content.as_ref()?.1.iter().find_map(|i| match i {
                Item::Fn(f) if f.sig.ident == "launch" => Some(&f.block),
                _ => None,
            })
        })
        .unwrap();
    let Expr::Macro(expr) = result(launch) else {
        panic!()
    };
    assert!(expr.mac.path.is_ident("json"));
    let fields = expr.mac.parse_body::<Payload>().unwrap().0;
    let mut selectors = vec!["worker"];
    for key in ["id", "lease"] {
        let mut values = fields.iter().filter(|(k, _)| k == key);
        let (_, value) = values.next().unwrap();
        assert!(values.next().is_none());
        selectors.push(if *value == p!(job.id) {
            "job"
        } else if *value == p!(job.lease) {
            "lease"
        } else {
            panic!("unsupported launch field")
        });
    }
    selectors
}

#[derive(Default)]
struct Relay {
    failures: Vec<String>,
    commands: usize,
}

impl<'a> Visit<'a> for Relay {
    fn visit_expr_match(&mut self, expr: &'a syn::ExprMatch) {
        let key = if *expr.expr == p!(connect(endpoint.clone()).await) {
            "unavailable"
        } else if *expr.expr == p!(client.as_mut().unwrap().heartbeat(request).await) {
            "rejected"
        } else {
            return visit::visit_expr_match(self, expr);
        };
        let arm = expr
            .arms
            .iter()
            .find(|a| matches!(&a.pat,Pat::TupleStruct(t) if t.path.is_ident("Err")))
            .unwrap();
        let Expr::Block(block) = &*arm.body else {
            panic!()
        };
        let mut effects = vec![];
        for stmt in &block.block.stmts {
            match stmt {
                Stmt::Macro(m) if m.mac.path.segments.last().unwrap().ident == "warn" => (),
                Stmt::Expr(e, _) if *e == p!(client = None) => effects.push(".dropClient"),
                Stmt::Expr(e, _) if *e == p!(tokio::time::sleep(Duration::from_secs(2)).await) => {
                    effects.push(".wait")
                }
                Stmt::Expr(Expr::Continue(_), _) => effects.push(".retry"),
                _ => panic!("unsupported connection effect"),
            }
        }
        self.failures.push(format!(
            "def {key} : List Relay := [{}]",
            effects.join(", ")
        ));
        visit::visit_expr_match(self, expr);
    }

    fn visit_expr_for_loop(&mut self, expr: &'a syn::ExprForLoop) {
        if *expr.expr == p!(response.commands) {
            assert_eq!(name(&expr.pat), "command");
            let Expr::Try(_) = local(&expr.body, "parameters") else {
                panic!()
            };
            assert_eq!(
                local(&expr.body, "parameters"),
                &p!(command.parameters.context("missing command parameters")?)
            );
            assert_eq!(expr.body.stmts.len(), 2);
            let Stmt::Expr(e, _) = &expr.body.stmts[1] else {
                panic!()
            };
            assert_eq!(*e,p!(send(&input,json!({"command":{"id":command.id,"operation":command.operation,"parameters":parameters}})).await?));
            self.commands += 1;
        }
        visit::visit_expr_for_loop(self, expr);
    }
}

// Count all edits independently of the supported control-flow projection.
// An extra release in an unsupported branch must invalidate this slice.
#[derive(Default)]
struct ReleaseSites {
    calls: usize,
    clears: usize,
}
impl<'a> Visit<'a> for ReleaseSites {
    fn visit_expr_method_call(&mut self, call: &'a syn::ExprMethodCall) {
        if call.method == "release_job" && call.args.iter().any(|a| *a == p!(&r.id)) {
            self.calls += 1;
        }
        visit::visit_expr_method_call(self, call);
    }
    fn visit_expr_assign(&mut self, e: &'a syn::ExprAssign) {
        if *e.left == p!(r.quota_held) && *e.right == p!(false) {
            self.clears += 1;
        }
        visit::visit_expr_assign(self, e);
    }
}

fn check_command_fields(proto: &syn::File) {
    let mut checked = 0;
    for item in &proto.items {
        let Item::Impl(i) = item else { continue };
        if *i.self_ty != p!(CommandRecord) {
            continue;
        }
        for part in &i.items {
            let syn::ImplItem::Fn(f) = part else { continue };
            if f.sig.ident == "cleaned" {
                assert_eq!(
                    result(&f.block),
                    &p!(self.result["cleaned"].as_bool() == Some(true))
                );
                checked += 1;
            }
            if f.sig.ident == "lease" {
                assert_eq!(result(&f.block), &p!(text(&self.parameters, "lease")));
                checked += 1;
            }
        }
    }
    assert_eq!(checked, 2);
}

fn main() {
    let repo = env::args().nth(1).unwrap();
    let root = Path::new(&repo);
    let scheduler = read(root, "crates/fleet-scheduler/src/workloads.rs");
    let proto = read(root, "crates/fleet-proto/src/workload.rs");
    let node = read(root, "crates/fleet-node/src/main.rs");
    let report = method(&scheduler, "report");
    let place = method(&scheduler, "place_jobs");
    check_command_fields(&proto);
    let mut sites = ReleaseSites::default();
    sites.visit_block(&report);
    assert_eq!((sites.calls, sites.clears), (3, 3));
    let mut rules = Rules::default();
    rules.releases(for_body(&report, p!(&report.jobs)), "report", vec![]);
    rules.releases(for_body(&report, p!(&report.results)), "result", vec![]);
    assert_eq!(rules.rules.len(), 3);
    rules.emit("retryQueued", filter(local(&place, "assigned")));
    let command = method(&scheduler, "command");
    let Expr::Closure(same) = local(&command, "same") else {
        panic!()
    };
    let Expr::Block(same) = &*same.body else {
        panic!()
    };
    rules.emit("reuse", result(&same.block));
    let selectors = replay_fields(&proto, &place);
    let mut relay = Relay::default();
    relay.visit_file(&node);
    assert_eq!(relay.commands, 1);
    assert_eq!(relay.failures.len(), 2);
    println!("structure Facts where");
    for k in rules.fields {
        println!("  {k} : Bool := false");
    }
    for (n, body) in rules.rules {
        println!("\ndef {n} (f : Facts) : Bool :=\n  {body}");
    }
    println!(
        "\ndef payload : List Selector := [.{}]",
        selectors.join(", .")
    );
    for code in relay.failures {
        println!("{code}");
    }
}
