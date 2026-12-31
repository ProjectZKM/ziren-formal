//! Guard projection for Fleet container deployments. Match on Rust AST
//! nodes and preserve Boolean structure, nesting and early exits.
use std::{collections::BTreeSet, env, fs, path::Path};
use syn::{parse_quote as p, BinOp, Block, Expr, ExprIf, File, ImplItem, Item, Pat, Stmt, UnOp};

fn read(root: &Path, file: &str) -> File {
    syn::parse_file(&fs::read_to_string(root.join(file)).unwrap()).unwrap()
}

fn method(file: &File, ty: &str, name: &str) -> Block {
    let mut found = file
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Impl(m) if matches!(&*m.self_ty, syn::Type::Path(t) if t.path.is_ident(ty)) => {
                Some(&m.items)
            }
            _ => None,
        })
        .flatten()
        .filter_map(|i| match i {
            ImplItem::Fn(f) if f.sig.ident == name => Some(f.block.clone()),
            _ => None,
        });
    let body = found
        .next()
        .unwrap_or_else(|| panic!("missing method {name}"));
    assert!(found.next().is_none());
    body
}

fn local<'a>(block: &'a Block, name: &str) -> &'a Expr {
    let mut items = block.stmts.iter().filter_map(|s| match s {
        Stmt::Local(l) if matches!(&l.pat, Pat::Ident(p) if p.ident == name) => {
            Some(&*l.init.as_ref().unwrap().expr)
        }
        _ => None,
    });
    let expr = items
        .next()
        .unwrap_or_else(|| panic!("missing binding {name}"));
    assert!(items.next().is_none());
    expr
}

fn loop_body(block: &Block, over: Expr) -> &Block {
    block
        .stmts
        .iter()
        .find_map(|s| match s {
            Stmt::Expr(Expr::ForLoop(f), _) if *f.expr == over => Some(&f.body),
            _ => None,
        })
        .unwrap()
}

fn guard(stmt: &Stmt) -> &ExprIf {
    let Stmt::Expr(Expr::If(i), _) = stmt else {
        panic!("expected a guard")
    };
    assert!(i.else_branch.is_none());
    i
}

fn result(block: &Block) -> &Expr {
    let Some(Stmt::Expr(e, None)) = block.stmts.last() else {
        panic!("expected expression")
    };
    e
}

fn returning(stmt: &Stmt) -> &Expr {
    let g = guard(stmt);
    assert!(matches!(
        g.then_branch.stmts.last(),
        Some(Stmt::Expr(Expr::Return(_), _))
    ));
    &g.cond
}

fn skipping(stmt: &Stmt) -> &Expr {
    let g = guard(stmt);
    assert!(matches!(
        g.then_branch.stmts.last(),
        Some(Stmt::Expr(Expr::Continue(_), _))
    ));
    &g.cond
}

fn filter(expr: &Expr) -> &Expr {
    if let Expr::Block(b) = expr {
        let Some(Stmt::Expr(last, None)) = b.block.stmts.last() else {
            panic!("missing chain")
        };
        return filter(last);
    }
    let Expr::MethodCall(m) = expr else {
        panic!("expected a method chain")
    };
    if m.method == "filter" {
        let Expr::Closure(c) = &m.args[0] else {
            panic!("expected filter closure")
        };
        &c.body
    } else {
        filter(&m.receiver)
    }
}

#[derive(Default)]
struct Guards {
    entries: BTreeSet<&'static str>,
    labels: BTreeSet<&'static str>,
    rules: Vec<String>,
}

impl Guards {
    fn emit(&mut self, name: &str, guards: &[(&Expr, bool)]) {
        let terms: Vec<_> = guards
            .iter()
            .map(|(expr, pass)| {
                let cond = self.lower(expr);
                if *pass {
                    cond
                } else {
                    format!("(!{cond})")
                }
            })
            .collect();
        assert!(!terms.is_empty());
        self.rules.push(format!(
            "def {name} (f : Facts) : Bool :=\n  {}",
            terms.join(" &&\n  ")
        ));
    }

    fn lower(&mut self, expr: &Expr) -> String {
        match expr {
            Expr::Paren(p) => return self.lower(&p.expr),
            Expr::Block(b) if b.block.stmts.len() == 1 => return self.lower(result(&b.block)),
            Expr::If(i) if i.then_branch.stmts.len() == 1 && i.else_branch.is_some() => {
                return format!(
                    "(if {} then {} else {})",
                    self.lower(&i.cond),
                    self.lower(result(&i.then_branch)),
                    self.lower(&i.else_branch.as_ref().unwrap().1)
                )
            }
            Expr::MethodCall(m) if m.method == "is_some_and" && *m.receiver == p!(worker) => {
                let Expr::Closure(c) = &m.args[0] else {
                    panic!()
                };
                assert_eq!(c.inputs[0], p!(w));
                self.labels.insert("connected");
                return format!("(f.connected && {})", self.lower(&c.body));
            }
            Expr::MethodCall(m) if m.method == "any" && *m.receiver == p!(w.report.entries()) => {
                let Expr::Closure(c) = &m.args[0] else {
                    panic!()
                };
                assert_eq!(c.inputs[0], p!(s));
                return format!("(f.entries.any fun e => {})", self.lower(&c.body));
            }
            Expr::Binary(b) if matches!(b.op, BinOp::And(_) | BinOp::Or(_)) => {
                let op = if matches!(b.op, BinOp::And(_)) {
                    "&&"
                } else {
                    "||"
                };
                return format!("({} {op} {})", self.lower(&b.left), self.lower(&b.right));
            }
            Expr::Unary(u) if matches!(u.op, UnOp::Not(_)) => {
                return format!("(!{})", self.lower(&u.expr))
            }
            _ => {}
        }
        // Leaf descriptors bind a fact, its negation (!), the explicit
        // disabled setting ($), a previous rule (@), or an entry field (:).
        let atoms: &[(Expr, &str)] = &[
            (p!(c.worker != worker_id), "!sameWorker"),
            (p!(c.worker == worker), "sameWorker"),
            (p!(c.done), "done"),
            (p!(c.admitted), "admitted"),
            (p!(c.is(NodeOperation::SetApp)), "setApp"),
            (p!(c.error.is_none()), "!error"),
            (p!(c.stops()), "$true"),
            (p!(c.starts()), "$false"),
            (p!(c.cleaned()), "stopClean"),
            (p!(entry.is_container()), "container"),
            (p!(disabled), "$true"),
            (p!(c.scale_id().is_some()), "hasScale"),
            (p!(stale), "obsolete"),
            (p!(self.beyond_replica_count(&c)), "aboveReplicas"),
            (p!(already_ready), "matchingRunning"),
            (
                p!(self.capacity(&c.worker).is_some_and(|free| free.fits(need))),
                "capacityFits",
            ),
            (p!(fits), "@room"),
            (p!(self.place_start(&c, fits)?), "placedElsewhere"),
            (p!(s.is_container()), "container"),
            (
                p!(self
                    .fleet
                    .reserve_job(
                        s.namespace(),
                        s.tag(),
                        &format!("deployment:{}-{}", c.worker, s.name()),
                        g,
                        cpu,
                        false,
                    )
                    .await
                    .is_err()),
                "quotaError",
            ),
            (p!(scale.stop.is_none()), "!hasStop"),
            (p!(scale.update.is_none()), "!hasUpdate"),
            (p!(self.down(&intent)), "@down"),
            (p!(intent.disabled), "intentDisabled"),
            (
                p!(self
                    .inner
                    .lock()
                    .workers
                    .get(&intent.worker)
                    .filter(|w| now() - w.seen < 30.0)
                    .and_then(|w| w.report.entry(intent.entry().name()))
                    .is_some_and(|e| e.disabled() && e.cleaned())),
                "freshDisabledClean",
            ),
            (p!(command.done), "done"),
            (p!(command.error.is_some()), "error"),
            (p!(command.cleaned()), "stopClean"),
            (p!(command.updated(intent.entry().name())), "wroteEntry"),
            (p!(failure.is_some()), "startError"),
            (p!(refused.is_some()), "refused"),
            (p!(applied), "@applied"),
            (p!(s.name() == target.name()), ":sameName"),
            (p!(s.same_resources(target)), ":sameResources"),
            (p!(s.disabled() == scale.disabled), ":sameDisabled"),
            (p!(s.cleaned()), ":cleaned"),
            (p!(s.ready()), ":ready"),
            (p!(w.report.native_allocated(s)), ":native"),
            (p!(scale.disabled), "targetDisabled"),
            (
                p!(command.as_ref().is_some_and(|c| !c.done)),
                "startPending",
            ),
            (p!(w.report.ready), "workerReady"),
            (p!(w.draining), "draining"),
            (p!(now() - w.seen > 30.0), "tooOld"),
            (p!(connected), "connected"),
            (p!(now() - ready_since > timeout), "expired"),
        ];
        let name = atoms
            .iter()
            .find(|(e, _)| e == expr)
            .unwrap_or_else(|| panic!("unsupported guard {expr:?}"))
            .1;
        if let Some(setting) = name.strip_prefix('$') {
            return format!("(f.disabled == some {setting})");
        }
        if let Some(entry) = name.strip_prefix(':') {
            self.entries.insert(entry);
            return format!("e.{entry}");
        }
        if name == "capacityFits" {
            self.labels.insert("freeFits");
            return "(eligible f && f.freeFits)".into();
        }
        if let Some(rule) = name.strip_prefix('@') {
            return format!("({rule} f)");
        }
        let field = name.trim_start_matches('!');
        self.labels.insert(field);
        if field != name {
            format!("(!f.{field})")
        } else {
            format!("f.{field}")
        }
    }
}

fn report(controller: &File, rules: &mut Guards) {
    let body = method(controller, "WorkloadController", "report");
    assert_eq!(*local(&body, "_ops"), p!(self.ops.lock().await));
    let results = loop_body(&body, p!(&report.results));
    let [Stmt::Local(command), worker, pending, ..] = results.stmts.as_slice() else {
        panic!()
    };
    assert_eq!(
        *command.init.as_ref().unwrap().expr,
        p!(self.inner.lock().commands.get(&result.id).cloned())
    );
    let fresh = guard(pending);
    let [done, result, error, _, _, set, ..] = fresh.then_branch.stmts.as_slice() else {
        panic!()
    };
    assert_eq!(*done, p!(c.done = true;));
    assert_eq!(*result, p!(c.result = result.result.clone();));
    assert_eq!(*error, p!(c.error = result.error.clone();));
    let set = guard(set);
    let [entry, release, _] = set.then_branch.stmts.as_slice() else {
        panic!()
    };
    assert_eq!(*entry, p!(let entry = c.entry();));
    let release = guard(release);
    assert_eq!(
        release.then_branch,
        p!({
            self.fleet
                .release_job(
                    entry.namespace(),
                    &format!("deployment:{}-{}", worker_id, entry.name()),
                )
                .await?;
        })
    );
    rules.emit(
        "release",
        &[
            (returning(worker), false),
            (&fresh.cond, true),
            (&set.cond, true),
            (&release.cond, true),
        ],
    );
}

fn starts(controller: &File, rules: &mut Guards) {
    let body = method(controller, "WorkloadController", "advance_apps");
    assert_eq!(*local(&body, "_ops"), p!(self.ops.lock().await));
    let waiting = filter(local(&body, "waiting"));
    let loop_ = loop_body(&body, p!(waiting));
    let [entry, disabled, stale, stop, start, admitted, save, insert] = loop_.stmts.as_slice()
    else {
        panic!()
    };
    assert_eq!(*entry, p!(let s = c.entry();));
    assert_eq!(*disabled, p!(let disabled = c.stops();));
    assert_eq!(*guard(stop).cond, p!(disabled));
    assert_eq!(
        *insert,
        p!(self.inner.lock().commands.insert(c.id.clone(), c);)
    );
    assert_eq!(*admitted, p!(c.admitted = true;));
    assert_eq!(*save, p!(self.save("commands", &c.id, &c)?;));
    let stale = guard(stale);
    let [_, retire] = stale.then_branch.stmts.as_slice() else {
        panic!()
    };
    assert_eq!(
        *local(&stale.then_branch, "stale"),
        p!({
            let i = self.inner.lock();
            i.deployments
                .get(&format!("{}-{}", c.worker, s.name()))
                .and_then(|d| d.scale.as_ref())
                .is_none_or(|d| c.scale_id() != Some(d.id()))
        })
    );
    let start = guard(start);
    let [replicas, _, need, split, _, moved, room, quota] = start.then_branch.stmts.as_slice()
    else {
        panic!()
    };
    assert_eq!(*need, p!(let need = s.total(0.0);));
    assert_eq!(*split, p!(let (g, cpu) = (need.gpus, need.cpus);));
    let Expr::Block(inside) = local(&start.then_branch, "already_ready") else {
        panic!()
    };
    let Expr::MethodCall(worker) = result(&inside.block) else {
        panic!()
    };
    assert!(worker.method == "is_some_and");
    assert_eq!(*worker.receiver, p!(i.workers.get(&c.worker)));
    let Expr::Closure(w) = &worker.args[0] else {
        panic!()
    };
    let Expr::Block(entries) = &*w.body else {
        panic!()
    };
    let Expr::MethodCall(any) = result(&entries.block) else {
        panic!()
    };
    assert!(any.method == "any");
    assert_eq!(*any.receiver, p!(w.report.entries()));
    let Expr::Closure(v) = &any.args[0] else {
        panic!()
    };
    assert_eq!(
        *v.body,
        p!(v.name() == s.name()
            && (v.ready() || w.report.native_allocated(v))
            && !v.disabled()
            && v.same_resources(s))
    );
    let capacity = method(controller, "WorkloadController", "capacity");
    assert_eq!(*local(&capacity, "w"), p!(i.workers.get(worker)?));
    rules.emit("eligible", &[(returning(&capacity.stmts[2]), false)]);
    rules.emit("room", &[(local(&start.then_branch, "fits"), true)]);
    let outer = &stale.cond;
    let inner = skipping(retire);
    let barred = p!(#outer && #inner);
    rules.emit(
        "admitStart",
        &[
            (waiting, true),
            (&barred, false),
            (&start.cond, true),
            (skipping(replicas), false),
            (skipping(moved), false),
            (skipping(room), false),
            (skipping(quota), false),
        ],
    );
    let starting = local(&capacity, "starting");
    assert!(
        matches!(starting, Expr::MethodCall(m) if m.method == "map" &&
        m.args[0] == p!(|c| c.entry().total(0.0)))
    );
    assert_eq!(
        *local(&capacity, "claimed"),
        p!(Resources::sum(
            pending
                .chain(starting)
                .chain([Self::pod_claims(&i, worker)])
        ))
    );
    assert_eq!(
        *capacity.stmts.last().unwrap(),
        Stmt::Expr(p!(Some(w.report.free().less(claimed))), None)
    );
    rules.emit("pendingCharge", &[(filter(starting), true)]);
}

fn scale(source: &File, rules: &mut Guards) {
    let down = method(source, "WorkloadController", "down");
    let [Stmt::Expr(expr, None)] = down.stmts.as_slice() else {
        panic!()
    };
    rules.emit("down", &[(expr, true)]);
    let body = method(source, "WorkloadController", "advance_scale");
    let drain = guard(&body.stmts[1]);
    assert_eq!(*drain.cond, p!(scale.phase() == Phase::Draining));
    let [.., issue, stop, Stmt::Expr(Expr::Block(update), _), phase, save] =
        drain.then_branch.stmts.as_slice()
    else {
        panic!()
    };
    assert_eq!(*phase, p!(scale.phase = Phase::Starting as i32;));
    assert_eq!(*save, p!(self.save_scale(&key, scale.clone())?;));
    let issue = guard(issue);
    assert_eq!(
        issue.then_branch.stmts[0],
        p!(scale.stop = Some(self.scale_command(&intent, &intent.spec, true, "stop")?);)
    );
    rules.emit("issueStop", &[(&issue.cond, true)]);
    let stop = guard(stop);
    assert_eq!(*stop.cond, p!(let Some(stop) = &scale.stop));
    let [record, pending, bad] = stop.then_branch.stmts.as_slice() else {
        panic!()
    };
    assert_eq!(
        *record,
        p!(let command = self.inner.lock().commands.get(stop).cloned().unwrap();)
    );
    rules.emit(
        "stopConfirmed",
        &[(returning(pending), false), (returning(bad), false)],
    );
    let [_, record, pending, bad] = update.block.stmts.as_slice() else {
        panic!()
    };
    assert_eq!(
        *record,
        p!(let command = self.inner.lock().commands.get(scale.update.as_ref().unwrap()).cloned().unwrap();)
    );
    rules.emit(
        "updateConfirmed",
        &[(returning(pending), false), (returning(bad), false)],
    );
    let [.., pending, _, _, _, _, status, failure, ready, _, _, _, complete, _, _] =
        body.stmts.as_slice()
    else {
        panic!()
    };
    assert_eq!(*complete, p!(scale.phase = Phase::Complete as i32;));
    let Stmt::Local(status) = status else {
        panic!()
    };
    assert_eq!(status.pat, p!((connected, applied, refused)));
    let Expr::Block(b) = &*status.init.as_ref().unwrap().expr else {
        panic!()
    };
    assert_eq!(
        *local(&b.block, "worker"),
        p!(i.workers
            .get(&intent.worker)
            .filter(|w| now() - w.seen < 30.0))
    );
    assert_eq!(*local(&b.block, "target"), p!(scale.target_entry()));
    let Expr::Tuple(t) = result(&b.block) else {
        panic!()
    };
    assert_eq!(t.elems[0], p!(worker.is_some()));
    assert_eq!(t.elems[2], p!(refused));
    rules.emit("applied", &[(&t.elems[1], true)]);
    rules.emit(
        "finish",
        &[
            (returning(pending), false),
            (returning(failure), false),
            (returning(ready), false),
        ],
    );
}

// A stricter variant is run only as a correspondence check.
#[derive(Default)]
struct Tighten(usize);

impl syn::visit_mut::VisitMut for Tighten {
    fn visit_expr_binary_mut(&mut self, expr: &mut syn::ExprBinary) {
        if *expr.left == p!(already_ready) && matches!(expr.op, BinOp::Or(_)) {
            expr.op = p!(&&);
            self.0 += 1;
        }
        syn::visit_mut::visit_expr_binary_mut(self, expr);
    }
}

fn main() {
    let root = env::args().nth(1).unwrap();
    let root = Path::new(&root).join("crates");
    let mut controller = read(&root, "fleet-scheduler/src/workloads.rs");
    if let Some(control) = env::args().nth(2) {
        assert_eq!(control, "--tighten");
        let mut change = Tighten::default();
        syn::visit_mut::VisitMut::visit_file_mut(&mut change, &mut controller);
        assert_eq!(change.0, 1);
    }
    let scale_src = read(&root, "fleet-scheduler/src/workloads_scale.rs");
    let proto = read(&root, "fleet-proto/src/workload.rs");
    assert_eq!(
        method(&proto, "CommandRecord", "cleaned"),
        p!({ self.result["cleaned"].as_bool() == Some(true) })
    );
    assert_eq!(
        method(&proto, "CommandRecord", "starts"),
        p!({ self.parameters["disabled"].as_bool() == Some(false) })
    );
    assert_eq!(
        method(&proto, "CommandRecord", "stops"),
        p!({ self.parameters["disabled"].as_bool() == Some(true) })
    );
    assert_eq!(
        method(&proto, "CommandRecord", "updated"),
        p!({
            self.result["updated"]
                .as_array()
                .is_some_and(|names| names.iter().any(|n| n.as_str() == Some(name)))
        })
    );
    let mut rules = Guards::default();
    report(&controller, &mut rules);
    starts(&controller, &mut rules);
    scale(&scale_src, &mut rules);
    println!("-- Generated by Projects/ZkmFleet/App/check.py.\nnamespace Fleet.App\n\nstructure Entry where");
    for label in rules.entries {
        println!("  {label} : Bool");
    }
    println!("\nstructure Facts where\n  disabled : Option Bool\n  entries : List Entry");
    for label in rules.labels {
        println!("  {label} : Bool");
    }
    println!("\n{}\n\nend Fleet.App", rules.rules.join("\n\n"));
}
