//! Extract the fixed graph inputs passed to Bitcoin transaction constructors.
//! This is a projection of the successful Rust control flow.
mod sequence;
mod topology;

use std::{collections::BTreeMap, env, fs, path::Path};
use syn::{
    parse::Parser, punctuated::Punctuated, Block, Expr, FnArg, ImplItem, Item, Pat, Signature,
    Stmt, Token, Type,
};

type Map<T> = BTreeMap<String, T>;

fn parse(root: &Path, file: &str) -> syn::File {
    syn::parse_file(&fs::read_to_string(root.join(file)).unwrap()).unwrap()
}

fn path(e: &Expr) -> Vec<String> {
    let Expr::Path(p) = e else {
        panic!("expected a Rust path")
    };
    p.path
        .segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect()
}

// References and clones preserve outpoints. Follow only successful results.
fn value(e: &Expr) -> &Expr {
    match e {
        Expr::Reference(r) => value(&r.expr),
        Expr::Try(t) => value(&t.expr),
        Expr::MethodCall(m) if m.method == "clone" || m.method == "map_err" => value(&m.receiver),
        Expr::Call(c) if path(&c.func) == ["Ok"] => value(&c.args[0]),
        _ => e,
    }
}

fn name(e: &Expr) -> String {
    let [id] = path(value(e))
        .try_into()
        .expect("expected a local identifier");
    id
}

fn field(e: &Expr, member: &str) -> Expr {
    let Expr::Struct(s) = value(e) else {
        panic!("expected a struct with {member}")
    };
    s.fields
        .iter()
        .find(|f| matches!(&f.member,syn::Member::Named(i) if i == member))
        .unwrap_or_else(|| panic!("missing field {member}"))
        .expr
        .clone()
}

fn last(b: &Block) -> &Expr {
    let Some(Stmt::Expr(e, None)) = b.stmts.last() else {
        panic!("expected a return expression")
    };
    value(e)
}

fn ident(p: &Pat) -> String {
    let Pat::Ident(i) = p else {
        panic!("expected a name")
    };
    i.ident.to_string()
}

#[derive(Default)]
struct Locals {
    lets: Map<Expr>,
    pushes: Map<Expr>,
}

impl Locals {
    fn collect(&mut self, block: &Block, bound: Option<&str>) {
        for stmt in &block.stmts {
            match stmt {
                Stmt::Local(l) if matches!(l.pat, Pat::Ident(_)) => {
                    let key = ident(&l.pat);
                    let expr = value(&l.init.as_ref().unwrap().expr);
                    assert!(
                        self.lets.insert(key.clone(), expr.clone()).is_none(),
                        "shadowed {key}"
                    );
                }
                Stmt::Expr(Expr::ForLoop(l), _) => {
                    let Expr::MethodCall(it) = &*l.expr else {
                        panic!("unknown graph loop")
                    };
                    assert_eq!(it.method, "enumerate");
                    let Pat::Tuple(pat) = &*l.pat else {
                        panic!("unindexed loop")
                    };
                    assert_eq!(ident(&pat.elems[0]), "i");
                    assert!(bound.is_none(), "nested graph loop");
                    let Expr::MethodCall(domain) = &*it.receiver else {
                        panic!("unknown iterator")
                    };
                    let count = if domain.method == "zip" {
                        let Expr::MethodCall(left) = &*domain.receiver else {
                            panic!()
                        };
                        let Expr::MethodCall(right) = &domain.args[0] else {
                            panic!()
                        };
                        assert_eq!(left.method, "iter");
                        assert_eq!(right.method, "iter");
                        assert_eq!(name(&left.receiver), "watchtower_challenge_connectors");
                        assert_eq!(name(&right.receiver), "ack_connectors");
                        "watchtower_num"
                    } else {
                        assert_eq!(domain.method, "iter");
                        assert_eq!(name(&domain.receiver), "verifier_connectors");
                        "verifier_num"
                    };
                    self.collect(&l.body, Some(count));
                }
                Stmt::Expr(Expr::MethodCall(m), _) if m.method == "push" => {
                    let vector = name(&m.receiver);
                    let Expr::Call(cap) = &self.lets[&vector] else {
                        panic!("unknown vector")
                    };
                    assert_eq!(path(&cap.func), ["Vec", "with_capacity"]);
                    assert_eq!(name(&cap.args[0]), bound.expect("unexpected push"));
                    assert!(self
                        .pushes
                        .insert(vector, value(&m.args[0]).clone())
                        .is_none());
                }
                _ => (),
            }
        }
    }

    fn from(block: &Block) -> Self {
        let mut result = Self::default();
        result.collect(block, None);
        result
    }
}

struct Function {
    params: Vec<String>,
    body: Block,
}

impl Function {
    fn new(sig: &Signature, body: Block) -> Self {
        let params = sig
            .inputs
            .iter()
            .filter_map(|arg| match arg {
                FnArg::Typed(p) => Some(ident(&p.pat)),
                FnArg::Receiver(_) => None,
            })
            .collect();
        Self { params, body }
    }

    // Traverse the final tx.input vector in its actual order. Only graph-owned
    // inputs are in scope, excluding external fee replenishment on Prekickoff.
    fn wires(&self, vars: &Map<Expr>, txin_only: bool) -> Vec<Expr> {
        let result = last(&self.body);
        if txin_only {
            vec![result.clone()]
        } else {
            let raw = field(&field(result, "tx"), "input");
            let raw = if matches!(raw, Expr::Path(_)) {
                let n = name(&raw);
                assert_eq!(n, "txins");
                vars[&n].clone()
            } else {
                raw
            };
            let Expr::Macro(m) = raw else {
                panic!("unsupported transaction input list")
            };
            assert!(m.mac.path.is_ident("vec"));
            Punctuated::<Expr, Token![,]>::parse_terminated
                .parse2(m.mac.tokens)
                .unwrap()
                .into_iter()
                .collect()
        }
    }

    fn inputs(&self, txin_only: bool) -> Vec<usize> {
        let vars = Locals::from_constructor(&self.body);
        self.wires(&vars, txin_only)
            .iter()
            .map(|wire| {
                let Expr::MethodCall(m) = &vars[&name(wire)] else {
                    panic!("unsupported input primitive")
                };
                assert_eq!(m.method, "generate_taproot_leaf_tx_in");
                let id = name(&m.args[1]);
                self.params
                    .iter()
                    .position(|p| *p == id)
                    .expect("unbound input")
            })
            .collect()
    }
}

impl Locals {
    // Constructor loops build outputs. Only top-level bindings supply tx.input.
    fn from_constructor(b: &Block) -> Map<Expr> {
        let mut defs = Map::new();
        for stmt in &b.stmts {
            if let Stmt::Local(l) = stmt {
                if let Pat::Ident(_) = l.pat {
                    let key = ident(&l.pat);
                    let init = l.init.as_ref().expect("uninitialized binding");
                    assert!(
                        defs.insert(key.clone(), value(&init.expr).clone())
                            .is_none(),
                        "shadowed {key}"
                    );
                }
            }
        }
        defs
    }
}

fn functions(root: &Path) -> Map<Function> {
    let mut result = Map::new();
    for entry in fs::read_dir(root).unwrap() {
        let file = entry.unwrap().path();
        if file.extension().is_none_or(|s| s != "rs") {
            continue;
        }
        let parsed = syn::parse_file(&fs::read_to_string(file).unwrap()).unwrap();
        for item in parsed.items {
            match item {
                Item::Impl(i) if i.trait_.is_none() => {
                    let Type::Path(t) = *i.self_ty else { continue };
                    let owner = &t.path.segments.last().unwrap().ident;
                    for method in i.items {
                        if let ImplItem::Fn(f) = method {
                            let key = format!("{owner}::{}", f.sig.ident);
                            if f.sig.ident == "new_for_validation"
                                || f.sig.ident.to_string().ends_with("_input")
                            {
                                let func = Function::new(&f.sig, f.block);
                                assert!(result.insert(key, func).is_none());
                            }
                        }
                    }
                }
                Item::Fn(f) if f.sig.ident == "tx_output_input" => {
                    let outpoint = field(last(&f.block), "outpoint");
                    let Expr::MethodCall(txid) = field(&outpoint, "txid") else {
                        panic!()
                    };
                    assert_eq!(txid.method, "compute_txid");
                    assert_eq!(name(&txid.receiver), "transaction");
                    assert_eq!(name(&field(&outpoint, "vout")), "vout");
                }
                Item::Fn(f) if f.sig.ident == "pubin_disprove" => {
                    result.insert(f.sig.ident.to_string(), Function::new(&f.sig, *f.block));
                }
                _ => (),
            }
        }
    }
    result
}

fn api(root: &Path, file: &str, id: &str) -> Block {
    parse(root, file)
        .items
        .into_iter()
        .find_map(|item| match item {
            Item::Fn(f) if f.sig.ident == id => Some(*f.block),
            _ => None,
        })
        .unwrap()
}

struct Node {
    field: String,
    source: String,
    owner: String,
    index: Option<String>,
    arguments: Vec<Expr>,
}

fn graph(api: &Path, body: &Block, locals: &Locals) -> Vec<Node> {
    let mut types = Map::new();
    for item in parse(api, "types.rs").items {
        if let Item::Struct(s) = item {
            if s.ident != "BitvmGcGraph" {
                continue;
            }
            for f in s.fields {
                let Type::Path(t) = f.ty else {
                    panic!("unexpected graph field")
                };
                let seg = t.path.segments.last().unwrap();
                let owner = if seg.ident == "Vec" {
                    let syn::PathArguments::AngleBracketed(a) = &seg.arguments else {
                        panic!()
                    };
                    let syn::GenericArgument::Type(Type::Path(p)) = &a.args[0] else {
                        panic!()
                    };
                    p.path.get_ident().unwrap().to_string()
                } else {
                    seg.ident.to_string()
                };
                types.insert(f.ident.unwrap().to_string(), owner);
            }
        }
    }
    let Expr::Struct(out) = last(body) else {
        panic!("missing graph result")
    };
    assert!(out.path.is_ident("BitvmGcGraph"));
    assert!(out.rest.is_none());
    let mut nodes = vec![];
    for f in &out.fields {
        let syn::Member::Named(key) = &f.member else {
            panic!()
        };
        let field = key.to_string();
        let owner = types[&field].clone();
        if !owner.ends_with("Transaction") {
            continue;
        }
        let mut source = name(&f.expr);
        let mut index = None;
        let mut arguments = vec![];
        if matches!(field.as_str(), "cur_prekickoff" | "pegin") {
            assert_eq!(source, field);
        } else {
            let mut expr = &locals.lets[&source];
            if let Some(pushed) = locals.pushes.get(&source) {
                let Expr::Call(cap) = expr else {
                    panic!("unknown vector")
                };
                assert_eq!(path(&cap.func), ["Vec", "with_capacity"]);
                index = Some(name(&cap.args[0]));
                expr = pushed;
                if matches!(expr, Expr::Path(_)) {
                    source = name(expr);
                    expr = &locals.lets[&source];
                }
            }
            let Expr::Call(c) = expr else {
                panic!("expected constructor for {field}")
            };
            assert_eq!(path(&c.func), [owner.as_str(), "new_for_validation"]);
            arguments = c.args.iter().cloned().collect();
        }
        nodes.push(Node {
            field,
            owner,
            source,
            index,
            arguments,
        });
    }
    nodes
}

fn main() {
    let root = env::args().nth(1).unwrap();
    let tx = Path::new(&root).join("crates/goat/src/transactions");
    let api_root = Path::new(&root).join("crates/bitvm-gc/src");
    let funcs = functions(&tx);
    let topo = topology::Topology::load(&tx);
    let body = api(&api_root, "operator/api.rs", "generate_bitvm_graph");
    let locals = Locals::from(&body);
    let mut nodes = graph(&api_root, &body, &locals);
    match env::args().nth(2).as_deref() {
        None => (),
        Some("take1-sequence") => {
            let take1 = nodes.iter().find(|n| n.field == "take1").unwrap();
            return sequence::print(Path::new(&root), take1, &funcs, &locals);
        }
        Some(mode) => panic!("unknown mode {mode}"),
    }

    // This helper supplies an input to an independently assembled transaction.
    let pubin = api(&api_root, "verifier/api.rs", "build_pubin_disprove_txin");
    let pubin_locals = Locals::from(&pubin);
    let Expr::Call(call) = last(&pubin) else {
        panic!("expected PubinDisprove constructor")
    };
    assert_eq!(path(&call.func), ["pubin_disprove"]);
    nodes.push(Node {
        field: "pubin_disprove".into(),
        source: "pubin_disprove".into(),
        owner: "pubin_disprove".into(),
        index: None,
        arguments: call.args.iter().cloned().collect(),
    });

    println!("-- Generated by Projects/BitVMNode/BitvmGc/Graph/check.py.\nnamespace BitVM.Graph\n");
    println!("inductive Tx (watchtower_num verifier_num : Nat) where");
    for node in &nodes {
        let arg = node
            .index
            .as_ref()
            .map_or(String::new(), |s| format!(" (i : Fin {s})"));
        println!("  | {}{arg}", node.field);
    }
    println!("\n/-- Graph-owned inputs as (producer, output index) pairs. -/");
    println!("def inputs {{watchtower_num verifier_num : Nat}} : Tx watchtower_num verifier_num → List (Tx watchtower_num verifier_num × Nat)");
    for node in &nodes {
        let mut edges = Vec::new();
        if !node.arguments.is_empty() {
            let helper = node.owner == "pubin_disprove";
            let constructor = if helper {
                "pubin_disprove".into()
            } else {
                format!("{}::new_for_validation", node.owner)
            };
            let vars = if helper { &pubin_locals } else { &locals };
            for pos in funcs[&constructor].inputs(helper) {
                let actual = name(&node.arguments[pos]);
                let Expr::MethodCall(m) = &vars.lets[&actual] else {
                    panic!("expected output accessor")
                };
                let parent = match &*m.receiver {
                    Expr::Field(f) if name(&f.base) == "graph" => {
                        let syn::Member::Named(id) = &f.member else {
                            panic!()
                        };
                        nodes.iter().find(|n| *id == n.field).unwrap()
                    }
                    e => nodes.iter().find(|n| n.source == name(e)).unwrap(),
                };
                let getter = &funcs[&format!("{}::{}", parent.owner, m.method)];
                let slot = topo.slot(getter, m);
                let ix = if parent.index.is_some() {
                    assert_eq!(node.index, parent.index);
                    " i"
                } else {
                    ""
                };
                edges.push(format!("(.{}{ix}, {slot})", parent.field));
            }
        }
        let ix = if node.index.is_some() { " i" } else { "" };
        println!("  | .{}{ix} => [{}]", node.field, edges.join(", "));
    }
    println!("\nend BitVM.Graph");
}

#[cfg(test)]
mod tests {
    use super::*;

    // Check that data flow follows parameter bindings when declarations are reordered.
    #[test]
    fn constructor_argument_order() {
        let repo = env::var("BITVM_GRAPH_REPO").unwrap();
        let root = Path::new(&repo).join("crates/goat/src/transactions");
        let mut funcs = functions(&root);
        let f = funcs
            .get_mut("Take2Transaction::new_for_validation")
            .unwrap();
        let mut positions = f.inputs(false);
        let (d, f_slot) = (positions[1], positions[2]);
        f.params.swap(d, f_slot);
        positions.swap(1, 2);
        assert_eq!(f.inputs(false), positions);
    }

    // Output numbers are resolved from the topology declarations.
    #[test]
    fn topology_constant() {
        let repo = env::var("BITVM_GRAPH_REPO").unwrap();
        let root = Path::new(&repo).join("crates/goat/src/transactions");
        let funcs = functions(&root);
        let getter = &funcs["KickoffTransaction::connector_a_input"];
        let receiver = syn::parse_quote!(kickoff.connector_a_input());
        let mut topology = topology::Topology::load(&root);
        let old = topology.slot(getter, &receiver);
        topology.set_constant("kickoff::CONNECTOR_A", syn::parse_quote!(9));
        assert_ne!(old, "9");
        assert_eq!(topology.slot(getter, &receiver), "9");
    }
}
