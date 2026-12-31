//! Resolve the version and raw nSequence values of a transaction. Each input is
//! followed from the constructor through its connector to the CSV configuration.
use super::*;
use syn::{parse_quote as p, Lit};

/// Inherent and trait methods, keyed by the type and method name.
fn methods(file: syn::File, result: &mut Map<Function>) {
    for item in file.items {
        let Item::Impl(i) = item else { continue };
        let Type::Path(owner) = *i.self_ty else {
            continue;
        };
        let owner = &owner.path.segments.last().unwrap().ident;
        for method in i.items {
            let ImplItem::Fn(f) = method else { continue };
            // Associated conversions such as From can repeat a method name.
            if i.trait_
                .as_ref()
                .is_some_and(|(_, t, _)| !t.is_ident("TaprootConnector"))
            {
                continue;
            }
            let key = format!("{owner}::{}", f.sig.ident);
            assert!(
                result
                    .insert(key.clone(), Function::new(&f.sig, f.block))
                    .is_none(),
                "repeated {key}"
            );
        }
    }
}

fn call(e: &Expr) -> (Vec<String>, Vec<Expr>) {
    let Expr::Call(c) = value(e) else {
        panic!("expected a call")
    };
    (path(&c.func), c.args.iter().cloned().collect())
}

/// The primitives must keep the literal encodings assumed by the projection.
fn primitives(root: &Path) {
    let find = |file, id| api(root, file, id);
    let base = "crates/goat/src/connectors/base.rs";
    let plain = find(base, "generate_default_tx_in");
    assert_eq!(field(last(&plain), "sequence"), p!(Sequence::MAX));
    assert_eq!(field(last(&plain), "previous_output"), p!(input.outpoint));
    let timed: Block = p!({
        let mut tx_in = generate_default_tx_in(input);
        tx_in.sequence = Sequence(num_blocks);
        tx_in
    });
    assert_eq!(find(base, "generate_timelock_tx_in"), timed);
    let csv: Block = p!({
        script! {
          { num_blocks_timelock }
          OP_CSV
          OP_DROP
          { *public_key }
          OP_CHECKSIG
        }
        .compile()
    });
    let scripts = "crates/goat/src/scripts.rs";
    let timed = find(scripts, "generate_timelock_taproot_script");
    assert_eq!(script(&timed), script(&csv));
}

// Macro bodies carry delimiter spans, so compare the tokens of the invocation.
fn script(b: &Block) -> String {
    let [Stmt::Expr(Expr::MethodCall(m), None)] = b.stmts.as_slice() else {
        panic!("unsupported script function")
    };
    assert_eq!(m.method, "compile");
    let Expr::Macro(s) = &*m.receiver else {
        panic!("expected a script macro")
    };
    assert!(s.mac.path.is_ident("script"));
    s.mac.tokens.to_string()
}

struct Connectors {
    methods: Map<Function>,
}

impl Connectors {
    fn load(root: &Path) -> Self {
        let mut found = Map::new();
        let dir = root.join("crates/goat/src/connectors");
        for entry in fs::read_dir(dir).unwrap() {
            let file = entry.unwrap().path();
            methods(
                syn::parse_file(&fs::read_to_string(file).unwrap()).unwrap(),
                &mut found,
            );
        }
        methods(parse(root, "crates/bitvm-gc/src/types.rs"), &mut found);
        Self { methods: found }
    }

    /// Follow a parameter accessor to the connector type and constructor arguments.
    fn constructed(&self, owner: &str, accessor: &str) -> (String, Vec<Expr>) {
        let body = &self.methods[&format!("{owner}::{accessor}")].body;
        assert_eq!(body.stmts.len(), 1);
        if let Expr::MethodCall(m) = last(body) {
            assert_eq!(*m.receiver, p!(self.instance_parameters));
            assert_eq!(owner, "BitvmGcGraphParameters");
            assert!(m.args.is_empty());
            return self.constructed("BitvmGcInstanceParameters", &m.method.to_string());
        }
        let (func, args) = call(last(body));
        let [connector, new] = func.as_slice() else {
            panic!("expected a connector constructor")
        };
        assert_eq!(new, "new");
        (connector.clone(), args)
    }

    /// Dispatch the trait method at a literal leaf and return the primitive call.
    fn leaf(&self, connector: &str, method: &str, leaf: u32) -> (String, Vec<Expr>) {
        let dispatch = &self.methods[&format!("{connector}::{method}")].body;
        let Expr::Match(m) = last(dispatch) else {
            panic!("expected leaf dispatch")
        };
        assert_eq!(name(&m.expr), "leaf_index");
        let arm = m
            .arms
            .iter()
            .find(|a| match &a.pat {
                Pat::Lit(l) => {
                    matches!(&l.lit, Lit::Int(n) if n.base10_parse::<u32>().unwrap() == leaf)
                }
                Pat::Wild(_) => panic!("leaf {leaf} is not dispatched"),
                _ => panic!("unsupported leaf pattern"),
            })
            .unwrap();
        assert!(arm.guard.is_none());
        let Expr::MethodCall(inner) = &*arm.body else {
            panic!("expected a leaf method")
        };
        assert_eq!(name(&inner.receiver), "self");
        let body = &self.methods[&format!("{connector}::{}", inner.method)].body;
        assert_eq!(body.stmts.len(), 1);
        let (func, args) = call(last(body));
        let [func] = func.as_slice() else {
            panic!("unexpected leaf primitive")
        };
        (func.clone(), args)
    }

    /// The configuration field stored in the given member of the connector.
    fn config(&self, connector: &str, member: &Expr, actual: &[Expr]) -> String {
        let Expr::Field(f) = member else {
            panic!("expected a stored timelock")
        };
        assert_eq!(name(&f.base), "self");
        let syn::Member::Named(member) = &f.member else {
            panic!()
        };
        let new = &self.methods[&format!("{connector}::new")];
        let Expr::Field(source) = field(last(&new.body), &member.to_string()) else {
            panic!("expected a configured timelock")
        };
        let config = name(&source.base);
        let pos = new.params.iter().position(|p| *p == config).unwrap();
        assert_eq!(*value(&actual[pos]), p!(self.timelock_config));
        let syn::Member::Named(key) = &source.member else {
            panic!()
        };
        key.to_string()
    }
}

fn integer(e: &Expr) -> u32 {
    let Expr::Lit(l) = e else {
        panic!("expected a literal")
    };
    let Lit::Int(n) = &l.lit else {
        panic!("expected an integer")
    };
    n.base10_parse().unwrap()
}

pub fn print(root: &Path, node: &Node, funcs: &Map<Function>, locals: &Locals) {
    primitives(root);
    let connectors = Connectors::load(root);
    let ctor = &funcs[&format!("{}::new_for_validation", node.owner)];
    let vars = Locals::from_constructor(&ctor.body);
    let (version, args) = call(&field(&field(last(&ctor.body), "tx"), "version"));
    assert_eq!(version, ["bitcoin", "transaction", "Version"]);
    let version = integer(&args[0]);

    let values = ctor.wires(&vars, false).into_iter().map(|wire| {
        let Expr::MethodCall(m) = &vars[&name(&wire)] else {
            panic!("unsupported input primitive")
        };
        assert_eq!(m.method, "generate_taproot_leaf_tx_in");
        let leaf = integer(&vars[&name(&m.args[0])]);
        let connector = name(&m.receiver);
        let pos = ctor.params.iter().position(|p| *p == connector).unwrap();
        let Expr::MethodCall(source) = &locals.lets[&name(&node.arguments[pos])] else {
            panic!("expected a connector accessor")
        };
        assert_eq!(name(&source.receiver), "params");
        assert!(source.args.is_empty());
        let (kind, actual) =
            connectors.constructed("BitvmGcGraphParameters", &source.method.to_string());
        let (input, input_args) = connectors.leaf(&kind, "generate_taproot_leaf_tx_in", leaf);
        let (script, script_args) = connectors.leaf(&kind, "generate_taproot_leaf_script", leaf);
        assert_eq!(name(&input_args[0]), "input");
        match (input.as_str(), script.as_str()) {
            ("generate_default_tx_in", "generate_pay_to_pubkey_taproot_script") => {
                u32::MAX.to_string()
            }
            // The CSV operand and the input sequence use the same stored delay.
            ("generate_timelock_tx_in", "generate_timelock_taproot_script") => {
                let key = connectors.config(&kind, &input_args[1], &actual);
                assert_eq!(key, connectors.config(&kind, &script_args[1], &actual));
                format!("c.{key}.val")
            }
            pair => panic!("review the input and script primitives {pair:?}"),
        }
    });
    let values = values.collect::<Vec<_>>().join(", ");
    println!("-- Generated by Projects/BitVMNode/BitvmGc/Take1/check.py.");
    println!("import Projects.BitVMNode.BitvmGc.Timelocks.Generated\n");
    println!("namespace BitVM.Take1\n");
    println!("def version : Nat := {version}\n");
    println!("/-- Raw nSequence values in the order of the transaction inputs. -/");
    println!("def nSequence (c : BitVM.Timelocks.TimelockConfig) : List Nat :=\n  [{values}]\n");
    println!("end BitVM.Take1");
}
