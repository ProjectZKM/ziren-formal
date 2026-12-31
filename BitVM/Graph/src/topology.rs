//! Follow output accessors through output_topology's const functions.
use super::*;
use syn::{BinOp, ExprMethodCall, Lit};

#[derive(Default)]
pub struct Topology {
    constants: Map<Expr>,
    functions: Map<Function>,
}

impl Topology {
    pub fn load(root: &Path) -> Self {
        let mut topo = Self::default();
        for item in parse(root, "base.rs").items {
            let Item::Mod(m) = item else { continue };
            if m.ident != "output_topology" {
                continue;
            }
            for part in m.content.unwrap().1 {
                let Item::Mod(module) = part else {
                    panic!("unknown topology declaration")
                };
                for entry in module.content.unwrap().1 {
                    let owner = &module.ident;
                    match entry {
                        Item::Const(c) => {
                            topo.constants
                                .insert(format!("{owner}::{}", c.ident), *c.expr);
                        }
                        Item::Fn(f) => {
                            let key = format!("{owner}::{}", f.sig.ident);
                            topo.functions.insert(key, Function::new(&f.sig, *f.block));
                        }
                        _ => panic!("unsupported topology item"),
                    }
                }
            }
        }
        topo
    }

    fn eval(&self, expr: &Expr, module: &str, env: &Map<String>) -> String {
        match expr {
            Expr::Lit(l) => {
                let Lit::Int(n) = &l.lit else {
                    panic!("non-integer outpoint")
                };
                n.base10_digits().into()
            }
            Expr::Path(_) => {
                let id = name(expr);
                if let Some(s) = env.get(&id) {
                    return s.clone();
                }
                self.eval(&self.constants[&format!("{module}::{id}")], module, env)
            }
            Expr::Call(c) => {
                let p = path(&c.func);
                let (owner, func) = match p.as_slice() {
                    [f] => (module, f),
                    [root, owner, f] if root == "output_topology" => (owner.as_str(), f),
                    _ => panic!("unexpected topology call"),
                };
                let f = &self.functions[&format!("{owner}::{func}")];
                assert_eq!(f.params.len(), c.args.len());
                let values = c.args.iter().map(|e| self.eval(e, module, env));
                let scope = f.params.iter().cloned().zip(values).collect();
                self.eval(last(&f.body), owner, &scope)
            }
            Expr::Binary(b) => {
                let op = match b.op {
                    BinOp::Add(_) => "+",
                    BinOp::Mul(_) => "*",
                    _ => panic!("unsupported outpoint arithmetic"),
                };
                let a = self.eval(&b.left, module, env);
                let b = self.eval(&b.right, module, env);
                format!("({a} {op} {b})")
            }
            _ => panic!("unsupported output index"),
        }
    }

    pub fn slot(&self, getter: &Function, receiver: &ExprMethodCall) -> String {
        let Expr::Call(c) = last(&getter.body) else {
            panic!("missing tx_output_input")
        };
        assert_eq!(path(&c.func), ["tx_output_input"]);
        let Expr::Field(tx) = value(&c.args[0]) else {
            panic!("missing parent transaction")
        };
        assert_eq!(name(&tx.base), "self");
        assert!(matches!(&tx.member,syn::Member::Named(id) if id=="tx"));

        let mut env = Map::new();
        assert_eq!(getter.params.len(), receiver.args.len());
        for (param, arg) in getter.params.iter().zip(&receiver.args) {
            assert_eq!(name(arg), "i");
            env.insert(param.clone(), "i.val".into());
        }
        // The two symbolic counts are the lengths recovered by the accessors
        // from the parent transactions. The graph assumes consistent counts.
        for (local, init) in Locals::from_constructor(&getter.body) {
            let Expr::Call(count) = init else {
                panic!("unsupported accessor local")
            };
            let p = path(&count.func);
            assert!(matches!(p.as_slice(),[a,b,c] if a=="output_topology" &&
                ((b=="operator_assert" && c=="verifier_num") ||
                 (b=="watchtower_challenge_init" && c=="watchtower_num"))));
            let Expr::MethodCall(len) = &count.args[0] else {
                panic!()
            };
            assert_eq!(len.method, "len");
            let Expr::Field(out) = &*len.receiver else {
                panic!()
            };
            assert!(matches!(&out.member,syn::Member::Named(id) if id=="output"));
            env.insert(local, p[2].clone());
        }
        self.eval(&c.args[1], "", &env)
    }
}

#[cfg(test)]
impl Topology {
    pub fn set_constant(&mut self, key: &str, value: Expr) {
        *self.constants.get_mut(key).unwrap() = value;
    }
}
