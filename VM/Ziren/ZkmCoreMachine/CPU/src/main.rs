//! Project the opcode at the instruction frame call, using the executor discriminants.
use std::{collections::BTreeMap, fs, path::PathBuf};
use syn::{visit::Visit, BinOp, Expr, ExprBinary, ExprCall, Item, Lit, Member};

type Codes = BTreeMap<String, u64>;

fn read(expr: &Expr, codes: &Codes) -> String {
    match expr {
        Expr::Binary(ExprBinary {
            left, op, right, ..
        }) => {
            let operator = match op {
                BinOp::Add(_) => "+",
                BinOp::Mul(_) => "*",
                _ => panic!("unsupported operator"),
            };
            format!("({} {operator} {})", read(left, codes), read(right, codes))
        }
        Expr::Field(field) => {
            assert!(matches!(&*field.base, Expr::Path(x) if x.path.is_ident("local")));
            // Field numbers follow the Jump top-module labels in the hash-pinned AIR.
            let Member::Named(name) = &field.member else {
                panic!("unnamed selector")
            };
            match name.to_string().as_str() {
                "is_jump" => "w.v46",
                "is_jumpi" => "w.v47",
                "is_jumpdirect" => "w.v48",
                _ => panic!("unknown selector"),
            }
            .into()
        }
        Expr::MethodCall(call) => {
            assert!(call.method == "as_field" && call.args.is_empty());
            let Expr::Path(path) = &*call.receiver else {
                panic!("expected Opcode")
            };
            assert_eq!(path.path.segments.len(), 2);
            assert_eq!(path.path.segments[0].ident, "Opcode");
            codes[&path.path.segments[1].ident.to_string()].to_string()
        }
        _ => panic!("unsupported opcode expression"),
    }
}

struct Frame<'a> {
    codes: &'a Codes,
    values: Vec<String>,
}
impl<'ast> Visit<'ast> for Frame<'_> {
    fn visit_expr_call(&mut self, call: &'ast ExprCall) {
        if let Expr::Path(p) = &*call.func {
            if p.path.segments.last().unwrap().ident == "eval_instruction_frame" {
                assert_eq!(call.args.len(), 9);
                self.values.push(read(&call.args[2], self.codes));
            }
        }
        syn::visit::visit_expr_call(self, call)
    }
}

fn main() {
    let root =
        PathBuf::from(std::env::args_os().nth(1).expect("Ziren directory")).join("crates/core");
    let parse =
        |name: &str| syn::parse_file(&fs::read_to_string(root.join(name)).unwrap()).unwrap();
    let mut codes = Codes::new();
    for item in parse("executor/src/opcode.rs").items {
        if let Item::Enum(op) = item {
            if op.ident != "Opcode" {
                continue;
            }
            for v in op.variants {
                if let Some((_, Expr::Lit(expr))) = v.discriminant {
                    if let Lit::Int(x) = expr.lit {
                        assert!(codes
                            .insert(v.ident.to_string(), x.base10_parse().unwrap())
                            .is_none());
                    }
                }
            }
        }
    }
    let mut frame = Frame {
        codes: &codes,
        values: vec![],
    };
    frame.visit_file(&parse("machine/src/control_flow/jump/air.rs"));
    let [value] = frame.values.as_slice() else {
        panic!("expected one frame call")
    };
    println!("-- Generated from JumpChip::eval and Opcode.\nimport ZirenDet.Chips.Jump");
    println!("namespace ZirenDet.CPU\ndef opcode (w : Chips.Jump.top.W) : F := {value}\nend ZirenDet.CPU");
}
