//! Project the frame opcode, the byte sends and the limb weights of the ALU chips.
//! Selector columns are resolved through the labels of the generated AIR.
use std::{collections::BTreeMap, fs, path::PathBuf};
use syn::{
    parse_quote as p, visit::Visit, BinOp, Block, Expr, ExprCall, ExprMethodCall, File, ImplItem,
    Item, Lit, Member, Stmt,
};

type Map = BTreeMap<String, String>;

fn parse(root: &std::path::Path, name: &str) -> File {
    syn::parse_file(&fs::read_to_string(root.join(name)).unwrap()).unwrap()
}

fn codes(file: &File, name: &str) -> Map {
    let mut out = Map::new();
    for item in &file.items {
        let Item::Enum(e) = item else { continue };
        if e.ident != name {
            continue;
        }
        for v in &e.variants {
            let Some((_, Expr::Lit(x))) = &v.discriminant else {
                panic!("implicit discriminant")
            };
            let Lit::Int(x) = &x.lit else { panic!() };
            let value = x.base10_parse::<u64>().unwrap().to_string();
            assert!(out.insert(v.ident.to_string(), value).is_none());
        }
    }
    assert!(!out.is_empty(), "missing {name}");
    out
}

fn method(file: &File, name: &str) -> Block {
    let mut found = file.items.iter().filter_map(|i| match i {
        Item::Impl(i) => i.items.iter().find_map(|m| match m {
            ImplItem::Fn(f) if f.sig.ident == name => Some(f.block.clone()),
            _ => None,
        }),
        _ => None,
    });
    let block = found.next().unwrap();
    assert!(found.next().is_none(), "ambiguous {name}");
    block
}

fn binding(block: &Block, name: &str) -> Expr {
    let mut found = block.stmts.iter().filter_map(|s| match s {
        Stmt::Local(l) if matches!(&l.pat, syn::Pat::Ident(i) if i.ident == name) => {
            Some((*l.init.as_ref().unwrap().expr).clone())
        }
        _ => None,
    });
    let value = found.next().unwrap();
    assert!(found.next().is_none(), "ambiguous {name}");
    value
}

/// `Kind::NAME.as_field()` evaluates to the enum discriminant.
fn code(expr: &Expr, kind: &str, codes: &Map) -> String {
    let Expr::MethodCall(call) = expr else {
        panic!("expected {kind}")
    };
    assert!(call.method == "as_field" && call.args.is_empty());
    let Expr::Path(path) = &*call.receiver else {
        panic!("expected {kind}")
    };
    assert!(path.path.segments.len() == 2 && path.path.segments[0].ident == kind);
    codes[&path.path.segments[1].ident.to_string()].clone()
}

fn local(expr: &Expr) -> Option<String> {
    let Expr::Field(f) = expr else { return None };
    let (Expr::Path(x), Member::Named(name)) = (&*f.base, &f.member) else {
        return None;
    };
    x.path.is_ident("local").then(|| name.to_string())
}

fn opcode(expr: &Expr, codes: &Map, columns: &Map) -> String {
    match expr {
        Expr::Binary(b) => {
            let (operator, right) = match b.op {
                BinOp::Add(_) => ("+", opcode(&b.right, codes, columns)),
                BinOp::Mul(_) => ("*", code(&b.right, "Opcode", codes)),
                _ => panic!("unsupported operator"),
            };
            format!("({} {operator} {right})", opcode(&b.left, codes, columns))
        }
        _ => columns[&local(expr).expect("expected a selector")].clone(),
    }
}

#[derive(Default)]
struct Calls {
    frames: Vec<ExprCall>,
    sends: Vec<ExprMethodCall>,
}
impl<'ast> Visit<'ast> for Calls {
    fn visit_expr_call(&mut self, call: &'ast ExprCall) {
        if matches!(&*call.func, Expr::Path(p) if p.path.is_ident("eval_r_type_frame")) {
            self.frames.push(call.clone());
        }
        syn::visit::visit_expr_call(self, call)
    }
    fn visit_expr_method_call(&mut self, call: &'ast ExprMethodCall) {
        if ["send_byte", "send_byte_pair", "slice_range_check_u8"]
            .iter()
            .any(|m| call.method == m)
        {
            self.sends.push(call.clone());
        }
        syn::visit::visit_expr_method_call(self, call)
    }
}

fn calls(block: &Block) -> Calls {
    let mut calls = Calls::default();
    calls.visit_block(block);
    assert_eq!(calls.frames.len(), 1);
    assert_eq!(calls.frames[0].args.len(), 9);
    assert_eq!(calls.frames[0].args[1], p!(&local.frame));
    calls
}

/// Selector labels in the generated `top` module, for example `is_xor_4` at `v4`.
fn columns(air: &str, chip: &str) -> Map {
    let start = air
        .find(&format!("namespace ZirenDet.Chips.{chip}\n"))
        .unwrap();
    let body = &air[start..];
    let body = &body[body.find("\nnamespace top\n").unwrap()..];
    let body = &body[..body.find("def constraints_0").unwrap()];
    let lines: Vec<_> = body.lines().map(str::trim).collect();
    let mut out = Map::new();
    for pair in lines.windows(2) {
        let Some(label) = pair[0]
            .strip_prefix("/-- `")
            .and_then(|s| s.strip_suffix("` -/"))
        else {
            continue;
        };
        let (name, index) = label.rsplit_once('_').unwrap();
        if name.starts_with("is_") {
            assert_eq!(pair[1], format!("v{index} : F"));
            out.insert(name.into(), format!("w.v{index}"));
        }
    }
    out
}

fn main() {
    let args: Vec<PathBuf> = std::env::args_os().skip(1).map(Into::into).collect();
    let [repo, air] = args.as_slice() else {
        panic!("expected the Ziren directory and the generated AIR")
    };
    let root = repo.join("crates");
    let air = fs::read_to_string(air).unwrap();
    let source = parse(&root, "core/executor/src/opcode.rs");
    let (ops, bytes) = (codes(&source, "Opcode"), codes(&source, "ByteOpcode"));
    println!("-- Generated from pinned Ziren Rust syntax by Alu/check.py.");
    println!("import ZirenDet.Chips.AluAIR\n\nnamespace ZirenDet.Bridge.Alu\n");
    let chip = |name: &str| {
        method(
            &parse(&root, &format!("core/machine/src/alu/{name}/mod.rs")),
            "eval",
        )
    };

    let bitwise = chip("bitwise");
    let frame = &calls(&bitwise).frames[0];
    println!(
        "def bitwiseOpcode (w : Chips.Bitwise.top.W) : F :=\n  {}\n",
        opcode(&frame.args[2], &ops, &columns(&air, "Bitwise"))
    );
    // The byte opcode weights and the send itself are projected by Lookup/src/senders.rs.

    let lt = chip("lt");
    let found = calls(&lt);
    println!(
        "def ltOpcode (w : Chips.Lt.top.W) : F :=\n  {}\n",
        opcode(&found.frames[0].args[2], &ops, &columns(&air, "Lt"))
    );
    assert_eq!(binding(&lt, "op_b"), p!(local.frame.op_b_val()));
    assert_eq!(binding(&lt, "op_c"), p!(local.frame.op_c_val()));
    assert_eq!(binding(&lt, "is_real"), p!(local.is_slt + local.is_sltu));
    let pair: Stmt = p!(let (b_comp_byte, c_comp_byte) = (local.comparison_bytes[0], local.comparison_bytes[1]););
    assert!(lt.stmts.contains(&pair));
    let mut names = Vec::new();
    let messages: Vec<_> = found
        .sends
        .iter()
        .map(|call| {
            assert!(call.method == "send_byte" && call.args.len() == 5);
            assert_eq!(*call.receiver, p!(builder));
            assert_eq!(call.args[4], p!(is_real.clone()));
            let mut value = |e: &Expr| {
                let name = if *e == p!(AB::F::from_u8(0x7f)) {
                    return "127".to_string();
                } else if *e == p!(op_b[3]) {
                    "op_b_3".into()
                } else if *e == p!(op_c[3]) {
                    "op_c_3".into()
                } else if let Expr::Path(x) = e {
                    x.path.get_ident().unwrap().to_string()
                } else {
                    local(e).unwrap()
                };
                if !names.contains(&name) {
                    names.push(name.clone());
                }
                name
            };
            format!(
                "⟨{}, {}, 0, {}, {}⟩",
                code(&call.args[0], "ByteOpcode", &bytes),
                value(&call.args[1]),
                value(&call.args[2]),
                value(&call.args[3])
            )
        })
        .collect();
    println!(
        "/-- Byte sends of a real comparison row. -/\ndef ltSends ({} : Nat) : List Ziren.Lookup.Message :=\n  [{}]\n",
        names.join(" "),
        messages.join(", ")
    );

    let sll = chip("sll");
    let found = calls(&sll);
    println!(
        "def sllOpcode (is_real : F) : F := {}\n",
        opcode(
            &found.frames[0].args[2],
            &ops,
            &Map::from([("is_real".into(), "is_real".into())])
        )
    );
    let mut slices = Vec::new();
    for call in &found.sends {
        assert_eq!(call.method, "slice_range_check_u8");
        assert_eq!(*call.receiver, p!(builder));
        assert_eq!(call.args[1], p!(local.is_real));
        let Expr::Reference(r) = &call.args[0] else {
            panic!()
        };
        slices.push(local(&r.expr).unwrap());
    }
    println!(
        "/-- Range sends of a real shift row. -/\ndef sllSends ({} : Vector Nat 4) : List Ziren.Lookup.Message :=\n  {}\n",
        slices.join(" "),
        slices.iter().map(|s| format!("Ziren.Lookup.wordMessages {s}")).collect::<Vec<_>>().join(" ++ ")
    );

    let word = parse(&root, "pcs/src/word.rs");
    let reduce = method(&word, "reduce");
    assert_eq!(
        reduce.stmts.last().unwrap(),
        &Stmt::Expr(
            p!(self
                .0
                .iter()
                .enumerate()
                .map(|(i, x)| base[i].clone() * *x)
                .sum()),
            None
        )
    );
    let Expr::MethodCall(base) = binding(&reduce, "base") else {
        panic!()
    };
    assert_eq!(base.args[0], p!(AB::Expr::from_u32));
    let Expr::Array(weights) = &*base.receiver else {
        panic!()
    };
    let weights: Vec<_> = weights
        .elems
        .iter()
        .map(|e| {
            let int = |e: &Expr| {
                let Expr::Lit(l) = e else { panic!() };
                let Lit::Int(x) = &l.lit else { panic!() };
                x.base10_parse::<u64>().unwrap()
            };
            match e {
                Expr::Binary(b) if matches!(b.op, BinOp::Shl(_)) => int(&b.left) << int(&b.right),
                _ => int(e),
            }
            .to_string()
        })
        .collect();
    println!(
        "/-- Weights of `Word::reduce`, first limb first. -/\ndef weights : List Nat := [{}]\n",
        weights.join(", ")
    );
    println!("end ZirenDet.Bridge.Alu");
}
