//! Extract byte and range table values, local bus tuples and selected senders.
mod senders;
use std::{collections::BTreeMap, env, fs, path::Path};
use syn::{
    parse::Parser, parse_quote as p, punctuated::Punctuated, Block, Expr, Item, Pat, Stmt, Token,
};

type Map = BTreeMap<String, String>;

fn read(root: &Path, file: &str) -> Vec<Item> {
    syn::parse_file(&fs::read_to_string(root.join(file)).unwrap())
        .unwrap()
        .items
}

fn method(items: &[Item], name: &str) -> Block {
    let mut found = Vec::new();
    for i in items {
        match i {
            Item::Fn(f) if f.sig.ident == name => found.push((*f.block).clone()),
            Item::Impl(i) => {
                for m in &i.items {
                    if let syn::ImplItem::Fn(f) = m {
                        if f.sig.ident == name {
                            found.push(f.block.clone())
                        }
                    }
                }
            }
            Item::Trait(i) => {
                for m in &i.items {
                    if let syn::TraitItem::Fn(f) = m {
                        if f.sig.ident == name {
                            found.push(f.default.clone().unwrap())
                        }
                    }
                }
            }
            _ => (),
        }
    }
    assert_eq!(found.len(), 1, "method {name}");
    found.pop().unwrap()
}
fn num(expr: &Expr) -> usize {
    let Expr::Lit(l) = expr else {
        panic!("{expr:?}")
    };
    let syn::Lit::Int(v) = &l.lit else { panic!() };
    v.base10_parse().unwrap()
}
fn constant<'a>(items: &'a [Item], name: &str) -> &'a Expr {
    items
        .iter()
        .find_map(|i| match i {
            Item::Const(k) if k.ident == name => Some(&*k.expr),
            _ => None,
        })
        .unwrap()
}
fn binding<'a>(b: &'a Block, name: &str) -> &'a Expr {
    b.stmts
        .iter()
        .find_map(|s| match s {
            Stmt::Local(l) if matches!(&l.pat,Pat::Ident(i) if i.ident==name) => {
                Some(&*l.init.as_ref().unwrap().expr)
            }
            _ => None,
        })
        .unwrap()
}
fn last(block: &Block) -> &Expr {
    let Some(Stmt::Expr(e, _)) = block.stmts.last() else {
        panic!()
    };
    e
}
fn loops(b: &Block) -> &syn::ExprForLoop {
    let mut it = b.stmts.iter().filter_map(|s| match s {
        Stmt::Expr(Expr::ForLoop(l), _) => Some(l),
        _ => None,
    });
    let l = it.next().unwrap();
    assert!(it.next().is_none());
    l
}
fn name(e: &Expr) -> String {
    let Expr::Path(s) = e else { panic!() };
    s.path.segments.last().unwrap().ident.to_string()
}
fn vector(e: &Expr) -> Vec<Expr> {
    let Expr::Macro(m) = e else { panic!() };
    assert!(m.mac.path.is_ident("vec"));
    Punctuated::<Expr, Token![,]>::parse_terminated
        .parse2(m.mac.tokens.clone())
        .unwrap()
        .into_iter()
        .collect()
}
fn arms(e: &Expr) -> BTreeMap<String, &Expr> {
    let Expr::Match(m) = e else {
        panic!("expected opcode match")
    };
    assert_eq!(*m.expr, p!(opcode));
    m.arms
        .iter()
        .map(|a| {
            let Pat::Path(path) = &a.pat else { panic!() };
            assert!(a.guard.is_none() && path.path.segments[0].ident == "ByteOpcode");
            (
                path.path.segments.last().unwrap().ident.to_string(),
                &*a.body,
            )
        })
        .collect()
}

// Bitwise operators are evaluated on BitVec 8. Widening casts, the complete
// u16 concatenation and row arithmetic are evaluated over Nat.
fn expr(e: &Expr, vars: &Map) -> String {
    use syn::BinOp::*;
    match e {
        Expr::Lit(_) => num(e).to_string(),
        Expr::Path(_) => vars
            .get(&name(e))
            .unwrap_or_else(|| panic!("unbound {}", name(e)))
            .clone(),
        Expr::Paren(p) => expr(&p.expr, vars),
        Expr::Field(f) if *f.base == p!(lookup) => {
            let syn::Member::Named(n) = &f.member else {
                panic!()
            };
            vars[&n.to_string()].clone()
        }
        Expr::Cast(c) if *c.ty == p!(u32) || *c.ty == p!(u16) => {
            format!("{}.toNat", expr(&c.expr, vars))
        }
        Expr::Unary(u) if matches!(u.op, syn::UnOp::Not(_)) => {
            format!("(~~~{})", expr(&u.expr, vars))
        }
        Expr::Binary(b) => {
            let op = match b.op {
                BitAnd(_) => "&&&",
                BitOr(_) => "|||",
                BitXor(_) => "^^^",
                Shl(_) => "<<<",
                Shr(_) => ">>>",
                Lt(_) => "<",
                Ne(_) => "≠",
                Add(_) => "+",
                Sub(_) => "-",
                _ => panic!("unsupported operation"),
            };
            format!("({} {op} {})", expr(&b.left, vars), expr(&b.right, vars))
        }
        Expr::Tuple(t) => format!(
            "({})",
            t.elems
                .iter()
                .map(|x| expr(x, vars))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Expr::If(i) => format!(
            "(if {} then {} else {})",
            expr(&i.cond, vars),
            block(&i.then_branch, vars),
            expr(&i.else_branch.as_ref().unwrap().1, vars)
        ),
        Expr::Block(b) => block(&b.block, vars),
        _ => panic!("unsupported byte expression {e:?}"),
    }
}
fn block(b: &Block, vars: &Map) -> String {
    let mut vars = vars.clone();
    for stmt in &b.stmts[..b.stmts.len() - 1] {
        let Stmt::Local(l) = stmt else { panic!() };
        let Pat::Ident(id) = &l.pat else { panic!() };
        let rhs = expr(&l.init.as_ref().unwrap().expr, &vars);
        vars.insert(id.ident.to_string(), rhs);
    }
    expr(last(b), &vars)
}
fn put(out: &mut Map, e: &Expr, vars: &Map) {
    let Expr::Assign(a) = e else { panic!() };
    let Expr::Field(f) = &*a.left else { panic!() };
    let syn::Member::Named(n) = &f.member else {
        panic!()
    };
    assert_eq!(*f.base, p!(col));
    let Expr::Call(c) = &*a.right else { panic!() };
    let arg = expr(&c.args[0], vars);
    let val = match name(&c.func).as_str() {
        "from_u8" => format!("{arg}.toNat"),
        "from_u32" => arg,
        "from_bool" => format!("(if {arg} then 1 else 0)"),
        _ => panic!(),
    };
    assert!(out.insert(n.to_string(), val).is_none());
}
fn byte_table(root: &Path, machine: &Path) -> Map {
    let mut tags = Map::new();
    for i in read(root, "core/executor/src/opcode.rs") {
        if let Item::Enum(e) = i {
            if e.ident == "ByteOpcode" {
                for v in e.variants {
                    tags.insert(
                        v.ident.to_string(),
                        num(&v.discriminant.unwrap().1).to_string(),
                    );
                }
            }
        }
    }
    let events = read(root, "core/executor/src/events/byte.rs");
    assert_eq!(method(&events, "as_field"), p!({ F::from_u8(self as u8) }));
    let ops: Vec<_> = vector(binding(&method(&events, "all"), "opcodes"))
        .iter()
        .map(name)
        .collect();
    let table = read(machine, "bytes/mod.rs");
    let trace = method(&table, "trace");
    let byte_loop = loops(&trace);
    assert_eq!(
        *byte_loop.expr,
        p!((0..=u8::MAX).cartesian_product(0..=u8::MAX).enumerate())
    );
    assert_eq!(byte_loop.pat.as_ref(), &p!((row_index, (b, c))));
    assert_eq!(*binding(&trace, "opcodes"), p!(ByteOpcode::all()));
    let mut cols = Map::new();
    let vars = Map::from([("b".into(), "b".into()), ("c".into(), "c".into())]);
    for stmt in &byte_loop.body.stmts {
        if let Stmt::Expr(e @ Expr::Assign(_), _) = stmt {
            put(&mut cols, e, &vars)
        }
    }
    let [Stmt::Local(b), Stmt::Local(c), Stmt::Local(col), ..] = byte_loop.body.stmts.as_slice()
    else {
        panic!()
    };
    assert_eq!(*b.init.as_ref().unwrap().expr, p!(b as u8));
    assert_eq!(*c.init.as_ref().unwrap().expr, p!(c as u8));
    assert_eq!(
        *col.init.as_ref().unwrap().expr,
        p!(initial_trace.row_mut(row_index).borrow_mut())
    );
    let op_loop = loops(&byte_loop.body);
    assert_eq!(*op_loop.expr, p!(opcodes.iter()));
    let cases = arms(last(&op_loop.body));
    let helper = method(&read(machine, "bytes/utils.rs"), "shr_carry");
    let carry = block(
        &helper,
        &Map::from([
            ("input".into(), "b".into()),
            ("rotation".into(), "c".into()),
        ]),
    );
    println!("def shrCarry (b c : BitVec 8) : BitVec 8 × BitVec 8 :=\n  {carry}\n");
    let carry = "(shrCarry b c)";
    for op in &ops {
        let Expr::Block(b) = cases[op] else {
            assert!(matches!(cases[op], Expr::Call(_)));
            continue;
        };
        let mut env = vars.clone();
        for s in &b.block.stmts {
            match s {
                Stmt::Local(l) => {
                    let rhs = &*l.init.as_ref().unwrap().expr;
                    match &l.pat {
                        Pat::Ident(n) => {
                            env.insert(n.ident.to_string(), expr(rhs, &env));
                        }
                        Pat::Tuple(t) => {
                            assert_eq!(*rhs, p!(shr_carry(b, c)));
                            for (i, k) in t.elems.iter().enumerate() {
                                let Pat::Ident(n) = k else { panic!() };
                                env.insert(n.ident.to_string(), format!("{carry}.{}", i + 1));
                            }
                        }
                        _ => panic!(),
                    }
                }
                Stmt::Expr(e @ Expr::Assign(_), _) => put(&mut cols, e, &env),
                Stmt::Expr(Expr::Call(_), None) => (),
                _ => panic!(),
            }
        }
    }
    let air = method(&read(machine, "bytes/air.rs"), "eval");
    let dispatch = loops(&air);
    assert_eq!(*dispatch.expr, p!(ByteOpcode::all()));
    assert_eq!(
        *binding(&dispatch.body, "field_op"),
        p!(opcode.as_field::<AB::F>())
    );
    assert_eq!(
        *binding(&dispatch.body, "mult"),
        p!(local_mult.multiplicities[opcode as usize])
    );
    let recv = arms(last(&dispatch.body));
    let height = read(machine, "bytes/trace.rs");
    assert_eq!(*constant(&height, "NUM_ROWS"), p!(1 << 16));
    let bt = method(&height, "generate_trace");
    let l = loops(&bt);
    assert_eq!(*l.expr, p!(input.byte_lookups.iter()));
    assert_eq!(*l.pat, p!((lookup, mult)));
    let [.., Stmt::Local(mults), _] = l.body.stmts.as_slice() else {
        panic!()
    };
    assert_eq!(
        *mults.init.as_ref().unwrap().expr,
        p!(trace.row_mut(row).borrow_mut())
    );
    assert_eq!(
        l.body.stmts[0],
        p!(if lookup.opcode == ByteOpcode::Range {
            continue;
        })
    );
    assert_eq!(*binding(&l.body, "index"), p!(lookup.opcode as usize));
    let Expr::If(row) = binding(&l.body, "row") else {
        panic!()
    };
    assert_eq!(*row.cond, p!(lookup.opcode != ByteOpcode::U16Range));
    let Expr::Block(other) = &*row.else_branch.as_ref().unwrap().1 else {
        panic!()
    };
    assert_eq!(*last(&other.block), p!(lookup.a1 as usize));
    let Expr::Cast(index) = last(&row.then_branch) else {
        panic!()
    };
    assert_eq!(*index.ty, p!(usize));
    assert_eq!(
        *last(&l.body),
        p!(cols.multiplicities[index] += F::from_usize(*mult))
    );
    let row = expr(&index.expr, &vars);
    println!("def byteIndex (b c : BitVec 8) : Nat := {row}\n");
    assert_eq!(ops.len(), num(constant(&table, "NUM_BYTE_OPS")));
    println!("inductive ByteOp where\n  | {}\n", ops.join(" | "));
    println!("def byte (b c : BitVec 8) : ByteOp → Message");
    for op in &ops {
        let mut call = recv[op];
        if let Expr::Block(b) = call {
            call = last(&b.block)
        }
        let Expr::MethodCall(m) = call else { panic!() };
        assert_eq!(*m.receiver, p!(builder));
        assert_eq!(m.args[0], p!(field_op));
        assert_eq!(m.args.last().unwrap(), &p!(mult));
        let mut args = vec![tags[op].clone()];
        for e in m.args.iter().skip(1).take(m.args.len() - 2) {
            args.push(if *e == p!(AB::F::ZERO) {
                "0".into()
            } else {
                let Expr::Field(f) = e else { panic!() };
                let syn::Member::Named(n) = &f.member else {
                    panic!()
                };
                assert_eq!(*f.base, p!(local));
                cols[&n.to_string()].clone()
            });
        }
        if m.method == "receive_byte" {
            args.insert(2, "0".into())
        } else {
            assert_eq!(m.method, "receive_byte_pair")
        }
        assert_eq!(args.len(), 5);
        println!("  | .{op} => ⟨{}⟩", args.join(", "));
    }
    tags
}

fn main() {
    let root = std::path::PathBuf::from(env::args_os().nth(1).unwrap()).join("crates");
    let machine = root.join("core/machine/src");
    println!("-- Generated from pinned Ziren Rust syntax by Lookup/check.py.\nimport Projects.Ziren.ZkmCoreMachine.Lookup.Domain\n\nnamespace Ziren.Lookup\n");
    let tags = byte_table(&root, &machine);
    senders::extract(&root, &machine, &tags);
    println!("\nend Ziren.Lookup");
}
