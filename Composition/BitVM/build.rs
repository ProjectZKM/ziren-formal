//! Isolate the node and client declarations at their real Rust type boundaries.
use proc_macro2::TokenStream;
use quote::quote;
use std::{env, fs, path::Path};
use syn::{parse_quote as p, Expr, Item, Stmt, Type};

fn read(root: &Path, file: &str) -> Vec<Item> {
    let path = root.join(file);
    println!("cargo:rerun-if-changed={}", path.display());
    syn::parse_file(&fs::read_to_string(path).unwrap())
        .unwrap()
        .items
}

fn main() {
    println!("cargo:rerun-if-env-changed=BITVM_NODE");
    let src = env::var("BITVM_NODE").expect("run Composition/BitVM/check.py");
    let root = Path::new(&src);
    let output = env::var("OUT_DIR").unwrap();
    let out = Path::new(&output);
    let module = root.join("crates/client/src/goat_chain");
    let mut declarations = TokenStream::new();
    let mut fields = Vec::new();
    let mut origin = TokenStream::new();
    for i in read(&module, "chain_adaptor.rs") {
        let Item::Struct(s) = i else { continue };
        if s.ident == "GraphData" {
            origin.extend(quote!(#s));
        }
        if matches!(
            s.ident.to_string().as_str(),
            "GraphData" | "BitcoinTx" | "BitcoinTxProof"
        ) {
            declarations.extend(quote!(#s));
        }
    }
    for i in read(&module, "mod.rs") {
        if let Item::Fn(f) = i {
            if f.sig.ident == "tx_reconstruct" {
                let [Stmt::Expr(Expr::Struct(tx), None)] = f.block.stmts.as_slice() else {
                    panic!()
                };
                assert_eq!(tx.fields.len(), 4);
                for (key, rhs) in [
                    (p!(version), p!(tx.version.0 as u32)),
                    (p!(lock_time), p!(tx.lock_time.to_consensus_u32())),
                    (
                        p!(input_vector),
                        p!(bitcoin::consensus::serialize(&tx.input)),
                    ),
                    (
                        p!(output_vector),
                        p!(bitcoin::consensus::serialize(&tx.output)),
                    ),
                ] {
                    assert!(tx.fields.iter().any(|f| f.member == key && f.expr == rhs));
                }
                declarations.extend(quote!(#f));
            }
        }
    }
    let mut abi = None;
    for i in read(&module, "goat_adaptor.rs") {
        match i {
            Item::Macro(m) if m.mac.path.is_ident("sol") => {
                let Ok(syn_solidity::Item::Contract(mut c)) =
                    m.mac.parse_body::<syn_solidity::Item>()
                else {
                    continue;
                };
                if c.name != "IGateway" {
                    continue;
                }
                c.attrs.clear();
                c.body.retain(|item| match item {
                    syn_solidity::Item::Struct(s) => matches!(
                        s.name.to_string().as_str(),
                        "GraphData" | "BitcoinTx" | "BitcoinTxProof"
                    ),
                    syn_solidity::Item::Enum(e) => e.name == "DisproveTxType",
                    syn_solidity::Item::Function(f) => f.name.as_ref().is_some_and(|n| {
                        n == "finishWithdrawUnhappyPath"
                            || n == "finishWithdrawHappyPath"
                            || n == "finishWithdrawDisproved"
                            || n == "postPeginData"
                            || n == "proceedWithdraw"
                            || n == "postGraphData"
                    }),
                    _ => false,
                });
                assert_eq!(c.body.len(), 10);
                let declaration: TokenStream = c.to_string().parse().unwrap();
                abi = Some(quote!(alloy_sol_types::sol! { #declaration }));
            }
            Item::Impl(i)
                if [
                    p!(IGateway::GraphData),
                    p!(IGateway::BitcoinTx),
                    p!(IGateway::BitcoinTxProof),
                ]
                .iter()
                .any(|ty: &Type| *ty == *i.self_ty) =>
            {
                if *i.self_ty != p!(IGateway::BitcoinTxProof) {
                    let [syn::ImplItem::Fn(f)] = i.items.as_slice() else {
                        panic!()
                    };
                    let [Stmt::Expr(Expr::Struct(wire), None)] = f.block.stmts.as_slice() else {
                        panic!()
                    };
                    for field in &wire.fields {
                        let syn::Member::Named(key) = &field.member else {
                            panic!()
                        };
                        let rhs = &field.expr;
                        if *i.self_ty == p!(IGateway::BitcoinTx) {
                            let tag = [
                                (
                                    p!(FixedBytes::<4>::from_slice(&value.version.to_le_bytes())),
                                    "versionLE",
                                ),
                                (p!(Bytes::copy_from_slice(&value.input_vector)), "inputs"),
                                (p!(Bytes::copy_from_slice(&value.output_vector)), "outputs"),
                                (p!(FixedBytes::<4>::from(value.lock_time)), "zeroLock"),
                            ]
                            .into_iter()
                            .find(|(expr, _): &(Expr, &str)| expr == rhs)
                            .expect("unknown wire encoding")
                            .1;
                            fields.push(format!("part {key} {tag}"));
                        } else if let Expr::Call(call) = rhs {
                            let Expr::Reference(r) = &call.args[0] else {
                                continue;
                            };
                            let Expr::Field(src) = &*r.expr else { continue };
                            let syn::Member::Named(name) = &src.member else {
                                continue;
                            };
                            if call.args.len() == 1
                                && *call.func == p!(FixedBytes::from_slice)
                                && call.args[0] == p!(&value.#name)
                            {
                                fields.push(format!("field {key} {name}"));
                            }
                        } else if let Expr::MethodCall(collect) = rhs {
                            // The three identifier arrays keep their order and length.
                            let Expr::MethodCall(map) = &*collect.receiver else {
                                panic!()
                            };
                            let Expr::MethodCall(iter) = &*map.receiver else {
                                panic!()
                            };
                            let Expr::Field(src) = &*iter.receiver else {
                                panic!()
                            };
                            let syn::Member::Named(name) = &src.member else {
                                panic!()
                            };
                            assert_eq!(
                                *rhs,
                                p!(value
                                    .#name
                                    .into_iter()
                                    .map(|txid| FixedBytes::from_slice(&txid))
                                    .collect::<Vec<_>>())
                            );
                            fields.push(format!("array {key} {name}"));
                        }
                    }
                }
                declarations.extend(quote!(#i));
            }
            _ => (),
        }
    }
    let abi = abi.expect("missing IGateway in Alloy declarations");
    for i in read(root, "node/src/utils/goat_chain.rs") {
        if let Item::Fn(f) = i {
            if f.sig.ident == "build_graph_data" {
                origin.extend(quote!(#f));
                // Record the actual producer for the txid fields used at this boundary.
                let Some(Stmt::Expr(Expr::Call(ok), _)) = f.block.stmts.last() else {
                    panic!()
                };
                let Expr::Struct(g) = &ok.args[0] else {
                    panic!()
                };
                for field in &g.fields {
                    let syn::Member::Named(key) = &field.member else {
                        panic!()
                    };
                    let Some(Stmt::Local(l)) = f.block.stmts.iter().find(|s| {
                        let Stmt::Local(l) = s else { return false };
                        let pat = match &l.pat {
                            syn::Pat::Type(typed) => &*typed.pat,
                            pat => pat,
                        };
                        matches!(pat,syn::Pat::Ident(id) if field.expr=={
                            let var=&id.ident; p!(#var)
                        })
                    }) else {
                        continue;
                    };
                    let init = &l.init.as_ref().unwrap().expr;
                    let Expr::MethodCall(bytes) = &**init else {
                        continue;
                    };
                    if bytes.method == "collect" {
                        let Expr::MethodCall(map) = &*bytes.receiver else {
                            panic!()
                        };
                        let Expr::MethodCall(iter) = &*map.receiver else {
                            panic!()
                        };
                        let Expr::Field(producer) = &*iter.receiver else {
                            panic!()
                        };
                        let syn::Member::Named(role) = &producer.member else {
                            panic!()
                        };
                        assert_eq!(
                            **init,
                            p!(graph
                                .#role
                                .iter()
                                .map(|tx| tx.finalize().compute_txid().to_byte_array())
                                .collect())
                        );
                        fields.push(format!("row {key} {role}"));
                        continue;
                    }
                    if bytes.method != "to_byte_array" {
                        continue;
                    }
                    let Expr::MethodCall(txid) = &*bytes.receiver else {
                        panic!()
                    };
                    let Expr::MethodCall(finalize) = &*txid.receiver else {
                        panic!()
                    };
                    let Expr::Field(producer) = &*finalize.receiver else {
                        panic!()
                    };
                    let syn::Member::Named(role) = &producer.member else {
                        panic!()
                    };
                    assert_eq!(
                        **init,
                        p!(graph.#role.finalize().compute_txid().to_byte_array())
                    );
                    fields.push(format!("txid {key} {role}"));
                }
                fs::write(out.join("roles.txt"), fields.join("\n")).unwrap();
            }
        }
    }
    for take in ["take1", "take2"] {
        let mut zero = false;
        let mut cloned = false;
        for i in read(root, &format!("crates/goat/src/transactions/{take}.rs")) {
            if let Item::Impl(i) = i {
                for method in i.items {
                    let syn::ImplItem::Fn(f) = method else {
                        continue;
                    };
                    if f.sig.ident == "finalize" {
                        cloned = f.block == p!({ self.tx.clone() });
                    }
                    if f.sig.ident != "new_for_validation" {
                        continue;
                    }
                    let Some(Stmt::Expr(Expr::Call(ok), _)) = f.block.stmts.last() else {
                        panic!()
                    };
                    let Expr::Struct(result) = &ok.args[0] else {
                        panic!()
                    };
                    let tx = result.fields.iter().find(|x| x.member == p!(tx)).unwrap();
                    let Expr::Struct(tx) = &tx.expr else { panic!() };
                    let lock = tx
                        .fields
                        .iter()
                        .find(|x| x.member == p!(lock_time))
                        .unwrap();
                    zero = lock.expr == p!(absolute::LockTime::ZERO);
                }
            }
        }
        assert!(zero && cloned, "review {take} locktime encoding");
    }
    fs::write(
        out.join("client.rs"),
        quote!(#abi #declarations).to_string(),
    )
    .unwrap();
    fs::write(out.join("origin.rs"), origin.to_string()).unwrap();
}
