//! Compile single operations and print the emitted instructions with symbolic addresses.
//! Built as a binary in a temporary copy of zkm-recursion-compiler.
use std::{
    borrow::Borrow,
    collections::{HashMap, HashSet},
};

use p3_field::PrimeCharacteristicRing;
use p3_koala_bear::KoalaBear;
use zkm_pcs::InnerChallenge;
use zkm_primitives::types::RecursionProgramType;
use zkm_recursion_compiler::{
    circuit::AsmCompiler,
    config::InnerConfig,
    ir::{Builder, DslIr, Ext, Felt},
};
use zkm_recursion_core::{
    air::{Block, RecursionPublicValues, RECURSIVE_PROOF_NUM_PV_ELTS},
    BaseAluOpcode, ExtAluOpcode, Instruction, MemAccessKind, RecursionProgram,
};

mod complete {
    include!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../circuit/src/machine/complete.rs"
    ));
}

type F = KoalaBear;
type EF = InnerChallenge;
type B = Builder<InnerConfig>;
type Reg = Felt<F>;
type E = Ext<F, EF>;

fn compile(b: B) -> RecursionProgram<F> {
    AsmCompiler::<InnerConfig>::default().compile(b.into_operations())
}

/// Addresses read with multiplicity one. Hints read their operand without a count.
fn reads(i: &Instruction<F>) -> Vec<F> {
    match i {
        Instruction::BaseAlu(i) => vec![i.addrs.in1.0, i.addrs.in2.0],
        Instruction::ExtAlu(i) => vec![i.addrs.in1.0, i.addrs.in2.0],
        Instruction::Select(i) => vec![i.addrs.bit.0, i.addrs.in1.0, i.addrs.in2.0],
        Instruction::Poseidon2(i) => i.addrs.input.iter().map(|a| a.0).collect(),
        Instruction::Ext2Felts(i) => vec![i.input_addr.0],
        Instruction::PrefixSumChecks(i) => {
            let a = &i.addrs;
            let inner = a.x1.len() - 1;
            (a.x1.iter().chain(&a.x2))
                .chain(a.accs.iter().take(inner))
                .chain(a.field_accs.iter().take(inner))
                .chain([&a.zero, &a.one])
                .map(|a| a.0)
                .collect()
        }
        Instruction::CommitPublicValues(i) => i.pv_addrs.digest.iter().map(|a| a.0).collect(),
        Instruction::Mem(i) => {
            assert!(
                matches!(i.kind, MemAccessKind::Write),
                "compiled memory read"
            );
            vec![]
        }
        Instruction::Hint(_)
        | Instruction::HintBits(_)
        | Instruction::HintExt2Felts(_)
        | Instruction::Print(_) => vec![],
    }
}

/// Written addresses with their multiplicities.
fn writes(i: &Instruction<F>) -> Vec<(F, F)> {
    let out: Vec<(F, F)> = match i {
        Instruction::BaseAlu(i) => vec![(i.addrs.out.0, i.mult)],
        Instruction::ExtAlu(i) => vec![(i.addrs.out.0, i.mult)],
        Instruction::Mem(i) => vec![(i.addrs.inner.0, i.mult)],
        Instruction::Select(i) => vec![(i.addrs.out1.0, i.mult1), (i.addrs.out2.0, i.mult2)],
        Instruction::Poseidon2(i) => {
            let out = i.addrs.output.iter().map(|a| a.0);
            out.zip(i.mults).collect()
        }
        Instruction::HintBits(i) => i
            .output_addrs_mults
            .iter()
            .map(|(a, m)| (a.0, *m))
            .collect(),
        Instruction::Hint(i) => i
            .output_addrs_mults
            .iter()
            .map(|(a, m)| (a.0, *m))
            .collect(),
        Instruction::HintExt2Felts(i) | Instruction::Ext2Felts(i) => i
            .output_addrs_mults
            .iter()
            .map(|(a, m)| (a.0, *m))
            .collect(),
        Instruction::PrefixSumChecks(i) => (i.addrs.accs.iter().map(|a| a.0))
            .zip(i.acc_mults.iter().copied())
            .chain((i.addrs.field_accs.iter().map(|a| a.0)).zip(i.field_acc_mults.iter().copied()))
            .collect(),
        Instruction::Print(_) | Instruction::CommitPublicValues(_) => vec![],
    };
    let mut listed = vec![];
    i.for_each_written_addr(|a| listed.push(a.0));
    assert_eq!(out.iter().map(|x| x.0).collect::<Vec<_>>(), listed);
    out
}

/// Every address has one writer whose multiplicity is its number of reads.
fn check_counts(program: &RecursionProgram<F>) -> usize {
    let mut counts: HashMap<F, usize> = HashMap::new();
    for i in program.iter_instructions() {
        for a in reads(i) {
            *counts.entry(a).or_default() += 1;
        }
    }
    let mut written = HashSet::new();
    for i in program.iter_instructions() {
        for (a, m) in writes(i) {
            assert!(written.insert(a), "address written twice");
            assert_eq!(m, F::from_usize(counts.remove(&a).unwrap_or(0)));
        }
    }
    assert!(counts.is_empty(), "read from an unwritten address");
    written.len()
}

fn operation(name: &str, felts: &[&str], exts: &[&str], build: impl Fn(&mut B, &[Reg], &[E])) {
    let mut b = B::new(RecursionProgramType::Compress);
    let fs: Vec<Reg> = felts.iter().map(|_| b.uninit()).collect();
    let es: Vec<E> = exts.iter().map(|_| b.uninit()).collect();
    b.push_op(DslIr::CircuitV2HintFelts(fs.clone()));
    b.push_op(DslIr::CircuitV2HintExts(es.clone()));
    build(&mut b, &fs, &es);
    let program = compile(b);
    check_counts(&program);

    let mut names: HashMap<F, String> = HashMap::new();
    let mut operands = felts.iter().chain(exts);
    let mut constants = vec![];
    let (mut fresh, mut mults) = (0, 0);
    let mut rows = vec![];
    for i in program.iter_instructions() {
        match i {
            Instruction::Mem(i) => {
                let value = i.vals.inner;
                let name = if value == Block::from(F::ZERO) {
                    "zero"
                } else {
                    assert_eq!(value, Block::from(F::ONE), "unexpected constant");
                    "one"
                };
                assert!(!constants.contains(&name), "duplicate constant");
                constants.push(name);
                names.insert(i.addrs.inner.0, name.into());
                continue;
            }
            Instruction::Hint(i) => {
                for (a, _) in &i.output_addrs_mults {
                    names.insert(a.0, operands.next().unwrap().to_string());
                }
                continue;
            }
            _ => {}
        }
        for (a, _) in writes(i) {
            names.insert(a, format!("(t {fresh})"));
            fresh += 1;
        }
        let at = |a: F| names[&a].clone();
        let mut mult = || {
            mults += 1;
            format!("(n {})", mults - 1)
        };
        rows.push(match i {
            Instruction::BaseAlu(i) => {
                let op = match i.opcode {
                    BaseAluOpcode::AddF => "add",
                    BaseAluOpcode::SubF => "sub",
                    BaseAluOpcode::MulF => "mul",
                    BaseAluOpcode::DivF => "div",
                    BaseAluOpcode::DivFAssert => "assert",
                };
                let a = &i.addrs;
                format!(
                    ".base .{op} {} {} {} {}",
                    at(a.out.0),
                    at(a.in1.0),
                    at(a.in2.0),
                    mult()
                )
            }
            Instruction::ExtAlu(i) => {
                let op = match i.opcode {
                    ExtAluOpcode::AddE => "add",
                    ExtAluOpcode::SubE => "sub",
                    ExtAluOpcode::MulE => "mul",
                    ExtAluOpcode::DivE => "div",
                    ExtAluOpcode::DivEAssert => "assert",
                };
                let a = &i.addrs;
                format!(
                    ".ext .{op} {} {} {} {}",
                    at(a.out.0),
                    at(a.in1.0),
                    at(a.in2.0),
                    mult()
                )
            }
            Instruction::Select(i) => {
                let a = &i.addrs;
                let addrs = [a.bit, a.out1, a.out2, a.in1, a.in2].map(|a| at(a.0));
                format!(".select {} {} {}", addrs.join(" "), mult(), mult())
            }
            Instruction::Ext2Felts(i) => {
                let out = i
                    .output_addrs_mults
                    .map(|(a, _)| format!("({}, {})", at(a.0), mult()));
                format!(".limbs {} ![{}]", at(i.input_addr.0), out.join(", "))
            }
            Instruction::HintExt2Felts(i) => {
                let out = i
                    .output_addrs_mults
                    .map(|(a, _)| format!(".hint {} {}", at(a.0), mult()));
                out.join(",\n  ")
            }
            Instruction::PrefixSumChecks(i) => {
                let a = &i.addrs;
                (0..a.x1.len())
                    .map(|r| {
                        let (acc, felt) = match r {
                            0 => (a.one, a.zero),
                            _ => (a.accs[r - 1], a.field_accs[r - 1]),
                        };
                        let cells = [a.x1[r], a.x2[r], acc, a.accs[r]].map(|a| at(a.0));
                        format!(
                            ".prefix {} {} {} {} {}",
                            cells.join(" "),
                            mult(),
                            at(felt.0),
                            at(a.field_accs[r].0),
                            mult()
                        )
                    })
                    .collect::<Vec<_>>()
                    .join(",\n  ")
            }
            _ => panic!("unexpected instruction {i:?}"),
        });
    }
    let args = felts.iter().chain(exts).chain(&constants).copied();
    let args = args.collect::<Vec<_>>().join(" ");
    println!(
        "def {name} ({args} : K) (t n : Nat → K) : List (Op K) := [\n  {}]\n",
        rows.join(",\n  ")
    );
}

fn completion() -> usize {
    let mut b = B::new(RecursionProgramType::Compress);
    let slots: [Reg; RECURSIVE_PROOF_NUM_PV_ELTS] = std::array::from_fn(|_| b.uninit());
    let flag: Reg = b.uninit();
    b.push_op(DslIr::CircuitV2HintFelts([&slots[..], &[flag]].concat()));
    let values: &RecursionPublicValues<Reg> = slots.as_slice().borrow();
    complete::assert_complete(&mut b, values, flag);
    b.push_op(DslIr::CircuitV2CommitPublicValues(Box::new(*values)));
    check_counts(&compile(b))
}

fn main() {
    println!("-- @Lowering");
    operation("addF", &["x", "y"], &[], |b, f, _| {
        let z = b.uninit();
        b.push_op(DslIr::AddF(z, f[0], f[1]));
    });
    operation("subF", &["x", "y"], &[], |b, f, _| {
        let z = b.uninit();
        b.push_op(DslIr::SubF(z, f[0], f[1]));
    });
    operation("mulF", &["x", "y"], &[], |b, f, _| {
        let z = b.uninit();
        b.push_op(DslIr::MulF(z, f[0], f[1]));
    });
    operation("divF", &["x", "y"], &[], |b, f, _| {
        let z = b.uninit();
        b.push_op(DslIr::DivF(z, f[0], f[1]));
    });
    operation("addE", &[], &["x", "y"], |b, _, e| {
        let z = b.uninit();
        b.push_op(DslIr::AddE(z, e[0], e[1]));
    });
    operation("subE", &[], &["x", "y"], |b, _, e| {
        let z = b.uninit();
        b.push_op(DslIr::SubE(z, e[0], e[1]));
    });
    operation("mulE", &[], &["x", "y"], |b, _, e| {
        let z = b.uninit();
        b.push_op(DslIr::MulE(z, e[0], e[1]));
    });
    operation("divE", &[], &["x", "y"], |b, _, e| {
        let z = b.uninit();
        b.push_op(DslIr::DivE(z, e[0], e[1]));
    });
    operation("assertEqF", &["x", "y"], &[], |b, f, _| {
        b.push_op(DslIr::AssertEqF(f[0], f[1]));
    });
    operation("assertZeroF", &["x"], &[], |b, f, _| {
        b.push_op(DslIr::AssertEqFI(f[0], F::ZERO));
    });
    operation("assertNeF", &["x", "y"], &[], |b, f, _| {
        b.push_op(DslIr::AssertNeF(f[0], f[1]));
    });
    operation("assertEqE", &[], &["x", "y"], |b, _, e| {
        b.push_op(DslIr::AssertEqE(e[0], e[1]));
    });
    operation("assertZeroE", &[], &["x"], |b, _, e| {
        b.push_op(DslIr::AssertEqEI(e[0], EF::ZERO));
    });
    operation("assertNeE", &[], &["x", "y"], |b, _, e| {
        b.push_op(DslIr::AssertNeE(e[0], e[1]));
    });
    operation("select", &["bit", "x", "y"], &[], |b, f, _| {
        let (u, v) = (b.uninit(), b.uninit());
        b.push_op(DslIr::Select(f[0], u, v, f[1], f[2]));
    });
    operation("ext2felt", &[], &["x"], |b, _, e| {
        let out = std::array::from_fn(|_| b.uninit());
        b.push_op(DslIr::CircuitV2Ext2Felt(out, e[0]));
    });
    operation("hintExt2felt", &[], &["x"], |b, _, e| {
        let out = std::array::from_fn(|_| b.uninit());
        b.push_op(DslIr::CircuitExt2Felt(out, e[0]));
    });
    operation(
        "prefixSum",
        &["b0", "b1", "b2", "b3"],
        &["c0", "c1", "c2", "c3"],
        |b, f, e| {
            use zkm_recursion_compiler::circuit::CircuitV2Builder;
            b.prefix_sum_checks_v2(f.to_vec(), e.to_vec());
        },
    );
    let n = completion();
    eprintln!(
        "PASS one writer and exact read counts at {n} addresses of the compiled completion checks"
    );
}
