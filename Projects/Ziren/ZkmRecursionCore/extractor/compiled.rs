//! Compile whole programs and print the operations beside the emitted instructions,
//! with the addresses and read counts chosen by the compiler.
//! Built as a binary in a temporary copy of zkm-recursion-compiler.
use std::borrow::Borrow;

use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField32};
use p3_koala_bear::KoalaBear;
use zkm_pcs::InnerChallenge;
use zkm_primitives::types::RecursionProgramType;
use zkm_recursion_compiler::{
    circuit::AsmCompiler,
    config::InnerConfig,
    ir::{Builder, DslIr, Ext, Felt, Var},
};
use zkm_recursion_core::{
    air::{RecursionPublicValues, RECURSIVE_PROOF_NUM_PV_ELTS},
    BaseAluOpcode, ExtAluOpcode, Instruction, MemAccessKind,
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
type V = Var<F>;
type Op = DslIr<InnerConfig>;

fn n(x: F) -> u32 {
    x.as_canonical_u32()
}

fn ext(x: &EF) -> String {
    let c: &[F] = x.as_basis_coefficients_slice();
    assert_eq!(c.len(), 5);
    format!("⟨{}, {}, {}, {}, {}⟩", n(c[0]), n(c[1]), n(c[2]), n(c[3]), n(c[4]))
}

fn list<T>(xs: impl IntoIterator<Item = T>, f: impl Fn(T) -> String) -> String {
    xs.into_iter().map(f).collect::<Vec<_>>().join(", ")
}

/// One operation with the name of its variant. Parallel blocks are printed in order.
fn operation(op: &Op, out: &mut Vec<String>) {
    use DslIr::*;
    macro_rules! reg3 {
        ($name:literal, $d:expr, $l:expr, $r:expr) => {
            format!(".{} {} {} {}", $name, $d.idx, $l.idx, $r.idx)
        };
    }
    macro_rules! reg2 {
        ($name:literal, $d:expr, $x:expr) => {
            format!(".{} {} {}", $name, $d.idx, $x.idx)
        };
    }
    let line = match op {
        ImmV(d, c) => format!(".ImmV {} {}", d.idx, n(*c)),
        ImmF(d, c) => format!(".ImmF {} {}", d.idx, n(*c)),
        ImmE(d, c) => format!(".ImmE {} {}", d.idx, ext(c)),
        AddV(d, l, r) => reg3!("AddV", d, l, r),
        AddVI(d, l, c) => format!(".AddVI {} {} {}", d.idx, l.idx, n(*c)),
        AddF(d, l, r) => reg3!("AddF", d, l, r),
        AddFI(d, l, c) => format!(".AddFI {} {} {}", d.idx, l.idx, n(*c)),
        AddE(d, l, r) => reg3!("AddE", d, l, r),
        AddEI(d, l, c) => format!(".AddEI {} {} {}", d.idx, l.idx, ext(c)),
        AddEF(d, l, r) => reg3!("AddEF", d, l, r),
        AddEFI(d, l, c) => format!(".AddEFI {} {} {}", d.idx, l.idx, n(*c)),
        AddEFFI(d, l, c) => format!(".AddEFFI {} {} {}", d.idx, l.idx, ext(c)),
        SubV(d, l, r) => reg3!("SubV", d, l, r),
        SubVI(d, l, c) => format!(".SubVI {} {} {}", d.idx, l.idx, n(*c)),
        SubVIN(d, c, r) => format!(".SubVIN {} {} {}", d.idx, n(*c), r.idx),
        SubF(d, l, r) => reg3!("SubF", d, l, r),
        SubFI(d, l, c) => format!(".SubFI {} {} {}", d.idx, l.idx, n(*c)),
        SubFIN(d, c, r) => format!(".SubFIN {} {} {}", d.idx, n(*c), r.idx),
        SubE(d, l, r) => reg3!("SubE", d, l, r),
        SubEI(d, l, c) => format!(".SubEI {} {} {}", d.idx, l.idx, ext(c)),
        SubEIN(d, c, r) => format!(".SubEIN {} {} {}", d.idx, ext(c), r.idx),
        SubEFI(d, l, c) => format!(".SubEFI {} {} {}", d.idx, l.idx, n(*c)),
        SubEF(d, l, r) => reg3!("SubEF", d, l, r),
        MulV(d, l, r) => reg3!("MulV", d, l, r),
        MulVI(d, l, c) => format!(".MulVI {} {} {}", d.idx, l.idx, n(*c)),
        MulF(d, l, r) => reg3!("MulF", d, l, r),
        MulFI(d, l, c) => format!(".MulFI {} {} {}", d.idx, l.idx, n(*c)),
        MulE(d, l, r) => reg3!("MulE", d, l, r),
        MulEI(d, l, c) => format!(".MulEI {} {} {}", d.idx, l.idx, ext(c)),
        MulEFI(d, l, c) => format!(".MulEFI {} {} {}", d.idx, l.idx, n(*c)),
        MulEF(d, l, r) => reg3!("MulEF", d, l, r),
        DivF(d, l, r) => reg3!("DivF", d, l, r),
        DivFI(d, l, c) => format!(".DivFI {} {} {}", d.idx, l.idx, n(*c)),
        DivFIN(d, c, r) => format!(".DivFIN {} {} {}", d.idx, n(*c), r.idx),
        DivE(d, l, r) => reg3!("DivE", d, l, r),
        DivEI(d, l, c) => format!(".DivEI {} {} {}", d.idx, l.idx, ext(c)),
        DivEIN(d, c, r) => format!(".DivEIN {} {} {}", d.idx, ext(c), r.idx),
        DivEFI(d, l, c) => format!(".DivEFI {} {} {}", d.idx, l.idx, n(*c)),
        DivEFIN(d, c, r) => format!(".DivEFIN {} {} {}", d.idx, n(*c), r.idx),
        DivEF(d, l, r) => reg3!("DivEF", d, l, r),
        NegV(d, x) => reg2!("NegV", d, x),
        NegF(d, x) => reg2!("NegF", d, x),
        NegE(d, x) => reg2!("NegE", d, x),
        InvV(d, x) => reg2!("InvV", d, x),
        InvF(d, x) => reg2!("InvF", d, x),
        InvE(d, x) => reg2!("InvE", d, x),
        Select(bit, d1, d2, l, r) => {
            format!(".Select {} {} {} {} {}", bit.idx, d1.idx, d2.idx, l.idx, r.idx)
        }
        AssertEqV(l, r) => reg2!("AssertEqV", l, r),
        AssertEqF(l, r) => reg2!("AssertEqF", l, r),
        AssertEqE(l, r) => reg2!("AssertEqE", l, r),
        AssertEqVI(l, c) => format!(".AssertEqVI {} {}", l.idx, n(*c)),
        AssertEqFI(l, c) => format!(".AssertEqFI {} {}", l.idx, n(*c)),
        AssertEqEI(l, c) => format!(".AssertEqEI {} {}", l.idx, ext(c)),
        AssertNeV(l, r) => reg2!("AssertNeV", l, r),
        AssertNeF(l, r) => reg2!("AssertNeF", l, r),
        AssertNeE(l, r) => reg2!("AssertNeE", l, r),
        AssertNeVI(l, c) => format!(".AssertNeVI {} {}", l.idx, n(*c)),
        AssertNeFI(l, c) => format!(".AssertNeFI {} {}", l.idx, n(*c)),
        AssertNeEI(l, c) => format!(".AssertNeEI {} {}", l.idx, ext(c)),
        CircuitV2Poseidon2PermuteKoalaBear(data) => format!(
            ".CircuitV2Poseidon2PermuteKoalaBear ![{}] ![{}]",
            list(data.0.iter(), |x| x.idx.to_string()),
            list(data.1.iter(), |x| x.idx.to_string())
        ),
        CircuitV2HintBitsF(bits, x) => format!(
            ".CircuitV2HintBitsF [{}] {}",
            list(bits, |x| x.idx.to_string()),
            x.idx
        ),
        CircuitV2CommitPublicValues(values) => {
            // The cast used by `commit_public_values`.
            let all = unsafe {
                std::mem::transmute::<RecursionPublicValues<Reg>, [Reg; RECURSIVE_PROOF_NUM_PV_ELTS]>(
                    **values,
                )
            };
            format!(
                ".CircuitV2CommitPublicValues [{}]",
                list(all, |x| x.idx.to_string())
            )
        }
        PrintV(x) => format!(".PrintV {}", x.idx),
        PrintF(x) => format!(".PrintF {}", x.idx),
        PrintE(x) => format!(".PrintE {}", x.idx),
        CircuitV2HintFelts(xs) => {
            format!(".CircuitV2HintFelts [{}]", list(xs, |x| x.idx.to_string()))
        }
        CircuitV2HintExts(xs) => {
            format!(".CircuitV2HintExts [{}]", list(xs, |x| x.idx.to_string()))
        }
        CircuitExt2Felt(out, x) => format!(
            ".CircuitExt2Felt ![{}] {}",
            list(out, |x| x.idx.to_string()),
            x.idx
        ),
        CircuitV2Ext2Felt(out, x) => format!(
            ".CircuitV2Ext2Felt ![{}] {}",
            list(out, |x| x.idx.to_string()),
            x.idx
        ),
        CircuitV2PrefixSumChecks(data) => {
            let (zero, one, accs, fields, x1, x2) = &**data;
            format!(
                ".CircuitV2PrefixSumChecks {} {} [{}] [{}] [{}] [{}]",
                zero.idx,
                one.idx,
                list(accs, |x| x.idx.to_string()),
                list(fields, |x| x.idx.to_string()),
                list(x1, |x| x.idx.to_string()),
                list(x2, |x| x.idx.to_string())
            )
        }
        CycleTrackerV2Enter(_) => ".CycleTrackerV2Enter".into(),
        CycleTrackerV2Exit => ".CycleTrackerV2Exit".into(),
        ReduceE(x) => format!(".ReduceE {}", x.idx),
        Parallel(blocks) => {
            for block in blocks {
                for op in block.ops.vec.iter() {
                    operation(op, out);
                }
            }
            return;
        }
        _ => panic!("operation outside the model {op:?}"),
    };
    out.push(line);
}

/// The instructions in program order with their backfilled multiplicities.
fn instruction(i: &Instruction<F>, out: &mut Vec<String>) {
    match i {
        Instruction::Mem(i) => {
            assert!(matches!(i.kind, MemAccessKind::Write), "compiled memory read");
            out.push(format!(
                ".write {} ![{}] {}",
                n(i.addrs.inner.0),
                list(i.vals.inner.0, |x| n(x).to_string()),
                n(i.mult)
            ));
        }
        Instruction::BaseAlu(i) => {
            let op = match i.opcode {
                BaseAluOpcode::AddF => "add",
                BaseAluOpcode::SubF => "sub",
                BaseAluOpcode::MulF => "mul",
                BaseAluOpcode::DivF => "div",
                BaseAluOpcode::DivFAssert => "assert",
            };
            let a = &i.addrs;
            out.push(format!(
                ".base .{op} {} {} {} {}",
                n(a.out.0),
                n(a.in1.0),
                n(a.in2.0),
                n(i.mult)
            ));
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
            out.push(format!(
                ".ext .{op} {} {} {} {}",
                n(a.out.0),
                n(a.in1.0),
                n(a.in2.0),
                n(i.mult)
            ));
        }
        Instruction::Select(i) => {
            let a = &i.addrs;
            out.push(format!(
                ".select {} {} {} {} {} {} {}",
                n(a.bit.0),
                n(a.out1.0),
                n(a.out2.0),
                n(a.in1.0),
                n(a.in2.0),
                n(i.mult1),
                n(i.mult2)
            ));
        }
        Instruction::Poseidon2(i) => out.push(format!(
            ".permute ![{}] ![{}]",
            list(i.addrs.input, |a| n(a.0).to_string()),
            list(i.addrs.output.iter().zip(i.mults), |(a, m)| format!(
                "({}, {})",
                n(a.0),
                n(m)
            ))
        )),
        Instruction::HintBits(i) => {
            for (a, m) in &i.output_addrs_mults {
                out.push(format!(".hint {} {}", n(a.0), n(*m)));
            }
        }
        Instruction::Hint(i) => {
            for (a, m) in &i.output_addrs_mults {
                out.push(format!(".hint {} {}", n(a.0), n(*m)));
            }
        }
        Instruction::HintExt2Felts(i) => {
            for (a, m) in &i.output_addrs_mults {
                out.push(format!(".hint {} {}", n(a.0), n(*m)));
            }
        }
        Instruction::Ext2Felts(i) => out.push(format!(
            ".limbs {} ![{}]",
            n(i.input_addr.0),
            list(i.output_addrs_mults, |(a, m)| format!("({}, {})", n(a.0), n(m)))
        )),
        Instruction::PrefixSumChecks(i) => {
            let a = &i.addrs;
            for r in 0..a.x1.len() {
                let (acc, felt) = match r {
                    0 => (a.one, a.zero),
                    _ => (a.accs[r - 1], a.field_accs[r - 1]),
                };
                out.push(format!(
                    ".prefix {} {} {} {} {} {} {} {}",
                    n(a.x1[r].0),
                    n(a.x2[r].0),
                    n(acc.0),
                    n(a.accs[r].0),
                    n(i.acc_mults[r]),
                    n(felt.0),
                    n(a.field_accs[r].0),
                    n(i.field_acc_mults[r])
                ));
            }
        }
        Instruction::CommitPublicValues(i) => {
            for (k, a) in i.pv_addrs.digest.iter().enumerate() {
                out.push(format!(".commit {k} {}", n(a.0)));
            }
        }
        Instruction::Print(_) => {}
    }
}

fn program(name: &str, b: B) -> Vec<String> {
    let operations = b.into_operations();
    let mut ir = vec![];
    for op in operations.vec.iter() {
        operation(op, &mut ir);
    }
    let compiled = AsmCompiler::<InnerConfig>::default().compile(operations);
    let mut ops = vec![];
    for i in compiled.iter_instructions() {
        instruction(i, &mut ops);
    }
    println!("def {name}Ir : List Ir := [\n  {}]\n", ir.join(",\n  "));
    println!("def {name}Ops : List (Op Nat) := [\n  {}]\n", ops.join(",\n  "));
    ir
}

fn completion() -> B {
    let mut b = B::new(RecursionProgramType::Compress);
    let slots: [Reg; RECURSIVE_PROOF_NUM_PV_ELTS] = std::array::from_fn(|_| b.uninit());
    let flag: Reg = b.uninit();
    b.push_op(DslIr::CircuitV2HintFelts([&slots[..], &[flag]].concat()));
    let values: &RecursionPublicValues<Reg> = slots.as_slice().borrow();
    complete::assert_complete(&mut b, values, flag);
    b.push_op(DslIr::CircuitV2CommitPublicValues(Box::new(*values)));
    b
}

/// Every accepted operation, with shared and typed constants, an unread
/// quotient and registers bound to constants.
fn coverage() -> B {
    use DslIr::*;
    let mut b = B::new(RecursionProgramType::Compress);
    let slots: [Reg; RECURSIVE_PROOF_NUM_PV_ELTS] = std::array::from_fn(|_| b.uninit());
    b.push_op(CircuitV2HintFelts(slots.to_vec()));
    let f: Vec<Reg> = slots[..16].to_vec();
    let e: Vec<E> = (0..4).map(|_| b.uninit()).collect();
    b.push_op(CircuitV2HintExts(e.clone()));
    let v: Vec<V> = (0..2).map(|_| b.uninit()).collect();
    b.push_op(ImmV(v[0], F::from_u32(7)));
    b.push_op(ImmV(v[1], F::from_u32(7)));
    let k = EF::from_basis_coefficients_fn(|i| F::from_u32(i as u32 + 2));
    let embedded = EF::from_basis_coefficients_fn(|i| F::from_u32(if i == 0 { 5 } else { 0 }));
    let five = F::from_u32(5);
    macro_rules! op {
        ($variant:ident, $($a:expr),*) => {{
            let d = b.uninit();
            b.push_op($variant(d, $($a),*));
            d
        }};
    }
    let cf: Reg = op!(ImmF, five);
    let ce: E = op!(ImmE, k);
    let _: E = op!(ImmE, embedded);
    let _: V = op!(AddV, v[0], v[1]);
    let _: V = op!(AddVI, v[0], F::from_u32(3));
    let s: Reg = op!(AddF, f[0], cf);
    let _: Reg = op!(AddFI, s, five);
    let _: E = op!(AddE, e[0], ce);
    let _: E = op!(AddEI, e[0], k);
    let _: E = op!(AddEF, e[0], f[0]);
    let _: E = op!(AddEFI, e[0], five);
    let _: E = op!(AddEFFI, f[0], embedded);
    let _: V = op!(SubV, v[0], v[1]);
    let _: V = op!(SubVI, v[0], F::from_u32(3));
    let _: V = op!(SubVIN, F::from_u32(3), v[0]);
    let _: Reg = op!(SubF, f[0], f[1]);
    let _: Reg = op!(SubFI, f[0], five);
    let _: Reg = op!(SubFIN, five, f[0]);
    let _: E = op!(SubE, e[0], e[1]);
    let _: E = op!(SubEI, e[0], k);
    let _: E = op!(SubEIN, k, e[0]);
    let _: E = op!(SubEFI, e[0], five);
    let _: E = op!(SubEF, e[0], f[0]);
    let _: V = op!(MulV, v[0], v[1]);
    let _: V = op!(MulVI, v[0], F::from_u32(3));
    let _: Reg = op!(MulF, f[0], f[1]);
    let _: Reg = op!(MulFI, f[0], five);
    let _: E = op!(MulE, e[0], e[1]);
    let _: E = op!(MulEI, e[0], k);
    let _: E = op!(MulEFI, e[0], five);
    let _: E = op!(MulEF, e[0], f[0]);
    let q: Reg = op!(DivF, f[0], f[1]);
    let _: Reg = op!(AddF, q, q);
    let _: Reg = op!(DivFI, f[0], five);
    let _: Reg = op!(DivFIN, five, f[0]);
    let qe: E = op!(DivE, e[0], e[1]);
    b.push_op(AssertNeE(qe, e[2]));
    let _: E = op!(DivEI, e[0], k);
    let _: E = op!(DivEIN, k, e[0]);
    let _: E = op!(DivEFI, e[0], five);
    let _: E = op!(DivEFIN, five, e[0]);
    let _: E = op!(DivEF, e[0], f[0]);
    let _: V = op!(NegV, v[0]);
    let _: Reg = op!(NegF, f[0]);
    let _: E = op!(NegE, e[0]);
    let _: V = op!(InvV, v[0]);
    let _: Reg = op!(InvF, f[0]);
    let _: E = op!(InvE, e[0]);
    let (d1, d2): (Reg, Reg) = (b.uninit(), b.uninit());
    b.push_op(Select(f[0], d1, d2, f[1], f[2]));
    b.push_op(AssertEqF(d1, d2));
    b.push_op(AssertEqV(v[0], v[1]));
    b.push_op(AssertEqE(e[0], e[1]));
    b.push_op(AssertEqVI(v[0], F::ZERO));
    b.push_op(AssertEqVI(v[0], F::from_u32(7)));
    b.push_op(AssertEqFI(f[0], F::ZERO));
    b.push_op(AssertEqFI(f[0], F::from_u32(9)));
    b.push_op(AssertEqEI(e[0], EF::ZERO));
    b.push_op(AssertEqEI(e[0], k));
    b.push_op(AssertNeV(v[0], v[1]));
    b.push_op(AssertNeF(f[0], f[1]));
    b.push_op(AssertNeVI(v[0], F::from_u32(3)));
    b.push_op(AssertNeFI(f[0], F::ONE));
    b.push_op(AssertNeEI(e[0], k));
    let out: [Reg; 16] = std::array::from_fn(|_| b.uninit());
    let input: [Reg; 16] = std::array::from_fn(|i| f[i]);
    b.push_op(CircuitV2Poseidon2PermuteKoalaBear(Box::new((out, input))));
    b.push_op(AssertEqF(out[0], out[15]));
    let bits: Vec<Reg> = (0..3).map(|_| b.uninit()).collect();
    b.push_op(CircuitV2HintBitsF(bits.clone(), f[0]));
    b.push_op(PrintV(v[0]));
    b.push_op(PrintF(f[0]));
    b.push_op(PrintE(e[0]));
    let hinted: [Reg; 5] = std::array::from_fn(|_| b.uninit());
    b.push_op(CircuitExt2Felt(hinted, e[0]));
    let limbs: [Reg; 5] = std::array::from_fn(|_| b.uninit());
    b.push_op(CircuitV2Ext2Felt(limbs, e[0]));
    b.push_op(AssertEqF(limbs[4], hinted[0]));
    let zero: Reg = op!(ImmF, F::ZERO);
    let one: E = op!(ImmE, EF::ONE);
    let accs: Vec<E> = (0..3).map(|_| b.uninit()).collect();
    let fields: Vec<Reg> = (0..3).map(|_| b.uninit()).collect();
    b.push_op(CircuitV2PrefixSumChecks(Box::new((
        zero,
        one,
        accs.clone(),
        fields.clone(),
        bits.clone(),
        e[..3].to_vec(),
    ))));
    b.push_op(AssertEqE(accs[2], e[3]));
    b.push_op(CycleTrackerV2Enter("region".into()));
    b.push_op(ReduceE(e[0]));
    b.push_op(CycleTrackerV2Exit);
    {
        use zkm_recursion_compiler::circuit::CircuitV2Builder;
        b.prefix_sum_checks_v2(f[..4].to_vec(), e.clone());
    }
    let values: &RecursionPublicValues<Reg> = slots.as_slice().borrow();
    b.push_op(CircuitV2CommitPublicValues(Box::new(*values)));
    b
}

fn main() {
    println!("-- @Compiled");
    program("completion", completion());
    let ir = program("coverage", coverage());
    let mut names: Vec<&str> = ir
        .iter()
        .map(|line| line[1..].split(' ').next().unwrap())
        .collect();
    names.sort_unstable();
    names.dedup();
    eprintln!("PASS the coverage program contains {} kinds of operation", names.len());
}
