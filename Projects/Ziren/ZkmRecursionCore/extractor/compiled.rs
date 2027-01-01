//! Compile whole programs and print the operations beside the emitted instructions,
//! with the addresses and read counts chosen by the compiler.
//! Built as a binary in a temporary copy of zkm-recursion-compiler.
use std::borrow::Borrow;

use p3_field::{BasedVectorSpace, PrimeCharacteristicRing};
use p3_koala_bear::KoalaBear;
use zkm_primitives::types::RecursionProgramType;
use zkm_recursion_compiler::{
    circuit::AsmCompiler,
    config::InnerConfig,
    ir::{Builder, DslIr, Ext, Felt, Var},
};
use zkm_recursion_core::air::{RecursionPublicValues, RECURSIVE_PROOF_NUM_PV_ELTS};

mod complete {
    include!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../circuit/src/machine/complete.rs"
    ));
}

mod print;
use print::*;

type B = Builder<InnerConfig>;
type Reg = Felt<F>;
type E = Ext<F, EF>;
type V = Var<F>;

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
