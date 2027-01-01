//! Run the pinned constraint compiler on builder operations of the outer
//! configuration and print the operations beside the emitted constraints.
//! Built as a binary in a temporary copy of zkm-recursion-compiler.
use std::borrow::Borrow;

use p3_bn254_fr::Bn254;
use p3_field::{
    extension::QuinticTrinomialExtensionField, BasedVectorSpace, PrimeCharacteristicRing,
    PrimeField, PrimeField32,
};
use p3_koala_bear::KoalaBear;
use zkm_primitives::types::RecursionProgramType;
use zkm_recursion_compiler::{
    config::OuterConfig,
    constraints::{Constraint, ConstraintCompiler},
    ir::{Builder, DslIr, DslIrBlock, Ext, Felt, TracedVec, Var},
};
use zkm_recursion_core::air::{RecursionPublicValues, RECURSIVE_PROOF_NUM_PV_ELTS};

#[allow(dead_code)]
mod packing {
    include!(concat!(env!("CARGO_MANIFEST_DIR"), "/../circuit/src/utils.rs"));
}

type N = Bn254;
type F = KoalaBear;
type EF = QuinticTrinomialExtensionField<KoalaBear>;
type B = Builder<OuterConfig>;
type Op = DslIr<OuterConfig>;
type V = Var<N>;
type Fe = Felt<F>;
type E = Ext<F, EF>;

fn n(x: &N) -> String {
    x.as_canonical_biguint().to_string()
}

fn c(x: &F) -> u32 {
    x.as_canonical_u32()
}

fn ext(x: &EF) -> String {
    let k: &[F] = x.as_basis_coefficients_slice();
    assert_eq!(k.len(), 5);
    format!("⟨{}, {}, {}, {}, {}⟩", c(&k[0]), c(&k[1]), c(&k[2]), c(&k[3]), c(&k[4]))
}

fn list(xs: impl IntoIterator<Item = u32>) -> String {
    xs.into_iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")
}

/// One operation with the name of its variant. Parallel blocks are printed in order.
fn operation(op: &Op, out: &mut Vec<String>) {
    use DslIr::*;
    macro_rules! r3 {
        ($name:literal, $a:expr, $b:expr, $c:expr) => {
            format!(".{} {} {} {}", $name, $a.idx, $b.idx, $c.idx)
        };
    }
    macro_rules! r2 {
        ($name:literal, $a:expr, $b:expr) => {
            format!(".{} {} {}", $name, $a.idx, $b.idx)
        };
    }
    let line = match op {
        ImmV(a, k) => format!(".ImmV {} {}", a.idx, n(k)),
        ImmF(a, k) => format!(".ImmF {} {}", a.idx, c(k)),
        ImmE(a, k) => format!(".ImmE {} {}", a.idx, ext(k)),
        AddV(a, b, d) => r3!("AddV", a, b, d),
        AddVI(a, b, k) => format!(".AddVI {} {} {}", a.idx, b.idx, n(k)),
        AddF(a, b, d) => r3!("AddF", a, b, d),
        AddFI(a, b, k) => format!(".AddFI {} {} {}", a.idx, b.idx, c(k)),
        AddE(a, b, d) => r3!("AddE", a, b, d),
        AddEF(a, b, d) => r3!("AddEF", a, b, d),
        AddEFI(a, b, k) => format!(".AddEFI {} {} {}", a.idx, b.idx, c(k)),
        AddEI(a, b, k) => format!(".AddEI {} {} {}", a.idx, b.idx, ext(k)),
        AddEFFI(a, b, k) => format!(".AddEFFI {} {} {}", a.idx, b.idx, ext(k)),
        SubV(a, b, d) => r3!("SubV", a, b, d),
        SubF(a, b, d) => r3!("SubF", a, b, d),
        SubFI(a, b, k) => format!(".SubFI {} {} {}", a.idx, b.idx, c(k)),
        SubFIN(a, k, d) => format!(".SubFIN {} {} {}", a.idx, c(k), d.idx),
        SubE(a, b, d) => r3!("SubE", a, b, d),
        SubEF(a, b, d) => r3!("SubEF", a, b, d),
        SubEI(a, b, k) => format!(".SubEI {} {} {}", a.idx, b.idx, ext(k)),
        SubEIN(a, k, d) => format!(".SubEIN {} {} {}", a.idx, ext(k), d.idx),
        MulV(a, b, d) => r3!("MulV", a, b, d),
        MulVI(a, b, k) => format!(".MulVI {} {} {}", a.idx, b.idx, n(k)),
        MulF(a, b, d) => r3!("MulF", a, b, d),
        MulFI(a, b, k) => format!(".MulFI {} {} {}", a.idx, b.idx, c(k)),
        MulE(a, b, d) => r3!("MulE", a, b, d),
        MulEI(a, b, k) => format!(".MulEI {} {} {}", a.idx, b.idx, ext(k)),
        MulEF(a, b, d) => r3!("MulEF", a, b, d),
        DivFIN(a, k, d) => format!(".DivFIN {} {} {}", a.idx, c(k), d.idx),
        DivF(a, b, d) => r3!("DivF", a, b, d),
        DivEF(a, b, d) => r3!("DivEF", a, b, d),
        DivE(a, b, d) => r3!("DivE", a, b, d),
        DivEIN(a, k, d) => format!(".DivEIN {} {} {}", a.idx, ext(k), d.idx),
        NegE(a, b) => r2!("NegE", a, b),
        CircuitNum2BitsV(value, bits, output) => format!(
            ".CircuitNum2BitsV {} {} [{}]",
            value.idx,
            bits,
            list(output.iter().map(|x| x.idx))
        ),
        CircuitNum2BitsF(value, output) => {
            format!(".CircuitNum2BitsF {} [{}]", value.idx, list(output.iter().map(|x| x.idx)))
        }
        CircuitPoseidon2Permute(s) => {
            format!(".CircuitPoseidon2Permute {} {} {}", s[0].idx, s[1].idx, s[2].idx)
        }
        CircuitPoseidon2PermuteKoalaBear(s) => {
            format!(".CircuitPoseidon2PermuteKoalaBear [{}]", list(s.iter().map(|x| x.idx)))
        }
        CircuitSelectV(b, x, y, o) => {
            format!(".CircuitSelectV {} {} {} {}", b.idx, x.idx, y.idx, o.idx)
        }
        CircuitSelectF(b, x, y, o) => {
            format!(".CircuitSelectF {} {} {} {}", b.idx, x.idx, y.idx, o.idx)
        }
        CircuitSelectE(b, x, y, o) => {
            format!(".CircuitSelectE {} {} {} {}", b.idx, x.idx, y.idx, o.idx)
        }
        CircuitExt2Felt(fs, x) => format!(
            ".CircuitExt2Felt {} {} {} {} {} {}",
            fs[0].idx, fs[1].idx, fs[2].idx, fs[3].idx, fs[4].idx, x.idx
        ),
        AssertEqV(a, b) => r2!("AssertEqV", a, b),
        AssertEqVI(a, k) => format!(".AssertEqVI {} {}", a.idx, n(k)),
        AssertEqF(a, b) => r2!("AssertEqF", a, b),
        AssertEqFI(a, k) => format!(".AssertEqFI {} {}", a.idx, c(k)),
        AssertEqE(a, b) => r2!("AssertEqE", a, b),
        AssertNeF(a, b) => r2!("AssertNeF", a, b),
        AssertNeFI(a, k) => format!(".AssertNeFI {} {}", a.idx, c(k)),
        AssertNeE(a, b) => r2!("AssertNeE", a, b),
        AssertNeEI(a, k) => format!(".AssertNeEI {} {}", a.idx, ext(k)),
        AssertEqEI(a, k) => format!(".AssertEqEI {} {}", a.idx, ext(k)),
        PrintV(a) => format!(".PrintV {}", a.idx),
        PrintF(a) => format!(".PrintF {}", a.idx),
        PrintE(a) => format!(".PrintE {}", a.idx),
        WitnessVar(a, i) => format!(".WitnessVar {} {}", a.idx, i),
        WitnessFelt(a, i) => format!(".WitnessFelt {} {}", a.idx, i),
        WitnessExt(a, i) => format!(".WitnessExt {} {}", a.idx, i),
        CircuitCommitVkeyHash(a) => format!(".CircuitCommitVkeyHash {}", a.idx),
        CircuitCommitCommittedValuesDigest(a) => {
            format!(".CircuitCommitCommittedValuesDigest {}", a.idx)
        }
        CircuitCommitVkRoot(a) => format!(".CircuitCommitVkRoot {}", a.idx),
        CircuitFelts2Ext(fs, x) => format!(
            ".CircuitFelts2Ext {} {} {} {} {} {}",
            fs[0].idx, fs[1].idx, fs[2].idx, fs[3].idx, fs[4].idx, x.idx
        ),
        CycleTracker(_) => ".CycleTracker".into(),
        CycleTrackerV2Enter(_) => ".CycleTrackerV2Enter".into(),
        CycleTrackerV2Exit => ".CycleTrackerV2Exit".into(),
        ReduceE(a) => format!(".ReduceE {}", a.idx),
        CircuitFelt2Var(a, b) => r2!("CircuitFelt2Var", a, b),
        CircuitVar2FieldOrderLimbs(a, limbs) => format!(
            ".CircuitVar2FieldOrderLimbs {} [{}]",
            a.idx,
            list(limbs.iter().map(|x| x.idx))
        ),
        CircuitV2CommitPublicValues(_) => ".CircuitV2CommitPublicValues".into(),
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

/// One string of a constraint: a name with its kind, or a decimal number.
fn arg(s: &str) -> String {
    for (prefix, kind) in [("var", "v"), ("felt", "f"), ("ext", "e"), ("backend", "t")] {
        if let Some(rest) = s.strip_prefix(prefix) {
            assert!(!rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()), "name {s}");
            return format!("{kind} {rest}");
        }
    }
    assert!(!s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()), "argument {s}");
    format!(".num {s}")
}

fn constraint(k: &Constraint) -> String {
    let args = k
        .args
        .iter()
        .map(|a| format!("[{}]", a.iter().map(|s| arg(s)).collect::<Vec<_>>().join(", ")))
        .collect::<Vec<_>>()
        .join(", ");
    format!("⟨.{:?}, [{}]⟩", k.opcode, args)
}

fn program(name: &str, b: B) -> Vec<String> {
    let operations = b.into_operations();
    let mut ir = vec![];
    for op in operations.vec.iter() {
        operation(op, &mut ir);
    }
    let mut backend = ConstraintCompiler::<OuterConfig>::default();
    let constraints = backend.emit(operations);
    println!("def {name}Ir : List Ir := [\n  {}]\n", ir.join(",\n  "));
    println!(
        "def {name}Constraints : List Constraint := [\n  {}]\n",
        constraints.iter().map(constraint).collect::<Vec<_>>().join(",\n  ")
    );
    println!("def {name}Next : Nat := {}\n", backend.allocator);
    ir
}

/// Every accepted operation, with repeated constants and a parallel block.
fn coverage() -> B {
    use DslIr::*;
    let mut b = B::new(RecursionProgramType::Wrap);
    let v: Vec<V> = (0..6).map(|_| b.uninit()).collect();
    let f: Vec<Fe> = (0..20).map(|_| b.uninit()).collect();
    let e: Vec<E> = (0..4).map(|_| b.uninit()).collect();
    for (i, x) in v.iter().enumerate() {
        b.push_op(WitnessVar(*x, i as u32));
    }
    for (i, x) in f.iter().enumerate() {
        b.push_op(WitnessFelt(*x, i as u32));
    }
    for (i, x) in e.iter().enumerate() {
        b.push_op(WitnessExt(*x, i as u32));
    }
    let big = -N::ONE;
    let three = N::from_u32(3);
    let five = F::from_u32(5);
    let k = EF::from_basis_coefficients_fn(|i| F::from_u32(i as u32 + 2));
    macro_rules! op {
        ($variant:ident, $($a:expr),*) => {{
            let d = b.uninit();
            b.push_op($variant(d, $($a),*));
            d
        }};
    }
    let _: V = op!(ImmV, big);
    let _: Fe = op!(ImmF, -F::ONE);
    let _: E = op!(ImmE, k);
    let _: V = op!(AddV, v[0], v[1]);
    let _: V = op!(AddVI, v[0], three);
    let _: V = op!(AddVI, v[1], three);
    let _: Fe = op!(AddF, f[0], f[1]);
    let _: Fe = op!(AddFI, f[0], five);
    let _: E = op!(AddE, e[0], e[1]);
    let _: E = op!(AddEF, e[0], f[0]);
    let _: E = op!(AddEFI, e[0], five);
    let _: E = op!(AddEI, e[0], k);
    let _: E = op!(AddEFFI, f[0], k);
    let _: V = op!(SubV, v[0], v[1]);
    let _: Fe = op!(SubF, f[0], f[1]);
    let _: Fe = op!(SubFI, f[0], five);
    let _: Fe = op!(SubFIN, five, f[0]);
    let _: E = op!(SubE, e[0], e[1]);
    let _: E = op!(SubEF, e[0], f[0]);
    let _: E = op!(SubEI, e[0], k);
    let _: E = op!(SubEIN, k, e[0]);
    let _: V = op!(MulV, v[0], v[1]);
    let _: V = op!(MulVI, v[0], big);
    let _: Fe = op!(MulF, f[0], f[1]);
    let _: Fe = op!(MulF, f[0], f[0]);
    let _: Fe = op!(MulFI, f[0], five);
    let _: E = op!(MulE, e[0], e[1]);
    let _: E = op!(MulEI, e[0], k);
    let _: E = op!(MulEF, e[0], f[0]);
    let _: Fe = op!(DivFIN, five, f[0]);
    let _: Fe = op!(DivF, f[0], f[1]);
    let _: E = op!(DivEF, e[0], f[0]);
    let _: E = op!(DivE, e[0], e[1]);
    let _: E = op!(DivEIN, k, e[0]);
    let _: E = op!(NegE, e[0]);
    let bits: Vec<V> = (0..4).map(|_| b.uninit()).collect();
    b.push_op(CircuitNum2BitsV(v[0], 4, bits.clone()));
    let fbits: Vec<V> = (0..31).map(|_| b.uninit()).collect();
    b.push_op(CircuitNum2BitsF(f[0], fbits.clone()));
    b.push_op(CircuitPoseidon2Permute([v[0], v[1], v[2]]));
    let state: [Fe; 16] = std::array::from_fn(|i| f[i]);
    b.push_op(CircuitPoseidon2PermuteKoalaBear(Box::new(state)));
    let sv: V = b.uninit();
    b.push_op(CircuitSelectV(bits[0], v[3], v[4], sv));
    let sf: Fe = b.uninit();
    b.push_op(CircuitSelectF(bits[1], f[16], f[17], sf));
    let se: E = b.uninit();
    b.push_op(CircuitSelectE(bits[2], e[2], e[3], se));
    let coords: [Fe; 5] = std::array::from_fn(|_| b.uninit());
    b.push_op(CircuitExt2Felt(coords, e[0]));
    b.push_op(AssertEqV(v[0], v[1]));
    b.push_op(AssertEqVI(v[0], big));
    b.push_op(AssertEqF(f[0], f[1]));
    b.push_op(AssertEqFI(f[0], five));
    b.push_op(AssertEqE(e[0], e[1]));
    b.push_op(AssertNeF(f[0], f[1]));
    b.push_op(AssertNeFI(f[0], five));
    b.push_op(AssertNeE(e[0], e[1]));
    b.push_op(AssertNeEI(e[0], k));
    b.push_op(AssertEqEI(e[0], k));
    b.push_op(PrintV(v[0]));
    b.push_op(PrintF(f[0]));
    b.push_op(PrintE(e[0]));
    b.push_op(CircuitCommitVkeyHash(v[0]));
    b.push_op(CircuitCommitCommittedValuesDigest(v[1]));
    b.push_op(CircuitCommitVkRoot(v[2]));
    let joined: E = b.uninit();
    b.push_op(CircuitFelts2Ext(coords, joined));
    b.push_op(CycleTracker("region".into()));
    b.push_op(CycleTrackerV2Enter("region".into()));
    b.push_op(ReduceE(e[0]));
    b.push_op(CycleTrackerV2Exit);
    let fv: V = b.uninit();
    b.push_op(CircuitFelt2Var(f[0], fv));
    let limbs: Vec<Fe> = (0..7).map(|_| b.uninit()).collect();
    b.push_op(CircuitVar2FieldOrderLimbs(v[0], limbs));
    let slots: [Fe; RECURSIVE_PROOF_NUM_PV_ELTS] = std::array::from_fn(|i| f[i % 20]);
    let values: &RecursionPublicValues<Fe> = slots.as_slice().borrow();
    b.push_op(CircuitV2CommitPublicValues(Box::new(*values)));
    // Two blocks: constants inside a block take the next backend names.
    let (p0, p1, p2, p3): (Fe, Fe, E, V) = (b.uninit(), b.uninit(), b.uninit(), b.uninit());
    let first = DslIrBlock {
        ops: TracedVec::from(vec![AddFI(p0, f[0], five), MulEI(p2, e[0], k)]),
        addrs_written: 0..0,
    };
    let second = DslIrBlock {
        ops: TracedVec::from(vec![SubFIN(p1, five, f[1]), AddVI(p3, v[0], three)]),
        addrs_written: 0..0,
    };
    b.push_op(Parallel(vec![first, second]));
    b.push_op(AssertEqFI(p0, five));
    b
}

/// The three public inputs as the outer circuit packs and commits them:
/// the body of `commit_recursion_public_values` for `KoalaBearPoseidon2Outer`
/// in `crates/recursion/circuit/src/lib.rs`, on witnessed field elements.
fn public_inputs() -> B {
    let mut b = B::new(RecursionProgramType::Wrap);
    let bytes: [Fe; 32] = std::array::from_fn(|_| b.witness_felt());
    let vkey: [Fe; 8] = std::array::from_fn(|_| b.witness_felt());
    let root: [Fe; 8] = std::array::from_fn(|_| b.witness_felt());
    let digest: V = packing::felt_bytes_to_bn254_var(&mut b, &bytes);
    b.commit_committed_values_digest_circuit(digest);
    let vkey_hash: V = packing::felts_to_bn254_var(&mut b, &vkey);
    b.commit_vkey_hash_circuit(vkey_hash);
    let vk_root: V = packing::felts_to_bn254_var(&mut b, &root);
    b.commit_vk_root_circuit(vk_root);
    b
}

fn main() {
    println!("-- @Emitted");
    let ir = program("coverage", coverage());
    program("publicInputs", public_inputs());
    let mut names: Vec<&str> = ir.iter().map(|line| line[1..].split(' ').next().unwrap()).collect();
    names.sort_unstable();
    names.dedup();
    eprintln!("PASS the coverage program contains {} kinds of operation", names.len());
}
