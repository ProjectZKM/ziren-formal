// Inspect the Builder stream for both WHIR helpers with distinct symbolic inputs.
use super::*;
use crate::whir_circuit::{exp_bits_lsb, merkle_bind_leaf};
use p3_field::TwoAdicField;
use std::array;
use zkm_pcs::koala_bear_poseidon2::KoalaBearPoseidon2Compress;

type Word = [Reg; 8];
type Op = DslIr<InnerConfig>;

// Equal register numbers witness an edge only when no instruction redefines it.
fn check_writes(ops: &[Op], first_output: u32) {
    let mut written = BTreeSet::new();
    let mut fresh = |r: Reg| assert!(r.idx >= first_output && written.insert(r.idx));
    for op in ops {
        match op {
            Op::ImmF(r, _) | Op::MulFI(r, ..) | Op::AddFI(r, ..) | Op::MulF(r, ..) => fresh(*r),
            Op::Select(_, left, right, ..) => {
                fresh(*left);
                fresh(*right);
            }
            Op::CircuitV2Poseidon2PermuteKoalaBear(pair) => pair.0.into_iter().for_each(&mut fresh),
            Op::AssertEqF(..) => {}
            _ => panic!("unexpected WHIR query instruction {op:?}"),
        }
    }
}

fn exponent(ops: &mut &[Op], base: KoalaBear, bits: &[Reg], value: Reg) {
    let mut it = ops.iter();
    let Some(Op::ImmF(one, k)) = it.next() else {
        panic!("missing exponent seed")
    };
    assert_eq!(*k, KoalaBear::ONE);
    let mut acc = one.idx;
    for (level, bit) in bits.iter().enumerate() {
        let Some(Op::MulFI(scaled, x, k)) = it.next() else {
            panic!("missing selector scaling")
        };
        assert_eq!(
            (x.idx, *k),
            (bit.idx, base.exp_power_of_2(level) - KoalaBear::ONE)
        );
        let Some(Op::AddFI(factor, y, c)) = it.next() else {
            panic!("missing selector offset")
        };
        assert_eq!((y.idx, *c), (scaled.idx, KoalaBear::ONE));
        let Some(Op::MulF(product, u, v)) = it.next() else {
            panic!("missing exponent step")
        };
        assert_eq!((u.idx, v.idx), (acc, factor.idx));
        let Some(Op::AddFI(out, src, zero)) = it.next() else {
            panic!("missing exponent assignment")
        };
        assert_eq!((src.idx, *zero), (product.idx, KoalaBear::ZERO));
        acc = out.idx;
    }
    assert_eq!(acc, value.idx);
    *ops = it.as_slice();
}

fn check<H: FieldHasherVariable<InnerConfig, DigestVariable = Word>>(
    stage: RecursionProgramType,
    depth: usize,
    width: usize,
) {
    let mut b = Builder::<InnerConfig>::new(stage);
    let bits: Vec<Reg> = (0..depth).map(|_| b.uninit()).collect();
    // The row is a register-to-position map for the shared sponge decoder.
    let slots: [Reg; N] = array::from_fn(|_| b.uninit());
    let path: Vec<Word> = (0..depth).map(|_| array::from_fn(|_| b.uninit())).collect();
    let root: Word = array::from_fn(|_| b.uninit());
    let first_output = b.variable_count();
    let base = KoalaBear::two_adic_generator(depth);
    let value = exp_bits_lsb::<InnerConfig>(&mut b, base, &bits);
    merkle_bind_leaf::<InnerConfig, H>(&mut b, &slots[..width], &path, &bits, &root);

    let trace = b.into_operations().vec;
    check_writes(&trace, first_output);
    let mut ops = trace.as_slice();
    exponent(&mut ops, base, &bits, value);
    let (lanes, mut digest) = sponge::read(&mut ops, slots.as_slice().borrow());
    assert!(lanes.into_iter().eq(0..width));

    let mut it = ops.iter();
    for (level, sibling) in path.iter().enumerate() {
        let mut inputs = [0u32; 16];
        for i in 0..8 {
            let Some(Op::Select(bit, left, right, x, y)) = it.next() else {
                panic!("missing WHIR select at level {level}, lane {i}")
            };
            assert_eq!(
                (bit.idx, x.idx, y.idx),
                (bits[level].idx, digest[i].idx, sibling[i].idx)
            );
            inputs[i] = left.idx;
            inputs[i + 8] = right.idx;
        }
        let Some(Op::CircuitV2Poseidon2PermuteKoalaBear(pair)) = it.next() else {
            panic!("missing WHIR compression at level {level}")
        };
        assert_eq!(pair.1.map(|r| r.idx), inputs);
        digest = pair.0[..8].try_into().unwrap();
    }
    for (actual, expected) in digest.into_iter().zip(root) {
        let Some(Op::AssertEqF(x, y)) = it.next() else {
            panic!("missing WHIR root equality")
        };
        assert_eq!((x.idx, y.idx), (actual.idx, expected.idx));
    }
    assert!(it.next().is_none(), "trailing WHIR query instructions");
}

pub(super) fn run() {
    for depth in [0, 1, 4, 9, 20] {
        for width in [1, 8, 16, 17, 32] {
            check::<KoalaBearPoseidon2>(RecursionProgramType::Compress, depth, width);
            check::<KoalaBearPoseidon2Compress>(RecursionProgramType::Shrink, depth, width);
        }
    }
    eprintln!("PASS WHIR exponent and Merkle indexing in both programs");
}
