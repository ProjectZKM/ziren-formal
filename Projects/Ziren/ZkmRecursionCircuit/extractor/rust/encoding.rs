//! Challenger helpers on both program types. Extension arithmetic is reduced to a
//! linear form in the limbs. Bit checks are printed for comparison with the model.
use super::sumcheck::{B, E};
use super::*;
use crate::challenger::{
    CanObserveVariable, CanSampleBitsVariable, CanSampleVariable, DuplexChallengerVariable,
    FieldChallengerVariable,
};
use p3_field::BasedVectorSpace;
use std::{array, collections::BTreeMap};

type State = DuplexChallengerVariable<InnerConfig>;
type EF = zkm_pcs::InnerChallenge;
type Op = DslIr<InnerConfig>;

/// A constant and one extension coefficient per base register.
type Linear = (EF, BTreeMap<u32, EF>);

fn linear(ops: &[Op]) -> (BTreeMap<u32, Linear>, Vec<(u32, u32)>) {
    use DslIr::*;
    let mut values: BTreeMap<u32, Linear> = BTreeMap::new();
    let mut equalities = Vec::new();
    let term = |x: &Reg, k: EF| (EF::ZERO, BTreeMap::from([(x.idx, k)]));
    for op in ops {
        let (z, value) = match op {
            ImmE(z, k) => (z, (*k, BTreeMap::new())),
            AddEFFI(z, x, k) => (z, (*k, term(x, EF::ONE).1)),
            AddEI(z, x, k) => {
                let (c, ts) = values[&x.idx].clone();
                (z, (c + *k, ts))
            }
            MulEI(z, x, k) => {
                let (c, ts) = values[&x.idx].clone();
                (
                    z,
                    (c * *k, ts.into_iter().map(|(i, v)| (i, v * *k)).collect()),
                )
            }
            MulEF(z, x, f) => {
                let (k, ts) = &values[&x.idx];
                assert!(ts.is_empty(), "nonlinear limb expression");
                (z, term(f, *k))
            }
            AddE(z, x, y) => {
                let (mut c, mut ts) = values[&x.idx].clone();
                let (d, us) = values[&y.idx].clone();
                c += d;
                for (i, v) in us {
                    *ts.entry(i).or_insert(EF::ZERO) += v;
                }
                (z, (c, ts))
            }
            AssertEqE(x, y) => {
                equalities.push((x.idx, y.idx));
                continue;
            }
            _ => panic!("unsupported extension instruction {op:?}"),
        };
        assert!(values.insert(z.idx, value).is_none());
    }
    (values, equalities)
}

fn combination(limbs: &[Reg]) -> Linear {
    let terms = limbs.iter().enumerate().map(|(i, x)| {
        (
            x.idx,
            <EF as BasedVectorSpace<KoalaBear>>::ith_basis_element(i).unwrap(),
        )
    });
    (EF::ZERO, terms.collect())
}

fn squeezed(state: [Reg; 16]) -> State {
    State {
        sponge_state: state,
        input_buffer: vec![],
        output_buffer: state[..8].to_vec(),
    }
}

fn draw(stage: RecursionProgramType) {
    let mut b = B::new(stage);
    let state: [Reg; 16] = array::from_fn(|_| b.uninit());
    let mut ch = squeezed(state);
    let x = ch.sample_ext(&mut b);
    assert!(ch
        .output_buffer
        .iter()
        .map(|r| r.idx)
        .eq(state[..3].iter().map(|r| r.idx)));
    // Samples are popped from the end. The first one is the constant coefficient.
    let limbs: Vec<Reg> = state[3..8].iter().rev().copied().collect();
    let (values, equalities) = linear(&b.into_operations().vec);
    assert!(equalities.is_empty());
    assert_eq!(values[&x.idx], combination(&limbs));
}

fn absorb(stage: RecursionProgramType) {
    let compress = matches!(stage, RecursionProgramType::Compress);
    let mut b = B::new(stage);
    let state: [Reg; 16] = array::from_fn(|_| b.uninit());
    let x: E = b.uninit();
    let mut ch = squeezed(state);
    crate::logup_gkr::observe_ext_element::<InnerConfig, _>(&mut b, &mut ch, x);
    let ops = b.into_operations().vec;
    let (limbs, rest) = match ops.split_first() {
        Some((DslIr::CircuitV2Ext2Felt(limbs, y), rest)) if compress && y.idx == x.idx => {
            (limbs, rest)
        }
        Some((DslIr::CircuitExt2Felt(limbs, y), rest)) if !compress && y.idx == x.idx => {
            (limbs, rest)
        }
        op => panic!("unexpected limb instruction {op:?}"),
    };
    assert!(ch.output_buffer.is_empty());
    assert!(ch
        .input_buffer
        .iter()
        .map(|r| r.idx)
        .eq(limbs.iter().map(|r| r.idx)));
    // Compress constrains the limbs in the instruction itself.
    if compress {
        return assert!(rest.is_empty());
    }
    // Shrink constrains them by the reconstruction and reads each one as a single felt.
    let end = rest.len() - 3;
    assert!(super::sumcheck::limb_reads(&rest[end..], limbs).is_empty());
    let (values, equalities) = linear(&rest[..end]);
    let [(sum, target)] = equalities[..] else {
        panic!("missing reconstruction equality")
    };
    assert_eq!(target, x.idx);
    assert_eq!(values[&sum], combination(limbs));
}

fn names(bits: &[Reg]) -> BTreeMap<u32, String> {
    bits.iter()
        .enumerate()
        .map(|(i, x)| (x.idx, format!("b{i}")))
        .collect()
}

fn bits(stage: RecursionProgramType, n: usize) {
    let mut b = B::new(stage);
    let state: [Reg; 16] = array::from_fn(|_| b.uninit());
    let mut ch = squeezed(state);
    let out = ch.sample_bits(&mut b, n);
    let ops = b.into_operations().vec;
    let Some((DslIr::CircuitV2HintBitsF(hint, y), rest)) = ops.split_first() else {
        panic!("missing sampled bits")
    };
    assert_eq!((y.idx, hint.len()), (state[7].idx, 31));
    assert!(out
        .iter()
        .map(|r| r.idx)
        .eq(hint[..n].iter().map(|r| r.idx)));
    println!("BITS {n}");
    let mut map = names(hint);
    map.insert(y.idx, "x".into());
    bounds::print_ops(rest, map);
}

fn work(stage: RecursionProgramType, n: usize) {
    let kind = |op: &Op| std::mem::discriminant(op);
    let setup = |b: &mut B| {
        let state: [Reg; 16] = array::from_fn(|_| b.uninit());
        let witness: Reg = b.uninit();
        (squeezed(state), witness)
    };
    let mut b = B::new(stage);
    let (mut ch, witness) = setup(&mut b);
    let before = ch.clone();
    ch.check_witness(&mut b, n, witness);
    let ops = b.into_operations().vec;
    if n == 0 {
        assert!(ops.is_empty());
        assert!(before
            .output_buffer
            .iter()
            .map(|r| r.idx)
            .eq(ch.output_buffer.iter().map(|r| r.idx)));
        return assert!(ch.input_buffer.is_empty());
    }
    // The same requests on a fresh builder allocate the same registers.
    let mut b = B::new(stage);
    let (mut other, witness) = setup(&mut b);
    CanObserveVariable::observe(&mut other, &mut b, witness);
    let y: Reg = CanSampleVariable::sample(&mut other, &mut b);
    let prefix = b.into_operations().vec;
    let (left, right) = ops.split_at(prefix.len());
    assert!(left.iter().map(kind).eq(prefix.iter().map(kind)));
    let Some((DslIr::CircuitV2HintBitsF(hint, x), rest)) = right.split_first() else {
        panic!("missing work bits")
    };
    assert_eq!((x.idx, hint.len()), (y.idx, 31));
    println!("WORK {n}");
    let mut map = names(hint);
    map.insert(x.idx, "x".into());
    bounds::print_ops(rest, map);
}

pub(super) fn run() {
    println!("-- ENCODING MODULE");
    for compress in [true, false] {
        let stage = || {
            if compress {
                RecursionProgramType::Compress
            } else {
                RecursionProgramType::Shrink
            }
        };
        draw(stage());
        absorb(stage());
        work(stage(), 0);
        for n in [0, 1, 22, 31] {
            bits(stage(), n);
        }
        for n in [1, 22] {
            work(stage(), n);
        }
    }
    eprintln!("PASS extension limbs in observation and sampling order on both stages");
}
