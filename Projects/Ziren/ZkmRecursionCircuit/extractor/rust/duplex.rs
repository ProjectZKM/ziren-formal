use super::*;
use crate::challenger::{CanObserveVariable, CanSampleVariable, DuplexChallengerVariable};
use std::array;

type State = DuplexChallengerVariable<InnerConfig>;

fn transition(n: usize, m: usize, absorb: bool) {
    let mut builder = Builder::<InnerConfig>::new(RecursionProgramType::Compress);
    let state: [Reg; 16] = array::from_fn(|_| builder.uninit());
    let mut input: Vec<Reg> = (0..n).map(|_| builder.uninit()).collect();
    let mut output: Vec<Reg> = state[..m].to_vec();
    let mut ch = State {
        sponge_state: state,
        input_buffer: input.clone(),
        output_buffer: output.clone(),
    };
    let sample: Option<Reg> = if absorb {
        let x: Reg = builder.uninit();
        ch.observe(&mut builder, x);
        input.push(x);
        output.clear();
        None
    } else {
        Some(CanSampleVariable::sample(&mut ch, &mut builder))
    };
    let stream = builder.into_operations().vec;
    let mut ops = stream.as_slice();
    let mut expected = state;
    if (absorb && n == 7) || (!absorb && (n > 0 || m == 0)) {
        let len = input.len();
        if len != 0 {
            expected[..len].copy_from_slice(&input);
            for r in &mut expected[len..8] {
                let Some((DslIr::ImmF(x, v), rest)) = ops.split_first() else {
                    panic!("missing padding")
                };
                assert_eq!(*v, KoalaBear::ZERO);
                *r = *x;
                ops = rest;
            }
            let Some((DslIr::AddFI(x, y, v), rest)) = ops.split_first() else {
                panic!("missing length")
            };
            assert_eq!((y.idx, v.as_canonical_u32()), (state[8].idx, len as u32));
            let Some((DslIr::AddFI(dst, src, zero), rest)) = rest.split_first() else {
                panic!("missing evaluation register")
            };
            assert_eq!((src.idx, *zero), (x.idx, KoalaBear::ZERO));
            expected[8] = *dst;
            ops = rest;
        }
        let Some((DslIr::CircuitV2Poseidon2PermuteKoalaBear(pair), rest)) = ops.split_first()
        else {
            panic!("missing permutation, next instruction {:?}", ops.first())
        };
        assert_eq!(pair.1.map(|r| r.idx), expected.map(|r| r.idx));
        expected = pair.0;
        ops = rest;
        input.clear();
        output = expected[..8].to_vec();
    }
    assert!(ops.is_empty());
    if let Some(x) = sample {
        assert_eq!(x.idx, output.pop().unwrap().idx);
    }
    assert_eq!(expected.map(|r| r.idx), ch.sponge_state.map(|r| r.idx));
    for (left, right) in [(input, ch.input_buffer), (output, ch.output_buffer)] {
        assert!(left.iter().map(|r| r.idx).eq(right.iter().map(|r| r.idx)));
    }
}

pub(super) fn run() {
    for absorb in [true, false] {
        for n in 0..8 {
            for m in 0..=8 {
                if n == 0 || m == 0 {
                    transition(n, m, absorb);
                }
            }
        }
    }
    eprintln!("PASS duplex observe and sample across 16 buffer shapes");
}
