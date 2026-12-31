use super::*;
use crate::{
    machine::{ZKMMerkleProofVerifier, ZKMMerkleProofWitnessVariable},
    stark::MerkleProofVariable,
};
use std::array;
use zkm_pcs::koala_bear_poseidon2::KoalaBearPoseidon2Compress;

type Word = [Reg; 8];
type Op = DslIr<InnerConfig>;

fn equalities(ops: &mut &[Op], a: Word, b: Word) {
    for (x, y) in a.into_iter().zip(b) {
        let Some((Op::AssertEqF(u, v), rest)) = ops.split_first() else {
            panic!("missing key equality")
        };
        assert_eq!((u.idx, v.idx), (x.idx, y.idx));
        *ops = rest;
    }
}

fn trace<SC>(stage: RecursionProgramType, depths: &[usize], enabled: bool) -> bool
where
    SC: KoalaBearFriParametersVariable<
        InnerConfig,
        Val = zkm_pcs::InnerVal,
        Challenge = zkm_pcs::InnerChallenge,
        DigestVariable = Word,
    >,
{
    let mut b = Builder::<InnerConfig>::new(stage);
    let mut fresh = || array::from_fn(|_| b.uninit());
    let root = fresh();
    let keys: Vec<Word> = depths.iter().map(|_| fresh()).collect();
    let values: Vec<Word> = depths.iter().map(|_| fresh()).collect();
    let mut paths = Vec::new();
    let mut proofs = Vec::new();
    for &n in depths {
        let index: Vec<Reg> = (0..n).map(|_| b.uninit()).collect();
        let path: Vec<Word> = (0..n).map(|_| array::from_fn(|_| b.uninit())).collect();
        proofs.push(MerkleProofVariable {
            index: index.clone(),
            path: path.clone(),
        });
        paths.push((index, path));
    }
    ZKMMerkleProofVerifier::<InnerConfig, SC>::verify(
        &mut b,
        keys.clone(),
        ZKMMerkleProofWitnessVariable {
            vk_merkle_proofs: proofs,
            values: values.clone(),
            root,
        },
        enabled,
    );
    let stream = b.into_operations().vec;
    let mut ops = stream.as_slice();
    let mut result = None;
    for ((index, path), (leaf, key)) in paths.into_iter().zip(values.into_iter().zip(keys)) {
        let mut acc = leaf;
        for (sibling, bit) in path.into_iter().zip(index.into_iter().rev()) {
            let mut inputs = [0u32; 16];
            for i in 0..8 {
                let Some((Op::Select(selector, l, r, x, y), rest)) = ops.split_first() else {
                    panic!("missing select")
                };
                assert_eq!(
                    (selector.idx, x.idx, y.idx),
                    (bit.idx, acc[i].idx, sibling[i].idx)
                );
                inputs[i] = l.idx;
                inputs[i + 8] = r.idx;
                ops = rest;
            }
            let Some((Op::CircuitV2Poseidon2PermuteKoalaBear(pair), rest)) = ops.split_first()
            else {
                panic!("missing compression")
            };
            assert_eq!(pair.1.map(|r| r.idx), inputs);
            acc = pair.0[..8].try_into().unwrap();
            ops = rest;
        }
        equalities(&mut ops, acc, root);
        let Some(Op::AssertEqF(x, _)) = ops.first() else {
            panic!("missing leaf comparison")
        };
        let compare_key = x.idx == key[0].idx;
        equalities(&mut ops, if compare_key { key } else { leaf }, leaf);
        assert_eq!(*result.get_or_insert(compare_key), compare_key);
    }
    assert!(ops.is_empty());
    result.unwrap()
}

pub(super) fn run() {
    println!("-- KEY MODULE");
    for enabled in [true, false] {
        let depths = [0, 1, 3, 7];
        let compare = trace::<KoalaBearPoseidon2>(RecursionProgramType::Compress, &depths, enabled);
        assert_eq!(
            compare,
            trace::<KoalaBearPoseidon2Compress>(RecursionProgramType::Shrink, &depths, enabled)
        );
        println!(
            "  | {enabled} => {}",
            if compare { "expected" } else { "value" }
        );
    }
    eprintln!("PASS key paths, Compose and Shrink rings, both switches and depths 0, 1, 3, 7");
}
