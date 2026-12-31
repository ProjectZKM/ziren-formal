// Run the pinned loop with fresh rows and snapshot its accumulator after each iteration.
use super::*;
use std::{array, collections::BTreeMap};
use zkm_pcs::{
    air::{POSEIDON_NUM_WORDS, PV_DIGEST_NUM_WORDS},
    Word, DIGEST_SIZE,
};
use zkm_recursion_core::air::RECURSIVE_PROOF_NUM_PV_ELTS;

type Op = DslIr<InnerConfig>;

fn fold<C, SC>(
    builder: &mut Builder<C>,
    vks_and_proofs: Vec<Vec<Reg>>,
    vk_root: [Reg; 8],
    is_complete: Reg,
) -> Vec<(usize, Row)>
where
    C: CircuitConfig<F = zkm_pcs::InnerVal, EF = zkm_pcs::InnerChallenge>,
    SC: KoalaBearFriParametersVariable<C, Val = KoalaBear, DigestVariable = [Reg; 8]>
        + FieldHasherVariable<C>,
{
    let mut snapshots = Vec::new();
    // @init
    let _verify_pubvals = vks_and_proofs;
    for (_i, public_values) in _verify_pubvals.into_iter().enumerate() {
        // @loop
        {
            let mut snapshot = *_compress_public_values;
            let _compress_public_values = &mut snapshot;
            // @snapshot
            snapshots.push((builder.get_mut_operations().vec.len(), snapshot));
        }
    }
    snapshots
}

// Recognize the exact bit decomposition gadget by replaying the pinned
// implementation with the same register indices, including the high zero bits.
fn bits(ops: &mut &[Op]) -> (Reg, usize) {
    let Op::CircuitV2HintBitsF(words, input) = &ops[0] else {
        unreachable!()
    };
    let mut b = Builder::<InnerConfig>::new(RecursionProgramType::Compress);
    let first: Reg = b.uninit();
    for _ in first.idx + 1..words[0].idx {
        let _: Reg = b.uninit();
    }
    let bits = InnerConfig::num2bits(&mut b, *input, words.len());
    let mut count = words.len();
    if count == 31 {
        count = zkm_core_machine::mips::MAX_LOG_NUMBER_OF_SHARDS;
        for bit in bits.into_iter().skip(count) {
            InnerConfig::assert_bit_zero(&mut b, bit);
        }
    }
    let expected = b.into_operations().vec;
    for (a, b) in ops.iter().zip(&expected) {
        use DslIr::*;
        let same = match (a, b) {
            (CircuitV2HintBitsF(v, x), CircuitV2HintBitsF(w, y)) => {
                x.idx == y.idx && v.iter().map(|r| r.idx).eq(w.iter().map(|r| r.idx))
            }
            (SubFI(a, b, k), SubFI(x, y, t))
            | (MulFI(a, b, k), MulFI(x, y, t))
            | (AddFI(a, b, k), AddFI(x, y, t)) => (a.idx, b.idx, k) == (x.idx, y.idx, t),
            (AddF(a, b, c), AddF(x, y, z)) | (MulF(a, b, c), MulF(x, y, z)) => {
                (a.idx, b.idx, c.idx) == (x.idx, y.idx, z.idx)
            }
            (AssertEqF(a, b), AssertEqF(x, y)) => (a.idx, b.idx) == (x.idx, y.idx),
            (AssertEqFI(a, k), AssertEqFI(x, t)) => (a.idx, k) == (x.idx, t),
            _ => false,
        };
        assert!(same, "unexpected bits instruction {a:?}, expected {b:?}");
    }
    *ops = &ops[expected.len()..];
    (*input, count)
}

fn step(
    mut ops: &[Op],
    prior: Option<Row>,
    current: &Row,
    root: [Reg; 8],
    flag: Reg,
    output: Row,
) -> Vec<String> {
    use DslIr::*;
    let mut names = BTreeMap::new();
    let mut bind = |x: Reg, v| assert!(names.insert(x.idx, v).is_none(), "alias {x:?}");
    if let Some(a) = prior {
        for (i, x) in a.as_array().into_iter().take(240).enumerate() {
            if !COL.vk_root.contains(&i) && i != COL.is_complete {
                bind(x, format!("a{i}"));
            }
        }
    } else {
        for _ in 0..7 {
            let Some((ImmF(x, k), rest)) = ops.split_first() else {
                panic!("missing initialization")
            };
            assert_eq!(*k, KoalaBear::ZERO);
            bind(*x, "0".to_string());
            ops = rest;
        }
    }
    for (i, x) in current.as_array().into_iter().enumerate() {
        bind(x, format!("b{i}"));
    }
    for (i, x) in root.into_iter().enumerate() {
        bind(x, format!("k{i}"));
    }
    bind(flag, "flag".to_string());
    let (words, digest) = shrink::sponge(&mut ops, current);
    let mut lines = vec![format!("hash {words}")];
    for (i, x) in digest.into_iter().enumerate() {
        bind(x, format!("d{i}"));
    }
    while let Some((op, rest)) = ops.split_first() {
        let read = |x: &Reg| names.get(&x.idx).unwrap_or_else(|| panic!("unknown {x:?}"));
        if matches!(op, CircuitV2HintBitsF(..)) {
            let (x, n) = bits(&mut ops);
            lines.push(format!("bits {n} {}", read(&x)));
            continue;
        }
        ops = rest;
        let (z, expr) = match op {
            AddF(z, x, y) => (z, format!("({} + {})", read(x), read(y))),
            AddFI(z, x, y) => (z, format!("({} + {})", read(x), y.as_canonical_u32())),
            SubF(z, x, y) => (z, format!("({} - {})", read(x), read(y))),
            MulF(z, x, y) => (z, format!("({} * {})", read(x), read(y))),
            SubFIN(z, x, y) => (z, format!("({} - {})", x.as_canonical_u32(), read(y))),
            ImmF(z, x) => (z, x.as_canonical_u32().to_string()),
            AssertEqF(x, y) => {
                lines.push(format!("eq {} = {}", read(x), read(y)));
                continue;
            }
            AssertEqFI(x, k) => {
                lines.push(format!("eq {} = {}", read(x), k.as_canonical_u32()));
                continue;
            }
            _ => panic!("unsupported fold instruction {op:?}"),
        };
        assert!(names.insert(z.idx, expr).is_none());
    }
    for (i, x) in output.as_array().into_iter().take(240).enumerate() {
        lines.push(format!("out {i} {}", names[&x.idx]));
    }
    lines
}

pub(super) fn run() {
    let mut b = Builder::<InnerConfig>::new(RecursionProgramType::Compress);
    let inputs: [[Reg; N]; 3] = array::from_fn(|_| array::from_fn(|_| b.uninit()));
    let key = array::from_fn(|_| b.uninit());
    let flag = b.uninit();
    let snapshots = fold::<_, KoalaBearPoseidon2>(
        &mut b,
        inputs.iter().map(|p| p.to_vec()).collect(),
        key,
        flag,
    );
    let stream = b.into_operations().vec;
    let mut cursor = 0;
    let mut prev = None;
    let mut steps = Vec::new();
    assert_eq!(snapshots.len(), inputs.len());
    for (input, (end, p)) in inputs.iter().zip(snapshots) {
        steps.push(step(
            &stream[cursor..end],
            prev,
            input.as_slice().borrow(),
            key,
            flag,
            p,
        ));
        cursor = end;
        prev = Some(p);
    }
    assert_eq!(cursor, stream.len());
    assert_eq!(steps[1], steps[2]);
    println!("-- FOLD MODULE");
    for lines in &steps[..2] {
        println!("{}\nEND", lines.join("\n"));
    }
    eprintln!(
        "PASS Compose initial and repeated steps, {} instructions across three symbolic children",
        stream.len()
    );
}
