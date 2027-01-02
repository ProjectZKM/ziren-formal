// Run the pinned loop with fresh rows and snapshot its accumulator after each iteration.
use super::*;
use crate::machine::compress_jagged::assert_digests_kept_without_execution;
use std::array;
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
    unreachable!("replaced by recursion-slice before compilation")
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
    assert!(ops.len() >= expected.len(), "truncated decomposition");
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
    let count = ops.len();
    let mut lines = Vec::new();
    let mut bind = |x: Reg, label: String| lines.push(format!("in {} {label}", x.idx));
    if let Some(a) = prior {
        for (i, x) in a.as_array().into_iter().take(240).enumerate() {
            if !COL.vk_root.contains(&i) && i != COL.is_complete {
                bind(x, format!("a{i}"));
            }
        }
    }
    for (i, x) in current.as_array().into_iter().enumerate() {
        bind(x, format!("b{i}"));
    }
    for (i, x) in root.into_iter().enumerate() {
        bind(x, format!("k{i}"));
    }
    bind(flag, "flag".to_string());
    // Initial accumulator constants precede the first digest.
    while ops.len() > 16 && matches!(ops[16], ImmF(..)) {
        assert!(matches!(ops[0], ImmF(..)));
        lines.push(builder_ir::instruction(&ops[0]));
        ops = &ops[1..];
    }
    let start = ops.len();
    let (slots, digest) = sponge::read(&mut ops, current);
    assert!(
        slots.into_iter().eq(0..240),
        "unsupported child digest input"
    );
    lines.push(format!(
        "hash {} {}",
        start - ops.len(),
        digest.map(|r| r.idx.to_string()).join(" ")
    ));
    while let Some((op, rest)) = ops.split_first() {
        if matches!(op, CircuitV2HintBitsF(..)) {
            let start = ops.len();
            let (x, n) = bits(&mut ops);
            lines.push(format!("bits {} {n} {}", start - ops.len(), x.idx));
        } else {
            lines.push(builder_ir::instruction(op));
            ops = rest;
        }
    }
    for (i, x) in output.as_array().into_iter().take(240).enumerate() {
        lines.push(format!("out {i} {}", x.idx));
    }
    lines.push(format!("end {count}"));
    lines
}

pub(super) fn run() {
    trace(3);
}

pub(super) fn trace(children: usize) {
    let mut b = Builder::<InnerConfig>::new(RecursionProgramType::Compress);
    let inputs: Vec<[Reg; N]> = (0..children)
        .map(|_| array::from_fn(|_| b.uninit()))
        .collect();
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
    println!("-- FOLD MODULE");
    for lines in &steps {
        println!("{}", lines.join("\n"));
    }
    eprintln!(
        "PASS Compose initial and repeated steps, {} instructions across {children} symbolic children",
        stream.len()
    );
}
