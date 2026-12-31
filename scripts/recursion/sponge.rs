use super::*;
type Op = DslIr<InnerConfig>;
fn zero(ops: &mut &[Op]) -> Reg {
    let (op, rest) = ops.split_first().unwrap();
    *ops = rest;
    match op {
        Op::ImmF(x, k) if *k == KoalaBear::ZERO => *x,
        _ => panic!("expected zero, found {op:?}"),
    }
}

// Recognize a padding-free sponge by its register flow. The first eight
// lanes take successive row words. All untouched lanes must carry over.
pub(super) fn read(ops: &mut &[Op], row: &Row) -> (Vec<usize>, [Reg; 8]) {
    let mut state: [Reg; 16] = std::array::from_fn(|_| zero(ops));
    let mut lanes = Vec::new();
    let mut rate = 8;
    while let Some((Op::CircuitV2Poseidon2PermuteKoalaBear(data), rest)) = ops.split_first() {
        assert_eq!(rate, 8, "short block before the end");
        let (out, input) = **data;
        rate = (0..8).take_while(|&i| input[i].idx != state[i].idx).count();
        assert!(rate > 0);
        for i in rate..16 {
            assert_eq!(input[i].idx, state[i].idx);
        }
        lanes.extend(input[..rate].iter().map(|&r| slot(row, r)));
        state = out;
        *ops = rest;
    }
    assert!(!lanes.is_empty());
    (lanes, state[..8].try_into().unwrap())
}
