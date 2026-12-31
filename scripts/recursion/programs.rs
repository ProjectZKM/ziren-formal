// Check which key and public-value registers enter the child transcript.
use super::*;
use crate::{challenger::DuplexChallengerVariable, VerifyingKeyVariable};
use std::{array, cell::RefCell};
use zkm_pcs::koala_bear_poseidon2::KoalaBearPoseidon2Compress;

thread_local! {
    static OBSERVED: RefCell<Vec<u32>> = const { RefCell::new(Vec::new()) };
}

pub(crate) fn observe(id: u32) {
    OBSERVED.with_borrow_mut(|trace| trace.push(id));
}

struct Machine(usize);
impl Machine {
    fn num_pv_elts(&self) -> usize {
        self.0
    }
}

fn prefix<SC>(stage: RecursionProgramType, n: usize, compose: bool)
where
    SC: KoalaBearFriParametersVariable<InnerConfig, Val = KoalaBear, DigestVariable = [Reg; 8]>,
{
    let mut b = Builder::<InnerConfig>::new(stage);
    let builder = &mut b;
    let slots: [Reg; N] = array::from_fn(|_| builder.uninit());
    let vk_legacy = VerifyingKeyVariable::<InnerConfig, SC> {
        commitment: slots[..8].try_into().unwrap(),
        pc_start: slots[8],
        chip_information: Vec::new(),
        chip_ordering: Default::default(),
        prep_name_width_hash_inputs: Vec::new(),
    };
    let hash = vk_legacy.hash(builder);
    let mut ops = builder.get_mut_operations().vec.as_slice();
    let (words, result) = shrink::sponge(&mut ops, slots.as_slice().borrow());
    assert!(ops.is_empty());
    assert_eq!(words, "slice p 0 9");
    assert_eq!(hash.map(|r| r.idx), result.map(|r| r.idx));

    let machine = Machine(n);
    let public_values: Vec<Reg> = (0..N).map(|_| builder.uninit()).collect();
    let main = array::from_fn(|_| builder.uninit());
    let mut challenger = DuplexChallengerVariable::<InnerConfig>::new(builder);
    if compose {
        let _pubvals_for_aggregate = public_values.clone();
        let mut _challenger = challenger;
        // @compose_prefix
        challenger = _challenger;
    } else {
        let public_values_raw = public_values.clone();
        // @shrink_prefix
    }
    crate::shard::observe_shard_prologue::<InnerConfig, _>(
        builder,
        &mut challenger,
        0,
        &public_values,
        &[],
        &main,
        &[],
        None,
    );
    let events = OBSERVED.take();
    let ops = builder.get_mut_operations().vec.as_slice();
    let literal_zero = |r: u32| {
        ops.iter()
            .any(|op| matches!(op, DslIr::ImmF(x,k) if x.idx == r && *k == KoalaBear::ZERO))
    };
    assert!(literal_zero(events[9]));
    assert!(literal_zero(*events.last().unwrap())); // zero chips in this probe
    let expected: Vec<u32> = slots[..9]
        .iter()
        .map(|r| r.idx)
        .chain([events[9]])
        .chain(public_values[..n].iter().map(|r| r.idx))
        .chain(public_values.iter().map(|r| r.idx))
        .chain(main.iter().map(|r| r.idx))
        .collect();
    assert_eq!(&events[..events.len() - 1], expected);
}

pub(super) fn run() {
    for n in [0, 8, N] {
        prefix::<KoalaBearPoseidon2>(RecursionProgramType::Compress, n, true);
        prefix::<KoalaBearPoseidon2Compress>(RecursionProgramType::Shrink, n, false);
    }
    eprintln!("PASS key hash and transcript prefix, Compose and Shrink, lengths 0, 8 and {N}");
}
