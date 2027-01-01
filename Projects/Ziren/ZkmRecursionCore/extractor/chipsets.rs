//! Build the recursion programs on dummy proofs with the recorded verifier and compare the
//! chips, lookups and constraints that it covers with those of the native verifier for the
//! same proof: the chips that the pinned `StarkMachine::shard_chips_named` selects, in name
//! order, with every sent and received lookup and every constraint of their `eval`.
use std::sync::Mutex;

use p3_air::{Air, SymbolicAirBuilder};
use p3_koala_bear::KoalaBear;
use zkm_core_machine::{cluster::ShardClusters, MipsAir};
use zkm_pcs::{
    air::{capture_machine_constraints, GlobalView, MachineAir},
    koala_bear_poseidon2::{KoalaBearPoseidon2, KoalaBearPoseidon2Compress},
    shape::OrderedShape,
    shard_level::shard_proof::JaggedShardProof,
    Chip, InnerChallenge, StarkGenericConfig, StarkMachine,
};
use zkm_primitives::types::RecursionProgramType;
use zkm_recursion_circuit::{
    formal_log::{take, Event},
    machine::{
        global_jagged::verify_global_round_jagged, verify_compress_jagged, verify_core_jagged,
        verify_deferred_jagged, verify_wrap_jagged, PublicValuesOutputDigest,
        ZKMCompressWithVkeyShape, ZKMCompressWitnessValues, ZKMCoreWitnessValues,
        ZKMDeferredShape, ZKMDeferredWitnessValues, ZKMGlobalRoundShape,
        ZKMGlobalRoundWitnessValues, ZKMWrapWitnessValues,
    },
    witness::Witnessable,
    WrapConfig,
};
use zkm_recursion_compiler::{config::InnerConfig, ir::Builder};
use zkm_recursion_core::{
    machine::RecursionAir, shape::RecursionShapeConfig, VK_MERKLE_TREE_HEIGHT,
};

type F = KoalaBear;
type Air3 = RecursionAir<F, 3>;
type Proof = JaggedShardProof<F, InnerChallenge>;

/// What the native verifier covers for the chips `chips`, in the order of the recursive one.
fn expected<A>(chips: &[&Chip<F, A>]) -> Vec<Event>
where
    A: MachineAir<F> + Air<SymbolicAirBuilder<F>>,
{
    let observed = chips.iter().map(|c| Event::Observe(c.name()));
    let lookups = chips.iter().flat_map(|c| {
        let entry = |send: bool| {
            move |l: &zkm_pcs::Lookup<F>| {
                Event::Lookup(c.name(), send, l.argument_index(), l.values.len())
            }
        };
        c.sends().iter().map(entry(true)).chain(c.receives().iter().map(entry(false)))
    });
    let folds = chips.iter().flat_map(|c| {
        let n = capture_machine_constraints(&c.air).base_constraints().len();
        [true, false].map(|zero_row| Event::Fold(c.name(), zero_row, n))
    });
    observed.chain(lookups).chain(folds).collect()
}

fn selected<SC, A>(machine: &StarkMachine<SC, A>, proofs: &[&Proof]) -> Vec<Event>
where
    SC: StarkGenericConfig<Val = F>,
    A: MachineAir<F> + Air<SymbolicAirBuilder<F>>,
{
    let mut out = vec![];
    for proof in proofs {
        let chips: Vec<_> = machine.shard_chips_named(&proof.chip_heights).collect();
        assert_eq!(chips.len(), proof.chip_heights.len(), "a height for an unknown chip");
        out.extend(expected(&chips));
    }
    out
}

fn compare(name: &str, expected: &[Event]) {
    let found = take();
    if let Some(i) = (0..found.len().max(expected.len())).find(|i| found.get(*i) != expected.get(*i))
    {
        panic!(
            "{name} covers {:?} where the native verifier covers {:?}",
            found.get(i),
            expected.get(i)
        );
    }
}

fn normalize(machine: &StarkMachine<KoalaBearPoseidon2, MipsAir<F>>, chips: &[String]) {
    let rows: Vec<(String, usize)> = chips.iter().map(|c| (c.clone(), 32)).collect();
    let input = ZKMCoreWitnessValues::dummy_rows(machine, &rows, false);
    let proofs: Vec<&Proof> = input.shard_proofs.iter().collect();
    assert_eq!(proofs[0].chip_heights.len(), chips.len());
    let mut b = Builder::<InnerConfig>::new(RecursionProgramType::Core);
    let variable = input.read(&mut b);
    take();
    verify_core_jagged::<InnerConfig, KoalaBearPoseidon2, MipsAir<F>>(
        &mut b,
        variable,
        machine,
        machine.max_log_row_count(),
    );
    compare("Normalize", &selected(machine, &proofs));
}

fn global_round(machine: &StarkMachine<KoalaBearPoseidon2, MipsAir<F>>, shape: &ZKMGlobalRoundShape) {
    let input = ZKMGlobalRoundWitnessValues::dummy(machine, shape);
    let mut b = Builder::<InnerConfig>::new(RecursionProgramType::Core);
    let variable = input.read(&mut b);
    take();
    verify_global_round_jagged::<InnerConfig, KoalaBearPoseidon2, MipsAir<F>>(
        &mut b,
        variable,
        machine,
        machine.max_log_row_count(),
    );
    let views: Vec<Chip<F, GlobalView<MipsAir<F>>>> =
        (0..shape.rounds).flat_map(|slot| machine.global_views(slot)).collect();
    let mut chosen: Vec<&Chip<F, _>> = views
        .iter()
        .filter(|v| shape.chips.contains(GlobalView::<MipsAir<F>>::chip_name(&v.name())))
        .collect();
    assert_eq!(chosen.len(), shape.rounds * shape.chips.len());
    // The native verifier takes the views in the order of the rounds, whose chips are in
    // name order, and a view's name starts with its slot.
    chosen.sort_by_key(|v| v.name());
    compare("GlobalRound", &expected(&chosen));
}

fn children(arity: usize) -> ZKMCompressWithVkeyShape {
    let config = RecursionShapeConfig::<F, Air3>::default();
    let mut shapes: Vec<OrderedShape> = config.get_all_shape_combinations(arity).next().unwrap();
    for s in shapes.iter_mut() {
        s.inner.sort();
    }
    ZKMCompressWithVkeyShape {
        compress_shape: shapes.into(),
        merkle_tree_height: VK_MERKLE_TREE_HEIGHT,
    }
}

fn compose(arity: usize) {
    let machine = Air3::compress_machine(KoalaBearPoseidon2::default());
    let input = ZKMCompressWitnessValues::dummy::<Air3>(&machine, &children(arity));
    let proofs: Vec<&Proof> = input.vks_and_proofs.iter().map(|x| &x.1).collect();
    assert_eq!(proofs.len(), arity);
    let mut b = Builder::<InnerConfig>::new(RecursionProgramType::Compress);
    let variable = input.read(&mut b);
    take();
    verify_compress_jagged::<InnerConfig, KoalaBearPoseidon2, Air3>(
        &mut b,
        variable,
        &machine,
        true,
        PublicValuesOutputDigest::Reduce,
        machine.max_log_row_count(),
    );
    compare("Compose", &selected(&machine, &proofs));
}

fn deferred(arity: usize) {
    let machine = Air3::compress_machine(KoalaBearPoseidon2Compress::default());
    let shape = ZKMDeferredShape::new(children(arity).compress_shape, VK_MERKLE_TREE_HEIGHT);
    let input = ZKMDeferredWitnessValues::dummy::<Air3>(&machine, &shape);
    let proofs: Vec<&Proof> = input.vks_and_proofs.iter().map(|x| &x.1).collect();
    assert_eq!(proofs.len(), arity);
    let mut b = Builder::<InnerConfig>::new(RecursionProgramType::Deferred);
    let variable = input.read(&mut b);
    take();
    verify_deferred_jagged::<InnerConfig, KoalaBearPoseidon2Compress, Air3>(
        &mut b,
        variable,
        &machine,
        machine.max_log_row_count(),
        true,
    );
    compare("Deferred", &selected(&machine, &proofs));
}

fn shrink() {
    let machine = Air3::compress_machine(KoalaBearPoseidon2Compress::default());
    let input = ZKMWrapWitnessValues::dummy::<Air3>(&machine, &children(1));
    let proofs = [&input.vks_and_proofs[0].1];
    let mut b = Builder::<InnerConfig>::new(RecursionProgramType::Shrink);
    let variable = input.read(&mut b);
    take();
    verify_wrap_jagged::<InnerConfig, KoalaBearPoseidon2Compress, Air3>(
        &mut b,
        variable,
        &machine,
        true,
        machine.max_log_row_count(),
        PublicValuesOutputDigest::Reduce,
    );
    compare("Shrink", &selected(&machine, &proofs));
}

fn wrap() {
    let machine = Air3::shrink_machine(KoalaBearPoseidon2Compress::default());
    let rows: Vec<(String, usize)> = Air3::shrink_shape().clone_into_hash_map().into_iter().collect();
    let shape = ZKMCompressWithVkeyShape {
        compress_shape: vec![OrderedShape::from_rows(&rows)].into(),
        merkle_tree_height: VK_MERKLE_TREE_HEIGHT,
    };
    let input = ZKMWrapWitnessValues::dummy::<Air3>(&machine, &shape);
    let proofs = [&input.vks_and_proofs[0].1];
    let mut b = Builder::<WrapConfig>::new(RecursionProgramType::Wrap);
    let variable = input.read(&mut b);
    take();
    verify_wrap_jagged::<WrapConfig, KoalaBearPoseidon2Compress, Air3>(
        &mut b,
        variable,
        &machine,
        true,
        machine.max_log_row_count(),
        PublicValuesOutputDigest::ReduceToRoot,
    );
    compare("Wrap", &selected(&machine, &proofs));
}

fn main() {
    let core = MipsAir::<F>::machine(KoalaBearPoseidon2::default());
    let sets: Vec<Vec<String>> = ShardClusters::<F>::new()
        .committed_chip_sets(&core)
        .into_iter()
        .map(|set| set.into_iter().collect())
        .collect();
    let mut covered: Vec<String> = sets.iter().flatten().cloned().collect();
    covered.sort();
    covered.dedup();
    let missing: Vec<String> =
        core.chips().iter().map(|c| c.name()).filter(|n| !covered.contains(n)).collect();
    assert!(missing.is_empty(), "no chip set of a shard holds {missing:?}");
    let mut families: Vec<_> = core.global_families().to_vec();
    families.sort();
    families.dedup();
    let blocks = zkm_pcs::jagged::GLOBAL_ROUND_PIN_BLOCKS;
    let mut rounds = vec![];
    for chips in families {
        for n in 1..=core.max_global_rounds_per_proof(&chips, blocks) {
            rounds.push(ZKMGlobalRoundShape { chips: chips.clone(), blocks, rounds: n });
        }
    }

    let next = Mutex::new(0);
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get()).min(16);
    std::thread::scope(|scope| {
        for _ in 0..workers {
            std::thread::Builder::new()
                .stack_size(1 << 30)
                .spawn_scoped(scope, || {
                    let core = MipsAir::<F>::machine(KoalaBearPoseidon2::default());
                    loop {
                        let i = {
                            let mut next = next.lock().unwrap();
                            *next += 1;
                            *next - 1
                        };
                        match i {
                            0..=2 => compose(i + 1),
                            3..=5 => deferred(i - 2),
                            6 => shrink(),
                            7 => wrap(),
                            _ if i - 8 < sets.len() => normalize(&core, &sets[i - 8]),
                            _ => match rounds.get(i - 8 - sets.len()) {
                                Some(shape) => global_round(&core, shape),
                                None => break,
                            },
                        }
                    }
                })
                .unwrap();
        }
    });
    eprintln!(
        "PASS Normalize on {} chip sets, GlobalRound on {} shapes, Compose and Deferred on one to \
         three proofs, Shrink and Wrap cover the chips, lookups and constraints of the native \
         verifier",
        sets.len(),
        rounds.len()
    );
}
