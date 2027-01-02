//! The program shapes that the pinned prover enumerates for its verifying keys
//! (`ZKMProofShape::generate_all` in `crates/prover/src/shapes.rs`). The prover crate is not a
//! dependency of the recursion circuit, so `equations.py` cuts the enumeration of the Normalize
//! classes and of the global rounds from the pinned source into this program.
use std::collections::BTreeSet;

use p3_koala_bear::KoalaBear;
use zkm_core_machine::MipsAir;
use zkm_pcs::{koala_bear_poseidon2::KoalaBearPoseidon2, StarkMachine};
use zkm_recursion_circuit::machine::ZKMGlobalRoundShape;

type CoreMachine = StarkMachine<KoalaBearPoseidon2, MipsAir<KoalaBear>>;

// The enumeration, cut from the pinned prover by `equations.py`.
include!("enumeration.rs");

/// Write one line for each Normalize class that the prover enumerates, with its chips and the
/// blocks of its three rounds, one for the class of each chip set at `rows` rows per chip, which
/// the programs of `equations.rs` verify, and one for each global round.
pub fn write(path: &std::path::Path, rows: usize) {
    let core = MipsAir::<KoalaBear>::machine(KoalaBearPoseidon2::default());
    let mut out = String::new();
    let mut line = |tag: &str, shape: &[(String, usize)]| {
        let (chips, prep, global, main) = normalize_class(&core, shape);
        let chips: Vec<&str> = chips.iter().map(|x| x.as_str()).collect();
        out += &format!("{tag} {} {prep} {global} {main}\n", chips.join(","));
    };
    for shape in generate_normalize(&core) {
        line("normalize", &shape);
    }
    for set in zkm_core_machine::cluster::ShardClusters::<KoalaBear>::new().committed_chip_sets(&core) {
        let shape: Vec<(String, usize)> = set.into_iter().map(|c| (c, rows)).collect();
        line("verified", &shape);
    }
    for s in generate_global_rounds(&core) {
        let chips: Vec<&str> = s.chips.iter().map(|x| x.as_str()).collect();
        out += &format!("global {} {} {}\n", chips.join(","), s.blocks, s.rounds);
    }
    std::fs::write(path, out).unwrap();
}
