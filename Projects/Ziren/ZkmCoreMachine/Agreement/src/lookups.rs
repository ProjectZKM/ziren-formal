//! Runs inside a temporary copy of the pinned `zkm-picus` crate as an example.
//! It prints every lookup of every chip of the core machine in the affine form that the
//! lookup argument evaluates, and the columns that the Picus extractor specializes.
//!
//! `CHIP name preprocessed main selectors real` starts a chip. A selector that has no module of
//! its own ends with `-`. Each of the lookups of the chip is a line
//! `direction place kind scope multiplicity value...`, where an affine form is
//! `constant;m3*7;p2*1` with the main columns `m` and the preprocessed columns `p`.
use p3_air::{BaseAir, PairCol, VirtualPairCol};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use zkm_core_machine::MipsAir;
use zkm_pcs::{
    air::{LookupScope, MachineAir},
    koala_bear_poseidon2::KoalaBearPoseidon2,
    Lookup,
};
use zkm_picus::{pcl::Felt, picus_builder::with_chosen_selectors};

fn affine(e: &VirtualPairCol<Felt>) -> String {
    let mut out = e.constant_term().as_canonical_u32().to_string();
    for (column, weight) in e.column_weights() {
        let (kind, i) = match column {
            PairCol::Preprocessed(i) => ('p', i),
            PairCol::Main(i) => ('m', i),
        };
        assert_ne!(*weight, Felt::ZERO);
        out += &format!(";{kind}{i}*{}", weight.as_canonical_u32());
    }
    out
}

fn lookups(direction: &str, place: &str, lookups: &[Lookup<Felt>]) {
    for l in lookups {
        let scope = match l.scope {
            LookupScope::Local => "local",
            LookupScope::Global => "global",
        };
        let values: Vec<_> = l.values.iter().map(affine).collect();
        println!(
            "{direction} {place} {} {scope} {} {}",
            l.kind as usize,
            affine(&l.multiplicity),
            values.join(" ")
        );
    }
}

fn main() {
    let machine = MipsAir::<Felt>::machine(KoalaBearPoseidon2::default());
    for chip in machine.chips() {
        let name = chip.name();
        let info = with_chosen_selectors(&name, chip.picus_info());
        let selectors: Vec<_> = info
            .selector_indices
            .iter()
            .map(|(i, s)| {
                let skipped = !chip.picus_selector_specialization_allowed(s);
                format!("{s}:{i}{}", if skipped { "-" } else { "" })
            })
            .collect();
        println!(
            "CHIP {name} {} {} [{}] {}",
            chip.preprocessed_width(),
            chip.width(),
            selectors.join(","),
            info.is_real_index.map_or("none".to_string(), |i| i.to_string())
        );
        lookups("send", "shard", chip.sends());
        lookups("receive", "shard", chip.receives());
        lookups("send", "deferred", &chip.deferred_sends);
        lookups("receive", "deferred", &chip.deferred_receives);
    }
}
