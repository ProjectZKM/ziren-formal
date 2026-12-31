//! Runs inside a temporary copy of the pinned `zkm-picus` crate as an example.
//! It lowers the CLO half of `CloClz`, which the extractor has no selector for, and prints the
//! Program and Byte sends of every extracted module after the same specialization.
use std::{collections::BTreeMap, path::PathBuf};

use p3_air::{BaseAir, PairCol, VirtualPairCol};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use zkm_core_machine::MipsAir;
use zkm_pcs::{air::LookupScope, LookupKind, MachineAir, PROOF_MAX_NUM_PVS};
use zkm_picus::{
    lean,
    lower::VarLayout,
    pcl::{
        initialize_fresh_var_ctr, set_field_modulus, set_picus_names, Felt, PicusModule,
        PicusProgram,
    },
    picus_builder::{
        build_selector_env, extract_module, ColumnOutputMode, ExtractionConfig,
        ShrCarrySummaryMode, SubmoduleMode,
    },
};

const PRIME: u64 = 0x7f00_0001;

/// `constant;column*weight;...` after substituting the specialized columns.
fn affine(e: &VirtualPairCol<Felt>, env: &BTreeMap<usize, u64>) -> String {
    let mut constant = e.constant_term();
    let mut weights = BTreeMap::new();
    for (column, weight) in e.column_weights() {
        let PairCol::Main(i) = column else { panic!("preprocessed column in a send") };
        match env.get(i) {
            Some(v) => constant += *weight * Felt::from_u64(*v),
            None => *weights.entry(*i).or_insert(Felt::ZERO) += *weight,
        }
    }
    let mut out = constant.as_canonical_u32().to_string();
    for (i, weight) in weights.into_iter().filter(|(_, w)| *w != Felt::ZERO) {
        out += &format!(";{i}*{}", weight.as_canonical_u32());
    }
    out
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (dir, names) = args.split_first().expect("output directory and chips");
    let dir = PathBuf::from(dir);
    let _ = set_field_modulus(PRIME);
    let chips = MipsAir::<Felt>::chips();
    for name in names {
        let chip = chips.iter().find(|c| c.name() == *name).expect("chip");
        let info = chip.picus_info();
        let mut modules = Vec::new();
        for (column, selector) in &info.selector_indices {
            assert!(chip.picus_selector_specialization_allowed(selector));
            let env = build_selector_env(&info, Some(*column), true);
            modules.push((format!("{name}_{selector}"), env));
        }
        if modules.is_empty() {
            modules.push((name.clone(), build_selector_env(&info, None, true)));
        }
        if name == "CloClz" {
            let [(column, _)] = info.selector_indices[..] else { panic!("expected is_clz") };
            let mut env = build_selector_env(&info, None, true);
            assert_eq!(env.len(), 1, "expected is_real");
            assert!(env.insert(column, 0).is_none());
            let layout = VarLayout {
                main_width: chip.air.width(),
                prep_width: chip.preprocessed_width().max(1),
                num_public: PROOF_MAX_NUM_PVS,
            };
            let mut labels = info.col_to_name.clone();
            labels.extend(layout.extra_names());
            set_picus_names(labels.clone());
            initialize_fresh_var_ctr(layout.fresh_base());
            let cfg = ExtractionConfig {
                submodule_mode: SubmoduleMode::Inline,
                shr_carry: ShrCarrySummaryMode::AbstractModule,
                column_output_mode: ColumnOutputMode::InteractionsOnly,
                reify_threshold: 128,
            };
            let (module, mut aux) =
                extract_module(chip, "CloClzClo__is_clo".to_string(), &env, cfg);
            let mut program = PicusProgram::new(PRIME);
            program.add_modules(&mut aux);
            program.add_modules(&mut BTreeMap::<String, PicusModule>::from([(
                module.name.clone(),
                module,
            )]));
            lean::write_chip(&program, "CloClzClo", &dir, &labels).unwrap();
            modules.push(("CloClzClo_is_clo".to_string(), env));
        }
        for (module, env) in modules {
            for send in chip.sends() {
                let kind = match send.kind {
                    LookupKind::Program => "program",
                    LookupKind::Byte => "byte",
                    LookupKind::Memory | LookupKind::State => continue,
                    _ => panic!("unexpected send of {name}"),
                };
                assert!(matches!(send.scope, LookupScope::Local));
                let fields: Vec<_> = std::iter::once(&send.multiplicity)
                    .chain(&send.values)
                    .map(|e| affine(e, &env))
                    .collect();
                println!("SEND {module} {kind} {}", fields.join(" "));
            }
        }
    }
}
