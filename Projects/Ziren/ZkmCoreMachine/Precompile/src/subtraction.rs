//! Runs inside a temporary copy of the pinned `zkm-picus` crate as an example.
//! It extracts the row relation of a base field chip under the subtraction selector. The chip
//! marks the addition and the multiplication flag as selectors and leaves the subtraction flag
//! unmarked, so the extractor writes no module for it. This driver adds that flag to the list of
//! selectors and calls the library of the extractor with its default options. The AIR and the
//! specialization, one for the chosen flag and zero for the others, are those of the extractor.
use std::{collections::BTreeMap, path::Path};

use p3_air::BaseAir;
use zkm_core_machine::MipsAir;
use zkm_pcs::{MachineAir, PROOF_MAX_NUM_PVS};
use zkm_picus::{
    lean,
    lower::VarLayout,
    pcl::{
        initialize_fresh_var_ctr, set_field_modulus, set_picus_names, Felt, PicusProgram,
    },
    picus_builder::{
        build_selector_env, extract_module, with_chosen_selectors, ColumnOutputMode,
        ExtractionConfig, ShrCarrySummaryMode, SubmoduleMode,
    },
};

const PRIME: u64 = 0x7f00_0001;
const MARKED: [&str; 2] = ["is_add", "is_mul"];
const ADDED: &str = "is_sub";

fn main() {
    let mut args = std::env::args().skip(1);
    let out = args.next().expect("output directory");
    let chips = MipsAir::<Felt>::chips();
    for name in args {
        let chip = chips.iter().find(|c| c.name() == name).expect("chip");
        let mut info = with_chosen_selectors(&name, chip.picus_info());
        let marked: Vec<&str> = info.selector_indices.iter().map(|(_, s)| s.as_str()).collect();
        assert_eq!(marked, MARKED, "review the selectors of {name}");
        assert!(info.is_real_index.is_some());
        let &(column, end) = info.name_to_colrange.get(ADDED).expect("subtraction flag");
        assert_eq!(end, column + 1);
        info.selector_indices.push((column, ADDED.to_string()));

        // The remainder follows `extract_chip` of the extractor.
        let layout = VarLayout {
            main_width: chip.air.width(),
            prep_width: chip.preprocessed_width().max(1),
            num_public: PROOF_MAX_NUM_PVS,
        };
        let mut names = info.col_to_name.clone();
        names.extend(layout.extra_names());
        set_picus_names(names.clone());
        initialize_fresh_var_ctr(layout.fresh_base());
        let _ = set_field_modulus(PRIME);
        let cfg = ExtractionConfig {
            submodule_mode: SubmoduleMode::Inline,
            shr_carry: ShrCarrySummaryMode::AbstractModule,
            column_output_mode: ColumnOutputMode::InteractionsOnly,
            reify_threshold: 128,
        };
        let env = build_selector_env(&info, Some(column), true);
        let (module, mut aux) = extract_module(chip, format!("{name}__{ADDED}"), &env, cfg);
        let mut modules = BTreeMap::from([(module.name.clone(), module)]);
        let mut program = PicusProgram::new(PRIME);
        program.add_modules(&mut aux);
        program.add_modules(&mut modules);
        zkm_picus::propagate::set_names(names.clone());
        lean::render_chip(&program, &name, &names)
            .and_then(|chip| chip.write_to(Path::new(&out)))
            .expect("write the Lean relation");
    }
}
