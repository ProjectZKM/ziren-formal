//! Print the chips of the shrink machine with their preprocessed and main widths.
use p3_air::BaseAir;
use p3_koala_bear::KoalaBear;
use zkm_pcs::air::MachineAir;
use zkm_pcs::koala_bear_poseidon2::KoalaBearPoseidon2;
use zkm_recursion_core::machine::RecursionAir;

fn main() {
    let machine = RecursionAir::<KoalaBear, 3>::shrink_machine(KoalaBearPoseidon2::default());
    for chip in machine.chips() {
        println!(
            "{{\"name\":\"{}\",\"prep\":{},\"main\":{}}}",
            <_ as MachineAir<KoalaBear>>::name(chip),
            <_ as BaseAir<KoalaBear>>::preprocessed_width(chip),
            <_ as BaseAir<KoalaBear>>::width(chip),
        );
    }
}
