// Built as a binary in a temporary copy of zkm-recursion-compiler.
mod builder_ir;
use p3_koala_bear::KoalaBear;
use std::borrow::Borrow;
use zkm_primitives::types::RecursionProgramType;
use zkm_recursion_compiler::{
    config::InnerConfig,
    ir::{Builder, DslIr, Felt},
};
use zkm_recursion_core::air::{RecursionPublicValues, RECURSIVE_PROOF_NUM_PV_ELTS};

mod checks {
    include!("checks.rs");
}

mod complete {
    include!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../circuit/src/machine/complete.rs"
    ));
}

type Register = Felt<KoalaBear>;
type Values = RecursionPublicValues<Register>;
type Op = DslIr<InnerConfig>;

fn main() {
    let mut builder = Builder::<InnerConfig>::new(RecursionProgramType::Compress);
    let slots: [Register; RECURSIVE_PROOF_NUM_PV_ELTS] = std::array::from_fn(|_| builder.uninit());
    let p: &Values = slots.as_slice().borrow();
    let flag = builder.uninit();
    complete::assert_complete(&mut builder, p, flag);
    let ops = builder.into_operations().vec;
    checks::check(&ops, &slots, flag);
    builder_ir::emit(p, flag, &ops);
}
