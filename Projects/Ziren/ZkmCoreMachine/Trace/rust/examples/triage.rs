//! Emit a stable comparison stream after the native replay and draw audit.
use zf_trace::{
    air::{self, Chip},
    mutation, replay, triage,
};

fn main() -> Result<(), String> {
    let stage = std::env::args_os().nth(1).ok_or("usage: triage STAGE")?;
    for chip in [
        Chip::Jump,
        Chip::MemoryBump,
        Chip::ShaExtend,
        Chip::ShaCompress,
    ] {
        let batch = replay::load(stage.as_ref(), chip)?;
        let actual = air::evaluate(chip, &batch.inputs(), 1)?;
        let (audit, cases) = triage::review(&batch, mutation::DEFAULT_SEED, &actual, None)?;
        eprintln!("{}", audit.json());
        println!("{}", audit.cases_json());
        for case in cases {
            println!("{}", case.line());
        }
    }
    Ok(())
}
