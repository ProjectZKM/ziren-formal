//! Emit a stable comparison stream after the native replay and draw audit.
use zf_trace::{
    air::{self, Chip},
    mutation, replay,
    triage::{self, Impact},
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
            let result = match case.impact {
                Impact::BusDelta {
                    kind,
                    payload,
                    delta,
                } => format!(
                    r#"{{"label":"bus_delta","key":["{kind}","local",{}],"delta":{delta}}}"#,
                    payload
                        .iter()
                        .map(u32::to_string)
                        .collect::<Vec<_>>()
                        .join(",")
                ),
                Impact::SameObservations => r#"{"label":"same_observations"}"#.to_owned(),
                Impact::Unresolved => r#"{"label":"unresolved"}"#.to_owned(),
            };
            println!("{}\t{}\t{}\t{result}", case.stem, case.ordinal, case.source);
        }
    }
    Ok(())
}
