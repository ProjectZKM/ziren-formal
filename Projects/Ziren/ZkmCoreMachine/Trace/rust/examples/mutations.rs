use zf_trace::{
    air::{self, Chip},
    mutation, replay,
};

fn main() -> Result<(), String> {
    let stage = std::env::args_os()
        .nth(1)
        .ok_or("usage: mutations STAGE [SEED] [--machine]")?;
    let mut args: Vec<_> = std::env::args().skip(2).collect();
    let machine = args.last().is_some_and(|s| s == "--machine");
    if machine {
        args.pop();
    }
    if args.len() > 1 {
        return Err("usage: mutations STAGE [SEED] [--machine]".into());
    }
    let seed = args
        .first()
        .map(|x| x.parse::<u64>())
        .transpose()
        .map_err(|e| e.to_string())?
        .unwrap_or(mutation::DEFAULT_SEED);
    let chips = if machine {
        [Chip::Jump, Chip::MemoryBump]
    } else {
        [Chip::ShaExtend, Chip::ShaCompress]
    };
    for chip in chips {
        let batch = replay::load(stage.as_ref(), chip)?;
        let actual = air::evaluate(chip, &batch.inputs(), 4)?;
        let report = mutation::audit(&batch, seed, &actual, None)?;
        println!("{}", report.json());
        batch.check(&actual)?;
        if !report.ok() {
            return Err(format!("{chip:?}: output mismatch"));
        }
    }
    Ok(())
}
