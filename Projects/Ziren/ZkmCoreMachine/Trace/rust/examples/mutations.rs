use zf_trace::{
    air::{self, Chip},
    mutation, replay,
};

fn main() -> Result<(), String> {
    let stage = std::env::args_os()
        .nth(1)
        .ok_or("usage: mutations STAGE [SEED]")?;
    let seed = std::env::args()
        .nth(2)
        .map(|x| x.parse::<u64>())
        .transpose()
        .map_err(|e| e.to_string())?
        .unwrap_or(mutation::DEFAULT_SEED);
    for chip in [Chip::ShaExtend, Chip::ShaCompress] {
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
