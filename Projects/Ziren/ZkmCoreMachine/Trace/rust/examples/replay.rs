use zf_trace::{
    air::{self, Chip},
    replay,
};

fn main() -> Result<(), String> {
    let stage = std::env::args_os()
        .nth(1)
        .ok_or("usage: replay STAGE [--machine]")?;
    let chips = match std::env::args().nth(2).as_deref() {
        None => [Chip::ShaExtend, Chip::ShaCompress],
        Some("--machine") => [Chip::Jump, Chip::MemoryBump],
        Some(option) => return Err(format!("unexpected option {option}")),
    };
    for chip in chips {
        let batch = replay::load(stage.as_ref(), chip)?;
        let input = batch.inputs();
        for workers in [1, 8] {
            let result = air::evaluate(chip, &input, workers)?;
            println!("{chip:?} workers={workers} {:?}", batch.check(&result)?);
        }
    }
    Ok(())
}
