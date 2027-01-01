//! Validate the full native/Lean trace before benchmarking compact, per-class batches.
use std::{
    collections::HashSet,
    env, fs,
    io::{BufWriter, Write},
    path::Path,
    time::Instant,
};
use zf_trace::{
    air::{self, Chip},
    mutation, replay,
};

type Res<T> = Result<T, Box<dyn std::error::Error>>;
fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1000.0
}

enum Backend {
    Cpu(usize),
    #[cfg(feature = "cuda")]
    Cuda(zf_trace::cuda::Device),
}

impl Backend {
    fn open(mode: &str, workers: usize) -> Res<Self> {
        if !(1..=256).contains(&workers) {
            return Err("invalid thread count".into());
        }
        match mode {
            "cpu" => Ok(Self::Cpu(workers)),
            "auto" | "cuda" => {
                #[cfg(feature = "cuda")]
                match zf_trace::cuda::Device::new(0) {
                    Ok(d) => return Ok(Self::Cuda(d)),
                    Err(e) if mode == "cuda" => return Err(e.into()),
                    Err(e) => eprintln!("CUDA initialization failed ({e}), selecting CPU"),
                }
                #[cfg(not(feature = "cuda"))]
                if mode == "cuda" {
                    return Err("rebuild with --features cuda".into());
                }
                Ok(Self::Cpu(workers))
            }
            _ => Err("expected cpu, auto or cuda".into()),
        }
    }
    fn label(&self) -> String {
        match self {
            Self::Cpu(n) => format!("cpu-{n}"),
            #[cfg(feature = "cuda")]
            Self::Cuda(_) => "cuda".into(),
        }
    }
    fn evaluate(&mut self, chip: Chip, rows: &[u32]) -> Res<(Vec<u32>, Timing)> {
        let start = Instant::now();
        match self {
            Self::Cpu(n) => {
                let out = air::evaluate(chip, rows, *n)?;
                Ok((
                    out,
                    Timing {
                        wall: ms(start),
                        ..Default::default()
                    },
                ))
            }
            #[cfg(feature = "cuda")]
            Self::Cuda(device) => {
                let (out, t) = device.evaluate(chip, rows)?;
                Ok((
                    out,
                    Timing {
                        wall: ms(start),
                        upload: t.upload_ms,
                        kernel: t.kernel_ms,
                        download: t.download_ms,
                    },
                ))
            }
        }
    }
}

#[derive(Default)]
struct Timing {
    wall: f64,
    upload: f64,
    kernel: f64,
    download: f64,
}

struct Job<'a> {
    stage: &'a Path,
    dir: &'a Path,
    chip: Chip,
    workers: usize,
    seed: u64,
}

impl Job<'_> {
    fn emit(&self, batch: &replay::Batch, cpu: &[u32], gpu: Option<&[u32]>) -> Res<()> {
        let name = self.chip.name();
        if batch.rows.iter().any(|r| r.tag.starts_with("mutated ")) {
            let audit = mutation::audit(batch, self.seed, cpu, gpu)?;
            fs::write(
                self.dir.join(format!("{name}.cases.json")),
                audit.cases_json(),
            )?;
            println!("{}", audit.json());
            if !audit.ok() {
                return Err(format!("{name} mutation differences").into());
            }
        }
        let stats = batch.check(cpu)?;
        if let Some(values) = gpu {
            batch.check(values)?;
        }
        println!(
            r#"{{"chip":"{name}","rows":{},"unique_real":{},"zero":{},"mutations":{},"accepted":{},"rejected":{},"constraints":{},"messages":{},"bytes":{},"ports":{},"projected":{},"projection_only":{}}}"#,
            stats.rows,
            stats.unique_real,
            stats.zero,
            stats.mutated,
            stats.accepted,
            stats.rejected,
            stats.constraints,
            stats.messages,
            stats.bytes,
            stats.ports,
            stats.projected,
            stats.projection_only
        );
        if stats.unique_real == 0 {
            return Err("no executor rows".into());
        }
        let mut seen = HashSet::new();
        for (group, count) in [
            ("real", stats.unique_real),
            ("mutated", stats.mutated),
            ("zero", stats.zero),
        ] {
            if count == 0 {
                continue;
            }
            let file = self.dir.join(format!("{name}.{group}.bin"));
            let mut out = BufWriter::new(fs::File::create(file)?);
            let shape = self.chip.layout();
            out.write_all(b"ZFR1")?;
            for n in [shape.width, shape.output_width, count] {
                out.write_all(&u32::try_from(n)?.to_le_bytes())?;
            }
            let mut written = 0;
            for row in &batch.rows {
                if row.tag.split_whitespace().next() != Some(group)
                    || (group == "real" && !seen.insert(&row.tag))
                {
                    continue;
                }
                for x in row.main.iter().chain(&row.expected) {
                    out.write_all(&x.to_le_bytes())?;
                }
                written += 1;
            }
            if written != count {
                return Err("bad group size".into());
            }
            out.flush()?;
        }
        Ok(())
    }

    fn run(&self, backend: &mut Backend, group: &str, factor: usize, trial: usize) -> Res<()> {
        let start = Instant::now();
        let shape = self.chip.layout();
        let (n, t) = if group == "stage" || group == "audit" {
            let batch = replay::load(self.stage, self.chip)?;
            let input = batch.inputs();
            let (values, t) = backend.evaluate(self.chip, &input)?;
            if group == "audit" {
                match backend {
                    Backend::Cpu(_) => self.emit(&batch, &values, None)?,
                    #[cfg(feature = "cuda")]
                    Backend::Cuda(_) => self.emit(
                        &batch,
                        &air::evaluate(self.chip, &input, self.workers)?,
                        Some(&values),
                    )?,
                }
            } else {
                batch.check(&values)?;
            }
            (batch.rows.len(), t)
        } else {
            let data = fs::read(self.dir.join(format!("{}.{group}.bin", self.chip.name())))?;
            let (input, expected) = decode(self.chip, &data, factor)?;
            let (values, t) = backend.evaluate(self.chip, &input)?;
            let mut chunks = values.chunks_exact(expected.len());
            if chunks.len() != factor || !chunks.remainder().is_empty() {
                return Err("wrong result length".into());
            }
            for (k, chunk) in chunks.by_ref().enumerate() {
                if chunk != expected {
                    let i = chunk
                        .iter()
                        .zip(&expected)
                        .position(|(x, y)| x != y)
                        .unwrap();
                    return Err(format!(
                        "{group} copy {k} row {} column {} expected {}, got {}",
                        i / shape.output_width,
                        i % shape.output_width,
                        expected[i],
                        chunk[i]
                    )
                    .into());
                }
            }
            (input.len() / shape.width, t)
        };
        let elapsed = ms(start);
        println!(
            r#"{{"chip":"{}","backend":"{}","group":"{group}","factor":{factor},"rows":{n},"trial":{trial},"total_ms":{},"evaluate_ms":{},"upload_ms":{},"kernel_ms":{},"download_ms":{}}}"#,
            self.chip.name(),
            backend.label(),
            elapsed,
            t.wall,
            t.upload,
            t.kernel,
            t.download
        );
        Ok(())
    }
}

// Repeat the inputs only. Compare every copy against the original reference.
fn decode(chip: Chip, data: &[u8], factor: usize) -> Res<(Vec<u32>, Vec<u32>)> {
    if !data.starts_with(b"ZFR1") || data.len() < 16 || !data.len().is_multiple_of(4) {
        return Err("bad batch header".into());
    }
    let mut it = data[4..]
        .chunks_exact(4)
        .map(|bytes| u32::from_le_bytes(bytes.try_into().unwrap()) as usize);
    let (w, z, n) = (it.next().unwrap(), it.next().unwrap(), it.next().unwrap());
    let shape = chip.layout();
    if w != shape.width
        || z != shape.output_width
        || n == 0
        || (w + z).checked_mul(n) != Some(it.len())
        || factor == 0
        || n > 65536 / factor
    {
        return Err("invalid or oversized benchmark batch".into());
    }
    let mut input = Vec::with_capacity(w * n * factor);
    let mut expected = Vec::with_capacity(z * n);
    for _ in 0..n {
        input.extend(it.by_ref().take(w).map(|n| n as u32));
        expected.extend(it.by_ref().take(z).map(|n| n as u32));
    }
    for _ in 1..factor {
        input.extend_from_within(..n * w);
    }
    Ok((input, expected))
}

fn main() -> Res<()> {
    let args: Vec<_> = env::args().skip(1).collect();
    let [stage, dir, mode, threads, seed, rounds, max_factor] = args.as_slice() else {
        return Err(
            "usage: zf-trace STAGE NEW_DIR cpu|cuda|auto THREADS SEED ROUNDS MAX_FACTOR".into(),
        );
    };
    let workers = threads.parse()?;
    let seed = seed.parse()?;
    let rounds = rounds.parse::<usize>()?;
    let max_factor = max_factor.parse::<usize>()?;
    if rounds > 100 || !(1..=512).contains(&max_factor) || !max_factor.is_power_of_two() {
        return Err("invalid benchmark limits".into());
    }
    let dir = Path::new(dir);
    fs::create_dir(dir)?;
    let start = Instant::now();
    let mut chosen = Backend::open(mode, workers)?;
    println!(
        r#"{{"backend":"{}","init_ms":{}}}"#,
        chosen.label(),
        ms(start)
    );
    for chip in [Chip::ShaExtend, Chip::ShaCompress] {
        let job = Job {
            stage: Path::new(stage),
            dir,
            chip,
            workers,
            seed,
        };
        job.run(&mut chosen, "audit", 1, 0)?;
        if rounds == 0 {
            continue;
        }
        let mut backends = vec![Backend::Cpu(1)];
        if workers != 1 {
            backends.push(Backend::Cpu(job.workers));
        }
        if chosen.label() == "cuda" {
            backends.push(Backend::open(mode, workers)?);
        }
        let mut batches = vec![("stage", 1)];
        if dir.join(format!("{}.mutated.bin", chip.name())).exists() {
            batches.push(("mutated", 1));
        }
        for power in 0..=max_factor.ilog2() {
            batches.push(("real", 1 << power));
        }
        for (group, factor) in batches {
            for trial in 0..=rounds {
                backends.rotate_left(1);
                for backend in &mut backends {
                    job.run(backend, group, factor, trial)?;
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn reject_short_swapped_or_excessive_batches() {
        let chip = Chip::ShaExtend;
        let layout = chip.layout();
        let mut bytes = b"ZFR1".to_vec();
        for n in [layout.width, layout.output_width, 1] {
            bytes.extend((n as u32).to_le_bytes());
        }
        assert!(decode(chip, &bytes, 1).is_err());
        bytes.resize(16 + (layout.width + layout.output_width) * 4, 0);
        assert_eq!(decode(chip, &bytes, 2).unwrap().0.len(), layout.width * 2);
        assert!(decode(Chip::ShaCompress, &bytes, 1).is_err());
        assert!(decode(chip, &bytes, usize::MAX).is_err());
        bytes.push(5);
        assert!(decode(chip, &bytes, 1).is_err());
    }
}
