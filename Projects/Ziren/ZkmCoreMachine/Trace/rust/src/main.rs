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
    replay, triage,
};

type Res<T> = Result<T, Box<dyn std::error::Error>>;
fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1000.0
}

mod lookup_capture;
mod lookup_job;
mod scheduler;
use scheduler::{Backend, Mode, Profile};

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
    split: Option<usize>,
}

impl Job<'_> {
    fn emit(&self, batch: &replay::Batch, cpu: &[u32], gpu: Option<&[u32]>) -> Res<()> {
        let name = self.chip.name();
        let stats = if batch.rows.iter().any(|r| r.tag.starts_with("mutated ")) {
            let review = triage::inspect(batch, self.seed, cpu, gpu, |audit| {
                fs::write(
                    self.dir.join(format!("{name}.cases.json")),
                    audit.cases_json(),
                )
                .map_err(|e| e.to_string())?;
                println!("{}", audit.json());
                Ok(())
            })?;
            let writing = Instant::now();
            let mut out = BufWriter::new(fs::File::create(
                self.dir.join(format!("{name}.impacts.tsv")),
            )?);
            for case in review.cases {
                writeln!(out, "{}", case.line())?;
            }
            out.flush()?;
            if env::var_os("ZF_TRACE_PHASE_TIMINGS").is_some() {
                eprintln!(
                    "context_ns {name} {}",
                    (review.classify_time + writing.elapsed()).as_nanos()
                );
            }
            review.stats
        } else {
            let stats = batch.check(cpu)?;
            if let Some(values) = gpu {
                batch.check(values)?;
            }
            stats
        };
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
            // Use the underlying executor row parity, including for repeated
            // draws. No tag used for fitting is in the holdout batches.
            let subset: Vec<_> = batch
                .rows
                .iter()
                .filter(|r| r.tag.split_whitespace().next() == Some(group))
                .filter(|r| group != "real" || seen.insert(&r.tag))
                .filter(|r| {
                    self.split.is_none_or(|parity| {
                        group == "zero"
                            || r.tag
                                .split_whitespace()
                                .nth(3)
                                .and_then(|s| s.parse::<usize>().ok())
                                .is_some_and(|i| {
                                    i % 2 == (parity ^ usize::from(self.chip == Chip::MemoryBump))
                                })
                    })
                })
                .collect();
            if self.split.is_none() && subset.len() != count {
                return Err("bad group size".into());
            }
            let count = subset.len();
            if count == 0 {
                return Err("empty split".into());
            }
            let file = self.dir.join(format!("{name}.{group}.bin"));
            let mut out = BufWriter::new(fs::File::create(file)?);
            let shape = self.chip.layout();
            out.write_all(b"ZFR1")?;
            for n in [shape.width, shape.output_width, count] {
                out.write_all(&u32::try_from(n)?.to_le_bytes())?;
            }
            for row in subset {
                for x in row.main.iter().chain(&row.expected) {
                    out.write_all(&x.to_le_bytes())?;
                }
            }
            out.flush()?;
        }
        Ok(())
    }

    fn run(&self, backend: &mut Backend, group: &str, factor: usize, trial: usize) -> Res<()> {
        let start = Instant::now();
        let shape = self.chip.layout();
        let (n, t, selected, reason) = if group == "stage" || group == "audit" {
            let batch = replay::load(self.stage, self.chip)?;
            let input = batch.inputs();
            let result = backend.evaluate(self.chip, &input, self.dir)?;
            if group == "audit" {
                if let Some(cpu) = result.cpu {
                    self.emit(&batch, cpu, Some(result.values))?;
                } else if result.selected == "cuda" {
                    self.emit(
                        &batch,
                        &air::evaluate(self.chip, &input, self.workers)?,
                        Some(result.values),
                    )?;
                } else {
                    self.emit(&batch, result.values, None)?;
                }
            } else {
                batch.check(result.values)?;
            }
            (
                batch.rows.len(),
                result.time,
                result.selected,
                result.reason,
            )
        } else {
            let data = fs::read(self.dir.join(format!("{}.{group}.bin", self.chip.name())))?;
            let (input, expected) = decode(self.chip, &data, factor)?;
            let result = backend.evaluate(self.chip, &input, self.dir)?;
            let values = result.values;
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
            (
                input.len() / shape.width,
                result.time,
                result.selected,
                result.reason,
            )
        };
        let elapsed = ms(start);
        let split = if matches!(group, "stage" | "audit") {
            "all"
        } else {
            match self.split {
                Some(0) => "train",
                Some(_) => "test",
                None => "all",
            }
        };
        println!(
            r#"{{"chip":"{}","backend":"{}","selected":"{selected}","reason":"{reason}","split":"{split}","group":"{group}","factor":{factor},"rows":{n},"trial":{trial},"total_ms":{},"evaluate_ms":{},"upload_ms":{},"kernel_ms":{},"download_ms":{}}}"#,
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
    if env::args().nth(1).as_deref() == Some("lookup") {
        return lookup_job::run(&env::args().skip(2).collect::<Vec<_>>());
    }
    let mut args = env::args().skip(1);
    let (mut options, mut positional) = (std::collections::BTreeMap::new(), Vec::new());
    let mut resident = false;
    let mut machine = false;
    while let Some(v) = args.next() {
        match v.as_str() {
            "--resident" if !resident => resident = true,
            "--machine" if !machine => machine = true,
            "--device" | "--profile" | "--split" => {
                if options
                    .insert(v, args.next().ok_or("missing option value")?)
                    .is_some()
                {
                    return Err("duplicate option".into());
                }
            }
            _ if v.starts_with("--") => return Err(format!("unknown option {v}").into()),
            _ => positional.push(v),
        }
    }
    let device = options.get("--device");
    let isolated = device.is_some();
    if let Some(mode) = device {
        if positional.len() != 6 {
            return Err(
                "--device cpu|cuda|auto|both STAGE NEW_DIR THREADS SEED ROUNDS MAX_FACTOR".into(),
            );
        }
        positional.insert(2, mode.clone());
    }
    let [stage, dir, requested, threads, seed, rounds, max_factor] = positional.as_slice() else {
        return Err("usage: zf-trace --device cpu|cuda|auto|both [--profile PATH] [--split all|train|test] STAGE NEW_DIR THREADS SEED ROUNDS MAX_FACTOR".into());
    };
    let mode = Mode::parse(requested)?;
    let split = match options.get("--split").map(String::as_str) {
        None | Some("all") => None,
        Some("train") => Some(0),
        Some("test") => Some(1),
        _ => return Err("invalid split".into()),
    };
    let workers = threads.parse()?;
    let seed = seed.parse()?;
    let rounds = rounds.parse::<usize>()?;
    let max_factor = max_factor.parse::<usize>()?;
    if rounds > 100 || !(1..=512).contains(&max_factor) || !max_factor.is_power_of_two() {
        return Err("invalid benchmark limits".into());
    }
    if resident && (!isolated || rounds != 0 || max_factor != 1) {
        return Err("resident mode requires --device and 0 1 for the initial audit".into());
    }
    let dir = Path::new(dir);
    fs::create_dir(dir)?;
    let start = Instant::now();
    let profile = if let Some(path) = options.get("--profile") {
        if mode != Mode::Auto {
            return Err("only auto uses a profile".into());
        }
        Profile::parse(&fs::read_to_string(path)?, workers)?
    } else {
        Profile::default()
    };
    let mut chosen = Backend::open(mode, workers, profile)?;
    println!(
        r#"{{"backend":"{}","init_ms":{}}}"#,
        chosen.label(),
        ms(start)
    );
    let chips = if machine {
        [Chip::Jump, Chip::MemoryBump]
    } else {
        [Chip::ShaExtend, Chip::ShaCompress]
    };
    for chip in chips {
        let job = Job {
            stage: Path::new(stage),
            dir,
            chip,
            workers,
            seed,
            split,
        };
        chosen.repeats = 1;
        job.run(&mut chosen, "audit", 1, 0)?;
        if rounds == 0 {
            continue;
        }
        let mut backends = Vec::new();
        if !isolated {
            backends.push(Backend::open(Mode::Cpu, 1, Profile::default())?);
            if workers != 1 {
                backends.push(Backend::open(Mode::Cpu, job.workers, Profile::default())?);
            }
            if mode == Mode::Cuda {
                backends.push(Backend::open(mode, workers, Profile::default())?);
            }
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
                if isolated {
                    chosen.repeats = (rounds + 1 - trial) as u32;
                    job.run(&mut chosen, group, factor, trial)?;
                    continue;
                }
                backends.rotate_left(1);
                for backend in &mut backends {
                    job.run(backend, group, factor, trial)?;
                }
            }
        }
    }
    if resident {
        serve(&mut chosen, &chips, |chip| Job {
            stage: Path::new(stage),
            dir,
            chip,
            workers,
            seed,
            split,
        })?;
    }
    Ok(())
}

fn serve<'a>(backend: &mut Backend, chips: &[Chip], job: impl Fn(Chip) -> Job<'a>) -> Res<()> {
    use std::io::{stdin, stdout, BufRead};
    println!(r#"{{"ready":true}}"#);
    stdout().flush()?;
    for line in stdin().lock().lines() {
        let line = line?;
        if line == "warm" && backend.mode == Mode::Auto {
            let start = Instant::now();
            backend.initialize()?;
            println!(r#"{{"prewarm_ms":{}}}"#, ms(start));
        } else {
            let (chip, group, factor, count) = request(&line, chips)?;
            let batch = job(chip);
            for trial in 1..=count {
                backend.repeats = (count + 1 - trial) as u32;
                batch.run(backend, group, factor, trial)?;
            }
        }
        stdout().flush()?;
    }
    Ok(())
}

fn request<'a>(line: &'a str, chips: &[Chip]) -> Res<(Chip, &'a str, usize, usize)> {
    let fields: Vec<_> = line.split_whitespace().collect();
    let [name, group, factor, count] = fields.as_slice() else {
        return Err("expected CHIP real|mutated|stage FACTOR COUNT".into());
    };
    let chip = chips
        .iter()
        .copied()
        .find(|c| c.name() == *name)
        .ok_or("unknown chip")?;
    let (factor, count) = (factor.parse::<usize>()?, count.parse::<usize>()?);
    if !(1..=512).contains(&factor)
        || !factor.is_power_of_two()
        || !(1..=1024).contains(&count)
        || !(matches!(*group, "real" | "mutated")
            || if chip == Chip::Lookup {
                group
                    .strip_prefix("prefix")
                    .and_then(|n| n.parse::<usize>().ok())
                    .is_some_and(|n| {
                        n.is_power_of_two()
                            && (64..=4096).contains(&n)
                            && *group == format!("prefix{n}")
                    })
            } else {
                *group == "stage"
            })
        || (*group != "real" && factor != 1)
    {
        return Err("invalid request".into());
    }
    Ok((chip, *group, factor, count))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn only_known_corpora_and_sizes() {
        let chips = [Chip::ShaExtend];
        for bad in [
            "../x real 1 2",
            "ShaExtend ../x 1 2",
            "ShaExtend stage 2 1",
            "ShaExtend mutated 1 0",
            "ShaExtend real 1024 1",
            "ShaExtend real 1 1025",
        ] {
            assert!(request(bad, &chips).is_err());
        }
        assert!(request("ShaExtend real 512 1024", &chips).is_ok());
    }
    #[test]
    fn bound_lookup_requests_to_compact_inputs() {
        for group in [
            "prefix../4096",
            "stage",
            "prefix0",
            "prefix48",
            "prefix8192",
            "prefix+64",
        ] {
            assert!(request(&format!("Lookup {group} 1 1"), &[Chip::Lookup]).is_err());
        }
        assert!(request("Lookup prefix4096 1 1", &[Chip::Lookup]).is_ok());
        assert!(request("Lookup prefix64 2 1", &[Chip::Lookup]).is_err());
        assert!(request("Jump prefix64 1 1", &[Chip::Jump]).is_err());
    }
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
