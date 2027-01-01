//! Dispatch normalized interaction groups through the existing evaluator scheduler.
use super::{ms, Backend, Chip, Job, Mode, Profile, Res};
use std::{
    collections::BTreeMap,
    fs,
    io::{BufWriter, Write},
    path::Path,
};

fn parse(text: &str, width: usize) -> Res<Vec<u32>> {
    let mut words = Vec::new();
    for (index, line) in text.lines().enumerate() {
        let before = words.len();
        for n in line.split(' ') {
            words.push(n.parse()?);
        }
        if words.len() - before != width {
            return Err(format!("invalid lookup width at row {index}").into());
        }
    }
    if words.is_empty() {
        return Err("empty lookup input".into());
    }
    Ok(words)
}

#[derive(Default)]
struct Counts {
    sent: u32,
    receipt: Option<(u32, u32, u32)>,
}

// The initial batch segment is sorted by (program, shard, raw message).
// Recompute its counts from the committed columns independently of Python.
// The remaining rows are labelled controls, checked against the reference.
fn bind(raw: &str, rows: &[u32]) -> Res<usize> {
    let mut groups = BTreeMap::new();
    for line in raw.lines() {
        if line.starts_with("chip ") {
            continue;
        }
        let mut it = line.split(' ');
        if it.next() != Some("item") {
            return Err("malformed lookup capture".into());
        }
        let program = it.next().ok_or("missing program")?;
        let shard = it.next().ok_or("missing shard")?.parse::<u32>()?;
        let chip = it.next().ok_or("missing chip")?;
        let mut read = || -> Res<u32> { Ok(it.next().ok_or("short item")?.parse()?) };
        let (row, slot, send, global, n) = (read()?, read()?, read()?, read()?, read()?);
        let message = [read()?, read()?, read()?, read()?, read()?];
        if global != 0 || n == 0 || it.next().is_some() {
            return Err("expected an active local Byte interaction".into());
        }
        let group = groups
            .entry((program, shard, message))
            .or_insert_with(Counts::default);
        if send == 1 && !matches!(chip, "Byte" | "Range") {
            group.sent = group.sent.checked_add(n).ok_or("count overflow")?;
            continue;
        }
        let table = match (chip, send, slot, message[0]) {
            ("Byte", 0, index, tag @ 0..=9) if index == tag => 0,
            ("Range", 0, 0, 10) => 1,
            _ => return Err("invalid table slot".into()),
        };
        if group.receipt.replace((table, row, n)).is_some() {
            return Err("ambiguous receiver".into());
        }
    }
    let count = groups.len();
    if count == 0 || count > rows.len() / 9 {
        return Err("empty or truncated lookup groups".into());
    }
    for (i, ((program, shard, message), group)) in groups.into_iter().enumerate() {
        let (table, slot, n) = group.receipt.ok_or("missing table entry")?;
        let sample = &rows[i * 9..(i + 1) * 9];
        if sample[..5] != message || sample[5..] != [table, slot, group.sent, n] {
            return Err(format!("capture mismatch at {program}/{shard}, group {i}").into());
        }
    }
    Ok(count)
}

// Compact timing jobs reuse the main ZFR1 decoder, repetition, timing and
// comparison paths. The full capture is checked separately by the audit mode.
fn benchmark(job: Job<'_>, backend: &mut Backend, rounds: usize) -> Res<()> {
    if !(1..=100).contains(&rounds) {
        return Err("expected 1..100 rounds".into());
    }
    let batch = fs::read_to_string(job.dir.join("batches"))?;
    let mut groups = Vec::new();
    for line in batch.lines() {
        let (name, factor) = line.split_once(' ').ok_or("invalid lookup batch")?;
        if !matches!(name, "real" | "mutated")
            && !name
                .strip_prefix("prefix")
                .is_some_and(|tail| !tail.is_empty() && tail.bytes().all(|c| c.is_ascii_digit()))
        {
            return Err("unexpected lookup batch".into());
        }
        groups.push((name, factor.parse::<usize>()?));
    }
    if groups.is_empty() {
        return Err("no compact jobs".into());
    }
    for trial in 0..=rounds {
        for (name, factor) in &groups {
            job.run(backend, name, *factor, trial)?;
        }
        groups.rotate_left(1);
    }
    Ok(())
}

pub(super) fn run(args: &[String]) -> Res<()> {
    let (bench, args) = match args {
        [command, split, rounds, rest @ ..] if command == "bench" || command == "resident" => {
            let parity = match split.as_str() {
                "train" => Some(0),
                "test" => Some(1),
                "all" => None,
                _ => return Err("expected train, test or all".into()),
            };
            let count = rounds.parse::<usize>()?;
            if (command == "resident") != (count == 0) {
                return Err(
                    "resident expects zero rounds and bench expects positive rounds".into(),
                );
            }
            (Some((parity, count)), rest)
        }
        _ => (None, args),
    };
    let [flag, requested, rest @ ..] = args else {
        return Err("lookup --device MODE [--profile FILE] DIR WORKERS".into());
    };
    if flag != "--device" {
        return Err("missing --device".into());
    }
    let mode = Mode::parse(requested)?;
    let (dir, workers, profile) = match rest {
        [dir, n] => (dir, n.parse()?, Profile::default()),
        [opt, path, dir, n] if opt == "--profile" && mode == Mode::Auto => (
            dir,
            n.parse()?,
            Profile::parse(&fs::read_to_string(path)?, n.parse()?)?,
        ),
        _ => return Err("expected [--profile FILE] DIR WORKERS (profile only for auto)".into()),
    };
    let dir = Path::new(dir);
    if let Some((split, rounds)) = bench {
        let start = std::time::Instant::now();
        let mut backend = Backend::open(mode, workers, profile)?;
        println!(
            r#"{{"backend":"{}","init_ms":{}}}"#,
            backend.label(),
            ms(start)
        );
        let job = |chip| Job {
            stage: dir,
            dir,
            chip,
            workers,
            split,
            seed: 0,
        };
        if rounds == 0 {
            return super::serve(&mut backend, &[Chip::Lookup], job);
        }
        return benchmark(job(Chip::Lookup), &mut backend, rounds);
    }
    let layout = Chip::Lookup.layout();
    let rows = parse(&fs::read_to_string(dir.join("lookup.rows"))?, layout.width)?;
    let expected = parse(
        &fs::read_to_string(dir.join("lookup.expected"))?,
        layout.output_width,
    )?;
    let count = bind(&fs::read_to_string(dir.join("lookup_bus"))?, &rows)?;
    if expected.len() < count * layout.output_width
        || expected[..count * layout.output_width]
            .iter()
            .any(|&v| v != 1)
    {
        return Err("executor groups must pass every reference check".into());
    }
    let mut backend = Backend::open(mode, workers, profile)?;
    let outcome = backend.evaluate(Chip::Lookup, &rows, dir)?;
    if outcome.values.len() != expected.len() {
        return Err("missing or extra lookup output".into());
    }
    if let Some(i) = expected
        .iter()
        .zip(&outcome.values)
        .position(|(a, b)| a != b)
    {
        let row = i / layout.output_width;
        let col = i % layout.output_width;
        let input = &rows[row * layout.width..(row + 1) * layout.width];
        let message = format!(
            "lookup row {row} field {col}, input {input:?}, expected {}, got {}",
            expected[i], outcome.values[i]
        );
        return Err(message.into());
    }
    let mut file = BufWriter::new(fs::File::create(dir.join(format!("{}.rows", mode.name())))?);
    for row in outcome.values.chunks_exact(layout.output_width) {
        writeln!(file, "{} {} {} {}", row[0], row[1], row[2], row[3])?;
    }
    file.flush()?;
    println!(
        r#"{{"chip":"Lookup","mode":"{}","selected":"{}","reason":"{}","rows":{},"evaluate_ms":{}}}"#,
        mode.name(),
        outcome.selected,
        outcome.reason,
        rows.len() / layout.width,
        outcome.time.wall
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use zf_trace::air::{self, MODULUS};

    #[test]
    fn binds_per_shard_counts() {
        let bus = "item p 0 CPU 0 2 1 0 3 10 1 0 1 0\nitem p 0 Range 3 0 0 0 3 10 1 0 1 0\n";
        let row = [10, 1, 0, 1, 0, 1, 3, 3, 3];
        assert_eq!(bind(bus, &row).unwrap(), 1);
        assert!(bind(&bus.replace("p 0 CPU", "p 1 CPU"), &row).is_err());
        assert!(bind(&bus.replace("1 0 3 10", "1 0 2 10"), &row).is_err());
        assert!(bind(&bus.repeat(2), &row).is_err());
        assert!(bind("", &row).is_err());
    }

    #[test]
    fn count_location_and_membership_are_distinct() {
        let rows = [
            [10, 0, 0, 0, 0, 1, 0, 7, 7], // Range padding
            [10, 0, 0, 0, 0, 1, 1, 7, 7],
            [10, 1023, 0, 10, 0, 1, 2047, 5, 4],
            [10, 1024, 0, 10, 0, 1, 2047, 5, 5],
            [7, 1, 0, 128, 0, 0, 32888, 1, 1], // MSB ignores the low byte
            [7, 1, 0, 128, 0, 0, 0, 1, 1],
            [4, 0, 0, 0, 0, 0, 0, 0, 0],
            [10, 1, 0, MODULUS - 1, 0, 1, 0, 2, 2],
        ];
        let expected = [
            [1, 1, 1, 1],
            [1, 1, 1, 1],
            [1, 1, 0, 0],
            [0, 0, 1, 0],
            [1, 1, 1, 1],
            [1, 0, 1, 0],
            [1, 1, 0, 0],
            [0, 0, 1, 0],
        ];
        assert_eq!(
            air::evaluate(Chip::Lookup, rows.as_flattened(), 2).unwrap(),
            expected.as_flattened()
        );
        assert!(air::evaluate(Chip::Lookup, &[MODULUS; 9], 1).is_err());
        assert!(parse("1 0 0\n", 9).is_err());
        assert!(parse("", 9).is_err());
    }
}
