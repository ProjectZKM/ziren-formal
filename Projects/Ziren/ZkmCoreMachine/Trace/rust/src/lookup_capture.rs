//! Reconstruct active groups and controlled mutations from the native capture.
use super::Res;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{BufWriter, Write},
    path::Path,
};
use zf_trace::air::MODULUS;

struct Group<'a> {
    program: &'a str,
    shard: u32,
    sender: usize,
    receiver: usize,
    row: [u32; 9],
}

#[derive(Default)]
struct Counts {
    sent: u32,
    sender: usize,
    receiver: usize,
    receipt: Option<(u32, u32, u32)>,
}

// The initial batch segment is sorted by (program, shard, raw message).
// Recompute its counts from the committed columns independently of Python.
// The remaining rows are labelled controls, checked against the reference.
fn groups(raw: &str) -> Res<Vec<Group<'_>>> {
    let mut groups = BTreeMap::new();
    for (index, line) in raw.lines().enumerate() {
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
        if global != 0
            || n == 0
            || n >= MODULUS
            || message.iter().any(|v| *v >= MODULUS)
            || it.next().is_some()
        {
            return Err("expected an active local Byte interaction".into());
        }
        let group = groups
            .entry((program, shard, message))
            .or_insert_with(Counts::default);
        if send == 1 && !matches!(chip, "Byte" | "Range") {
            if group.sent == 0 {
                group.sender = index + 1;
            }
            group.sent = group
                .sent
                .checked_add(n)
                .filter(|n| *n < MODULUS)
                .ok_or("count overflow")?;
            continue;
        }
        let table = match (chip, send, slot, message[0]) {
            ("Byte", 0, index, tag @ 0..=9) if index == tag => 0,
            ("Range", 0, 0, 10) => 1,
            _ => return Err("invalid table slot".into()),
        };
        group.receiver = index + 1;
        if group.receipt.replace((table, row, n)).is_some() {
            return Err("ambiguous receiver".into());
        }
    }
    if groups.is_empty() {
        return Err("empty lookup groups".into());
    }
    groups
        .into_iter()
        .map(|((program, shard, [op, a, b, c, d]), group)| {
            let (table, slot, n) = group.receipt.ok_or("missing table entry")?;
            if group.sent != n {
                return Err("unbalanced capture".into());
            }
            Ok(Group {
                program,
                shard,
                sender: group.sender,
                receiver: group.receiver,
                row: [op, a, b, c, d, table, slot, group.sent, n],
            })
        })
        .collect()
}

pub(super) fn bind(raw: &str, rows: &[u32]) -> Res<usize> {
    let entries = groups(raw)?;
    for (i, g) in entries.iter().enumerate() {
        if rows.get(i * 9..(i + 1) * 9) != Some(&g.row[..]) {
            return Err(format!("capture mismatch at {}/{}, group {i}", g.program, g.shard).into());
        }
    }
    Ok(entries.len())
}

// The summary describes many programs. Only these opt in to local capture.
const PROGRAMS: [&str; 7] = [
    "alu",
    "branches",
    "jumps",
    "memory",
    "muldiv",
    "sha_extend",
    "sha_compress",
];

fn validate(summary: &str, raw: &str) -> Res<()> {
    let mut shards = BTreeMap::new();
    let mut heights = BTreeMap::new();
    for line in summary.lines() {
        let fields: Vec<_> = line.split_whitespace().collect();
        match fields.as_slice() {
            ["program", name, "shards", count] if PROGRAMS.contains(name) => {
                let n = count.parse::<u32>()?;
                if n == 0 || shards.insert(*name, n).is_some() {
                    return Err("invalid program count".into());
                }
            }
            ["trace", name, shard, chip, height] if PROGRAMS.contains(name) => {
                if heights
                    .insert(
                        (*name, shard.parse::<u32>()?, *chip),
                        height.parse::<u32>()?,
                    )
                    .is_some()
                {
                    return Err("duplicate trace".into());
                }
            }
            _ => {}
        }
    }
    for name in PROGRAMS {
        for i in 0..*shards.get(name).ok_or("missing program")? {
            if heights.get(&(name, i, "Byte")) != Some(&65536)
                || heights.get(&(name, i, "Range")) != Some(&2048)
            {
                return Err("missing or truncated lookup table".into());
            }
        }
    }
    let mut seen = BTreeSet::new();
    let mut totals = BTreeMap::new();
    for line in raw.lines() {
        let fields: Vec<_> = line.split_whitespace().collect();
        let [kind, name, shard, chip, rest @ ..] = fields.as_slice() else {
            return Err("short record".into());
        };
        let key = (*name, shard.parse::<u32>()?, *chip);
        let height = *heights.get(&key).ok_or("missing or finished chip")?;
        if key.1 >= shards[name] {
            return Err("unknown shard".into());
        }
        let total = totals.entry(key).or_insert(0usize);
        match (*kind, rest) {
            ("chip", [size, n])
                if size.parse::<u32>()? == height && n.parse::<usize>()? == *total =>
            {
                heights.remove(&key);
            }
            ("item", [row, slot, send, _, _, _, _, _, _, _]) => {
                let row = row.parse::<u32>()?;
                if row >= height
                    || !seen.insert((key, row, slot.parse::<u32>()?, send.parse::<u32>()?))
                {
                    return Err("invalid or repeated bus item".into());
                }
                *total += 1;
            }
            _ => return Err("invalid capture record or trailer".into()),
        }
    }
    if !heights.is_empty() {
        return Err("missing chip trailer".into());
    }
    Ok(())
}

fn controls(row: [u32; 9]) -> Res<Vec<(&'static str, [u32; 9])>> {
    if row[7] + 1 >= MODULUS {
        return Err("count control outside field".into());
    }
    let mut count = row;
    count[7] += 1;
    let mut tuple = row;
    tuple[2] = 256;
    let mut location = row;
    location[5] ^= 1;
    let mut both = count;
    both[8] += 1;
    let mut out = vec![
        ("count", count),
        ("tuple", tuple),
        ("location", location),
        ("unknown", both),
    ];
    if row[0] == 7 {
        let mut same = row;
        same[6] ^= 1;
        out.push(("equivalent", same));
    }
    Ok(out)
}

// A pair can remain internally balanced while disagreeing with BOTH frozen
// column counts. This is a provenance check, not a local AIR rejection.
fn paired_delta(original: [u32; 9], candidate: [u32; 9]) -> Res<u32> {
    if original[..7] != candidate[..7]
        || original[7] != original[8]
        || candidate[7] != candidate[8]
        || candidate[7] >= MODULUS
        || candidate[7] <= original[7]
    {
        return Err("not a positive paired count delta".into());
    }
    Ok(candidate[7] - original[7])
}

pub(super) fn prepare(stage: &Path, out: &Path) -> Res<()> {
    let src = stage.join("rows");
    let raw = fs::read_to_string(src.join("lookup_bus"))?;
    validate(&fs::read_to_string(src.join("summary"))?, &raw)?;
    let entries = groups(&raw)?;
    fs::create_dir(out)?;
    fs::write(out.join("lookup_bus"), &raw)?;
    let file = |name| fs::File::create(out.join(name)).map(BufWriter::new);
    let mut rows = file("lookup.rows")?;
    let mut sources = file("sources.jsonl")?;
    let mut deltas = file("capture.tsv")?;
    writeln!(deltas,"ordinal\toriginal\tprogram\tshard\tsend_line\treceive_line\top\tsent\treceived\tdelta_each")?;
    let mut index = 0;
    let mut record = |kind: &str, source: Option<usize>, row: [u32; 9]| -> Res<()> {
        let [a, b, c, d, e, f, g, h, i] = row;
        writeln!(rows, "{a} {b} {c} {d} {e} {f} {g} {h} {i}")?;
        if let Some(j) = source {
            let Group {
                program,
                shard,
                sender,
                receiver,
                row: base,
            } = entries[j];
            writeln!(
                sources,
                r#"{{"kind": "{kind}", "original": {j}, "source": ["{program}", {shard}, {sender}, {receiver}]}}"#
            )?;
            if kind == "unknown" {
                let delta = paired_delta(base, row)?;
                writeln!(
                    deltas,
                    "{index}\t{j}\t{program}\t{shard}\t{sender}\t{receiver}\t{a}\t{}\t{}\t{delta}",
                    base[7], base[8]
                )?;
            }
        } else {
            writeln!(
                sources,
                r#"{{"kind": "{kind}", "original": null, "source": null}}"#
            )?;
        }
        index += 1;
        Ok(())
    };
    for (i, g) in entries.iter().enumerate() {
        record("executor", Some(i), g.row)?;
    }
    let mut chosen = BTreeSet::new();
    for (i, g) in entries.iter().enumerate() {
        if chosen.insert((g.program, g.shard, g.row[0])) {
            for (kind, row) in controls(g.row)? {
                record(kind, Some(i), row)?;
            }
        }
    }
    record("table_fixture", None, [3, 0, 0, 128, 1, 0, 32769, 1, 1])?;
    rows.flush()?;
    sources.flush()?;
    deltas.flush()?;
    println!(
        "{} groups, {index} rows, {} paired count deltas",
        entries.len(),
        chosen.len()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn signed_balance_does_not_bind_the_two_counts() {
        let row = [7, 1, 0, 128, 0, 0, 32888, 7, 7];
        let cases = controls(row).unwrap();
        assert_eq!(cases.len(), 5);
        for (kind, trial) in cases {
            if kind == "unknown" {
                assert_eq!(paired_delta(row, trial).unwrap(), 1);
                let mut other = trial;
                other[6] ^= 1;
                assert!(paired_delta(row, other).is_err());
            } else {
                assert!(paired_delta(row, trial).is_err());
            }
        }
        assert!(paired_delta(row, row).is_err());
        let mut large = row;
        large[7] = MODULUS - 1;
        large[8] = MODULUS - 1;
        assert!(controls(large).is_err());
    }

    #[test]
    fn validates_shards_coordinates_and_complete_trailers() {
        let (mut summary, mut bus) = (String::new(), String::new());
        for name in PROGRAMS {
            summary.push_str(&format!(
                "program {name} shards 1\ntrace {name} 0 Byte 65536\ntrace {name} 0 Range 2048\n"
            ));
            bus.push_str(&format!(
                "chip {name} 0 Byte 65536 0\nchip {name} 0 Range 2048 0\n"
            ));
        }
        summary.push_str("trace alu 0 CPU 1\n");
        let item = "item alu 0 CPU 0 3 1 0 1 0 0 0 0 0\n";
        bus.push_str(item);
        assert!(validate(&summary, &bus).is_err());
        bus.push_str("chip alu 0 CPU 1 1\n");
        validate(&summary, &bus).unwrap();
        for bad in [
            bus.replace(item, &item.repeat(2))
                .replace("CPU 1 1", "CPU 1 2"),
            bus.replace("CPU 0 3", "CPU 1 3"),
            bus.replace("CPU 1 1", "CPU 1 0"),
            bus.replace("alu 0 CPU", "alu 1 CPU"),
            format!("{bus}{item}"),
        ] {
            assert!(validate(&summary, &bad).is_err());
        }
    }

    #[test]
    fn binds_all_senders_and_one_receiver() {
        let bus="item alu 0 CPU 0 1 1 0 1 10 1 0 1 0\nitem alu 0 CPU 0 2 1 0 2 10 1 0 1 0\nitem alu 0 Range 3 0 0 0 3 10 1 0 1 0\n";
        let rows = groups(bus).unwrap();
        assert_eq!(
            (rows[0].sender, rows[0].receiver, rows[0].row[7]),
            (1, 3, 3)
        );
        assert!(groups(&bus.replace("0 3 10", "0 2 10")).is_err());
        assert!(groups(&bus.replace("0 2 10", &format!("0 {} 10", MODULUS - 1))).is_err());
    }
}
