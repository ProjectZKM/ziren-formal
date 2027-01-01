//! Check the single-cell controls already emitted by extractor/trace_rows.rs.
//! The independent reference comes from replay::load, never from CPU or CUDA.
use crate::{air::MODULUS, replay::Batch};
use std::collections::BTreeMap;

pub const DEFAULT_SEED: u64 = 20261231;

// The SHA modules have no preprocessed cells. Keep this independent of the
// extractor, including the draw consumed when a candidate equals the old value.
struct Schedule(u64);

impl Schedule {
    fn new(seed: u64, stem: &str) -> Self {
        Self(
            seed ^ stem
                .bytes()
                .fold(0u64, |h, b| h.wrapping_mul(131) ^ b as u64),
        )
    }

    fn draw(&mut self, n: u64) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        (z ^ (z >> 31)) % n
    }

    fn select(&mut self, indices: &[usize]) -> usize {
        indices[self.draw(indices.len() as u64) as usize]
    }

    fn replacement(&mut self, old: u32) -> u32 {
        let (x, p) = (u64::from(old), u64::from(MODULUS));
        loop {
            let y = match self.draw(10) {
                0 => x + 1,
                1 => x + p - 1,
                2 => 0,
                3 => 1,
                4 => self.draw(256),
                5 => self.draw(65536),
                6 => x + 256,
                7 => p - x,
                8 => x + (1 << self.draw(31)),
                _ => self.draw(p),
            } % p;
            if x != y {
                return y as u32;
            }
        }
    }
}

#[derive(Debug, Default)]
pub struct Report {
    pub seed: u64,
    pub rows: usize,
    pub mutated: usize,
    pub harmful: usize,
    pub equivalent: usize,
    pub unknown: usize,
    pub cpu_missed: usize,
    pub gpu_missed: usize,
    pub cpu_mismatches: usize,
    pub gpu_mismatches: usize,
    pub cpu_verdict_mismatches: usize,
    pub gpu_verdict_mismatches: usize,
    pub gpu_checked: bool,
    chip: &'static str,
    examples: BTreeMap<&'static str, String>,
    cases: Vec<String>,
    pub(crate) pending: Vec<(usize, usize, usize)>,
}

impl Report {
    pub fn ok(&self) -> bool {
        self.mutated > 0 && self.cpu_mismatches == 0 && self.gpu_mismatches == 0
    }

    pub fn json(&self) -> String {
        let gpu = |n: usize| {
            if self.gpu_checked {
                n.to_string()
            } else {
                "null".into()
            }
        };
        let examples = self
            .examples
            .iter()
            .map(|(k, v)| format!(r#""{k}":{v}"#))
            .collect::<Vec<_>>()
            .join(",");
        format!(
            concat!(
                r#"{{"chip":"{}","seed":{},"rows":{},"mutated":{},"ok":{},"#,
                r#""harmful":{},"equivalent":{},"unknown":{},"gpu_checked":{},"#,
                r#""cpu_missed":{},"gpu_missed":{},"cpu_mismatches":{},"gpu_mismatches":{},"#,
                r#""cpu_verdict_mismatches":{},"gpu_verdict_mismatches":{},"examples":{{{}}}}}"#
            ),
            self.chip,
            self.seed,
            self.rows,
            self.mutated,
            self.ok(),
            self.harmful,
            self.equivalent,
            self.unknown,
            self.gpu_checked,
            self.cpu_missed,
            gpu(self.gpu_missed),
            self.cpu_mismatches,
            gpu(self.gpu_mismatches),
            self.cpu_verdict_mismatches,
            gpu(self.gpu_verdict_mismatches),
            examples
        )
    }

    pub fn cases_json(&self) -> String {
        format!("[{}]", self.cases.join(","))
    }
}

#[derive(Clone, Copy)]
struct Reference<'a> {
    stem: &'a str,
    tag: &'a str,
    main: &'a [u32],
    fixed: &'a [(usize, u32)],
    output: &'a [u32],
}

fn difference(want: &[u32], actual: &[u32]) -> Option<usize> {
    want.iter().zip(actual).position(|(x, y)| x != y)
}

fn observed(want: &[u32], actual: &[u32], accepted: usize) -> String {
    let first = match difference(want, actual) {
        Some(i) => format!(
            r#"{{"index":{i},"expected":{},"actual":{}}}"#,
            want[i], actual[i]
        ),
        None => "null".into(),
    };
    format!(
        r#"{{"verdict":{},"first_difference":{first}}}"#,
        actual[accepted]
    )
}

/// A failed audit is an error in the corpus or execution, never a detection.
/// A backend disagreement instead returns a report with ok() == false.
pub fn audit(batch: &Batch, seed: u64, cpu: &[u32], gpu: Option<&[u32]>) -> Result<Report, String> {
    let shape = batch.chip.layout();
    let rows = batch
        .rows
        .iter()
        .map(|row| Reference {
            stem: &row.stem,
            tag: &row.tag,
            main: &row.main,
            fixed: &row.fixed,
            output: &row.expected,
        })
        .collect::<Vec<_>>();
    inspect(
        batch.chip.name(),
        shape.width,
        shape.output_width,
        &rows,
        seed,
        cpu,
        gpu,
    )
}

fn inspect(
    chip: &'static str,
    width: usize,
    stride: usize,
    rows: &[Reference<'_>],
    seed: u64,
    cpu: &[u32],
    gpu: Option<&[u32]>,
) -> Result<Report, String> {
    let len = rows
        .len()
        .checked_mul(stride)
        .ok_or("batch size overflow")?;
    if len == 0 || cpu.len() != len || gpu.is_some_and(|v| v.len() != len) {
        return Err(format!(
            "{chip}: expected {len} output words per backend, nonempty"
        ));
    }
    let verdict = stride - 1;
    let mut report = Report {
        chip,
        seed,
        rows: rows.len(),
        gpu_checked: gpu.is_some(),
        ..Report::default()
    };
    let mut groups = BTreeMap::new();
    for (i, row) in rows.iter().enumerate() {
        // The corpus identifiers are ASCII words. Restrict the strings copied
        // into JSON rather than giving Rust string escapes JSON semantics.
        let valid = |s: &str| {
            !s.is_empty()
                && s.bytes()
                    .all(|c| c.is_ascii_alphanumeric() || b" _.-".contains(&c))
        };
        if !valid(row.stem)
            || !valid(row.tag)
            || row.main.len() != width
            || row.main.iter().any(|&x| x >= MODULUS)
            || row.output.len() != stride
            || row.output[verdict] > 1
            || row.fixed.iter().any(|&(c, x)| row.main.get(c) != Some(&x))
        {
            return Err(format!("{chip}: invalid reference at row {i}"));
        }
        groups.entry(row.stem).or_insert_with(Vec::new).push(i);
    }

    let mut draws = None;
    for (stem, indices) in groups {
        let split = indices
            .iter()
            .position(|&i| rows[i].tag.starts_with("mutated "))
            .unwrap_or(indices.len());
        let (originals, mutations) = indices.split_at(split);
        let fixed = rows[indices[0]].fixed;
        if indices.iter().any(|&i| rows[i].fixed != fixed)
            || originals
                .iter()
                .any(|&i| !rows[i].tag.starts_with("real ") && rows[i].tag != "zero 0 0")
        {
            return Err(format!("{stem}: inconsistent fixed columns or source tags"));
        }
        let bases = match originals {
            [rest @ .., last] if !rest.is_empty() && rows[*last].tag == "zero 0 0" => rest,
            _ => originals,
        };
        if bases.len() > 1 && bases.iter().any(|&i| rows[i].tag == "zero 0 0") {
            return Err(format!("{stem}: misplaced zero row"));
        }
        let free: Vec<_> = (0..width)
            .filter(|&c| !fixed.iter().any(|&(k, _)| k == c))
            .collect();
        if bases.is_empty() || (free.is_empty() && !mutations.is_empty()) {
            return Err(format!("{stem}: missing source rows or mutable columns"));
        }
        // The extractor uses one --mutations count for every eligible module.
        if !free.is_empty() && mutations.len() != *draws.get_or_insert(mutations.len()) {
            return Err(format!("{stem}: inconsistent mutation count"));
        }
        let mut rng = Schedule::new(seed, stem);
        for (ordinal, &i) in mutations.iter().enumerate() {
            let base_index = rng.select(bases);
            let base = &rows[base_index];
            let row = &rows[i];
            let column = rng.select(&free);
            let old = base.main[column];
            let new = rng.replacement(old);
            let source = base.tag.strip_prefix("real ").unwrap_or(base.tag);
            let expected = format!("mutated {source} main {column} {old} {new}");
            if row.tag != expected
                || row.main[column] != new
                || row.main[..column] != base.main[..column]
                || row.main[column + 1..] != base.main[column + 1..]
            {
                return Err(format!(
                    "{stem} row {i}, seed {seed}, draw {ordinal}: expected only {expected}"
                ));
            }

            let harmful = base.output[verdict] == 1 && row.output[verdict] == 0;
            let class = if harmful {
                report.harmful += 1;
                "harmful"
            } else if row.output == base.output {
                report.equivalent += 1;
                "equivalent"
            } else {
                report.unknown += 1;
                report.pending.push((base_index, i, ordinal));
                "unknown"
            };
            report.mutated += 1;
            let range = i * stride..(i + 1) * stride;
            let actual = &cpu[range.clone()];
            let device = gpu.map(|v| &v[range]);
            let cpu_miss = harmful && actual[verdict] == 1;
            let gpu_miss = harmful && device.is_some_and(|v| v[verdict] == 1);
            report.cpu_missed += usize::from(cpu_miss);
            report.gpu_missed += usize::from(gpu_miss);
            let record = format!(
                concat!(
                    r#""stem":"{}","ordinal":{},"row":{},"base_index":{},"source":"{}","#,
                    r#""seed":{},"reference_change":{},"#,
                    r#""column":{},"old":{},"new":{},"class":"{}","base_verdict":{},"reference":{},"#,
                    r#""cpu":{},"gpu":{}"#
                ),
                stem,
                ordinal,
                i,
                base_index,
                source,
                seed,
                observed(base.output, row.output, verdict),
                column,
                old,
                new,
                class,
                base.output[verdict],
                row.output[verdict],
                observed(row.output, actual, verdict),
                device.map_or_else(|| "null".into(), |v| observed(row.output, v, verdict))
            );
            let example = || format!(r#"{{{record},"base_input":{:?}}}"#, base.main);
            report.examples.entry(class).or_insert_with(example);
            if cpu_miss {
                report.examples.entry("cpu_missed").or_insert_with(example);
            }
            if gpu_miss {
                report.examples.entry("gpu_missed").or_insert_with(example);
            }
            report.cases.push(format!("{{{record}}}"));
        }
    }
    if report.mutated == 0 {
        return Err(format!("{chip}: no mutations to audit"));
    }
    for (backend, outputs, mismatches, changed) in [
        (
            "cpu_mismatch",
            Some(cpu),
            &mut report.cpu_mismatches,
            &mut report.cpu_verdict_mismatches,
        ),
        (
            "gpu_mismatch",
            gpu,
            &mut report.gpu_mismatches,
            &mut report.gpu_verdict_mismatches,
        ),
    ] {
        let Some(outputs) = outputs else { continue };
        for (i, (row, out)) in rows.iter().zip(outputs.chunks_exact(stride)).enumerate() {
            if out[verdict] > 1 {
                return Err(format!("{chip} {backend}: invalid verdict at row {i}"));
            }
            if row.output != out {
                *mismatches += 1;
                *changed += usize::from(row.output[verdict] != out[verdict]);
                report.examples.entry(backend).or_insert_with(|| format!(
                    r#"{{"stem":"{}","row":{i},"tag":"{}","input":{:?},"reference":{},"actual":{}}}"#,
                    row.stem, row.tag, row.main, row.output[verdict], observed(row.output, out, verdict)
                ));
            }
        }
    }
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    // Independent fixed vectors, two free columns separated by a fixed one.
    const STEM: &str = "ShaExtend.ShaExtend";
    const HIGH: u32 = MODULUS - 1;
    fn control(
        tag: &'static str,
        main: &'static [u32],
        output: &'static [u32],
    ) -> Reference<'static> {
        Reference {
            stem: STEM,
            tag,
            main,
            output,
            fixed: &[(1, 0)],
        }
    }
    fn fixture() -> Vec<Reference<'static>> {
        vec![
            control("real program 0 0", &[0, 0, 2], &[0, 1]),
            control("real program 0 1", &[5, 0, HIGH], &[0, 1]),
            control("zero 0 0", &[0, 0, 0], &[0, 1]),
            control("mutated program 0 1 main 0 5 37", &[37, 0, HIGH], &[3, 0]),
            control("mutated program 0 0 main 2 2 1", &[0, 0, 1], &[0, 1]),
            control("mutated program 0 0 main 2 2 34", &[0, 0, 34], &[4, 1]),
        ]
    }
    fn outputs(rows: &[Reference<'_>]) -> Vec<u32> {
        rows.iter().flat_map(|r| r.output.iter().copied()).collect()
    }
    fn run(rows: &[Reference<'_>]) -> Result<Report, String> {
        inspect("ShaExtend", 3, 2, rows, DEFAULT_SEED, &outputs(rows), None)
    }

    #[test]
    fn fixed_vectors_and_module_local_draws() {
        let mut rows = fixture();
        let report = run(&rows).unwrap();
        assert!(report.ok());
        assert_eq!(
            (report.harmful, report.equivalent, report.unknown),
            (1, 1, 1)
        );
        assert!(report.json().contains(r#""gpu_missed":null"#));
        assert!(report
            .cases_json()
            .contains(r#""base_index":1,"source":"program 0 1""#));
        let mut other = fixture();
        other[3] = control(
            "mutated program 0 1 main 0 5 2130706428",
            &[2130706428, 0, HIGH],
            &[3, 0],
        );
        other[4] = control(
            "mutated program 0 1 main 2 2130706432 2130706431",
            &[5, 0, HIGH - 1],
            &[3, 0],
        );
        other[5] = control(
            "mutated program 0 1 main 0 5 134217733",
            &[134217733, 0, HIGH],
            &[3, 0],
        );
        for row in &mut other {
            row.stem = "ShaCompress.ShaCompress_is_finalize";
        }
        rows.extend(other);
        let report = run(&rows).unwrap();
        assert_eq!((report.mutated, report.harmful), (6, 4));
        rows.pop();
        assert!(run(&rows).is_err());
    }

    #[test]
    fn misses_and_same_verdict_field_differences_are_separate() {
        let rows = fixture();
        let mut cpu = outputs(&rows);
        let mut gpu = cpu.clone();
        cpu[0] += 1; // base row only
        gpu[7] = 1; // harmful mutation accepted
        gpu[10] += 1; // same verdict, different payload
        let report = inspect("ShaExtend", 3, 2, &rows, DEFAULT_SEED, &cpu, Some(&gpu)).unwrap();
        assert!(!report.ok());
        assert_eq!(
            (
                report.cpu_missed,
                report.cpu_mismatches,
                report.cpu_verdict_mismatches
            ),
            (0, 1, 0)
        );
        assert_eq!(
            (
                report.gpu_missed,
                report.gpu_mismatches,
                report.gpu_verdict_mismatches
            ),
            (1, 2, 1)
        );
        assert!(report
            .json()
            .contains(r#""gpu_missed":{"stem":"ShaExtend.ShaExtend""#));
        assert!(report
            .cases_json()
            .contains(r#""first_difference":{"index":1,"expected":0,"actual":1}"#));
    }

    #[test]
    fn stale_seed_arbitrary_edit_extra_column_or_wrong_tag_is_an_error() {
        let rows = fixture();
        assert!(inspect("ShaExtend", 3, 2, &rows, 1, &outputs(&rows), None).is_err());
        for bad in [
            control("mutated program 0 1 main 0 5 36", &[36, 0, HIGH], &[3, 0]),
            control("mutated program 0 1 main 0 5 37", &[37, 0, 0], &[3, 0]),
            control("mutated program 0 0 main 0 5 37", &[37, 0, HIGH], &[3, 0]),
            control("mutated program 0 1 main 0 5 37", &[37, 1, HIGH], &[3, 0]),
        ] {
            let mut r = rows.clone();
            r[3] = bad;
            assert!(run(&r).is_err());
        }
    }

    #[test]
    fn zero_is_eligible_only_as_the_sole_source() {
        let mut rows = vec![
            control("zero 0 0", &[0, 0, 0], &[0, 0]),
            control("mutated zero 0 0 main 0 0 32", &[32, 0, 0], &[1, 0]),
        ];
        let report = run(&rows).unwrap();
        assert_eq!((report.harmful, report.unknown), (0, 1));
        rows.insert(0, fixture()[0]);
        assert!(run(&rows).is_err());
    }

    #[test]
    fn no_empty_or_invalid_execution_counts_as_a_detection() {
        let rows = fixture();
        assert!(run(&rows[..3]).is_err());
        assert!(run(&rows[3..]).is_err());
        let mut cpu = outputs(&rows);
        assert!(inspect(
            "ShaExtend",
            3,
            2,
            &rows,
            DEFAULT_SEED,
            &cpu,
            Some(&cpu[..4])
        )
        .is_err());
        cpu[7] = 2;
        assert!(inspect("ShaExtend", 3, 2, &rows, DEFAULT_SEED, &cpu, None).is_err());
    }
}
