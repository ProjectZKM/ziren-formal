//! End-to-end costs are advisory only. Every route must still check the same outputs.
use super::{ms, Res, Timing};
#[cfg(any(test, feature = "cuda"))]
use std::fs;
use std::{path::Path, time::Instant};
use zf_trace::air::{self, Chip};

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Mode {
    Cpu,
    Cuda,
    Auto,
    Both,
}

impl Mode {
    pub fn parse(s: &str) -> Res<Self> {
        match s {
            "cpu" => Ok(Self::Cpu),
            "cuda" => Ok(Self::Cuda),
            "auto" => Ok(Self::Auto),
            "both" => Ok(Self::Both),
            _ => Err("expected cpu, cuda, auto or both".into()),
        }
    }
    pub fn name(self) -> &'static str {
        match self {
            Self::Cpu => "cpu",
            Self::Cuda => "cuda",
            Self::Auto => "auto",
            Self::Both => "both",
        }
    }
}

#[derive(Debug)]
struct Cost {
    chip: Chip,
    rows: usize,
    cpu_ns: u64,
    gpu_ns: u64,
}

#[derive(Default)]
pub struct Profile(Vec<Cost>, u64, bool);
impl Profile {
    pub fn parse(text: &str, workers: usize) -> Res<Self> {
        let mut lines = text.lines();
        let head = lines
            .next()
            .ok_or("empty profile")?
            .split_whitespace()
            .collect::<Vec<_>>();
        let setup = match head.as_slice() {
            ["zf-row-cost-v1", n] if n.parse::<usize>()? == workers => 0,
            ["zf-row-cost-v2" | "zf-row-cost-v3", n, cold]
                if n.parse::<usize>()? == workers && cold.parse::<u64>()? > 0 =>
            {
                cold.parse()?
            }
            _ => return Err("invalid cost profile version, workers or setup cost".into()),
        };
        let mut costs = Vec::<Cost>::new();
        for line in lines {
            let parts: Vec<_> = line.split_whitespace().collect();
            let [name, n, c, g] = parts.as_slice() else {
                return Err("malformed cost sample".into());
            };
            let chip = match *name {
                "Lookup" => Chip::Lookup,
                "ShaExtend" => Chip::ShaExtend,
                "ShaCompress" => Chip::ShaCompress,
                "Jump" => Chip::Jump,
                "MemoryBump" => Chip::MemoryBump,
                _ => return Err("unknown profile chip".into()),
            };
            let (rows, cpu_ns, gpu_ns) = (n.parse()?, c.parse()?, g.parse()?);
            if !(1..=65536).contains(&rows)
                || cpu_ns == 0
                || gpu_ns == 0
                || costs.iter().any(|x| x.chip == chip && x.rows == rows)
            {
                return Err("invalid or duplicate cost sample".into());
            }
            costs.push(Cost {
                chip,
                rows,
                cpu_ns,
                gpu_ns,
            });
        }
        if costs.is_empty() {
            return Err("empty cost profile".into());
        }
        Ok(Self(costs, setup, head[0] == "zf-row-cost-v3"))
    }
    #[cfg(test)]
    fn prefer(&self, chip: Chip, rows: usize) -> (bool, &'static str) {
        self.route(chip, rows, true, 1)
    }
    fn route(&self, chip: Chip, rows: usize, warm: bool, repeats: u32) -> (bool, &'static str) {
        // V3 uses paired savings after rejecting unstable wins at calibration.
        // Keep the 5% margin for old profiles of independent medians.
        let ceiling = if self.2 { 100 } else { 95 };
        let near = self
            .0
            .iter()
            .filter(|c| c.chip == chip && c.rows <= rows && rows < c.rows * 2)
            .max_by_key(|c| c.rows);
        match near {
            None => (false, "no_sample"),
            Some(c) if (c.gpu_ns as u128) * 100 < (c.cpu_ns as u128) * ceiling => {
                let gain = c.cpu_ns - c.gpu_ns;
                if !warm && u128::from(gain) * u128::from(repeats) <= u128::from(self.1) {
                    (false, "cold_start")
                } else {
                    (true, "measured_cuda")
                }
            }
            _ => (false, "cpu_or_tie"),
        }
    }
}

pub struct Backend {
    pub mode: Mode,
    pub workers: usize,
    profile: Profile,
    unavailable: bool,
    pub repeats: u32,
    initialized: bool,
    host_cpu: Vec<u32>,
    #[cfg(feature = "cuda")]
    host_gpu: Vec<u32>,
    #[cfg(feature = "cuda")]
    gpu: Option<zf_trace::cuda::Device>,
}

pub struct Outcome<'a> {
    pub values: &'a [u32],
    pub cpu: Option<&'a [u32]>,
    pub time: Timing,
    pub selected: &'static str,
    pub reason: &'static str,
}

impl Backend {
    pub fn open(mode: Mode, workers: usize, profile: Profile) -> Res<Self> {
        if !(1..=256).contains(&workers) {
            return Err("invalid thread count".into());
        }
        let mut s = Self {
            mode,
            workers,
            profile,
            unavailable: false,
            repeats: 1,
            initialized: false,
            host_cpu: Vec::new(),
            #[cfg(feature = "cuda")]
            host_gpu: Vec::new(),
            #[cfg(feature = "cuda")]
            gpu: None,
        };
        if matches!(mode, Mode::Cuda | Mode::Both) {
            s.initialize()?;
        }
        Ok(s)
    }
    pub(super) fn initialize(&mut self) -> Res<()> {
        #[cfg(feature = "cuda")]
        {
            if self.gpu.is_none() {
                self.gpu = Some(zf_trace::cuda::Device::new(0)?);
                self.initialized = true;
            }
            Ok(())
        }
        #[cfg(not(feature = "cuda"))]
        Err("CUDA unavailable: rebuild with --features cuda".into())
    }
    pub fn label(&self) -> String {
        if self.mode == Mode::Cpu {
            format!("cpu-{}", self.workers)
        } else {
            self.mode.name().to_string()
        }
    }
    pub fn evaluate(&mut self, chip: Chip, rows: &[u32], dir: &Path) -> Res<Outcome<'_>> {
        let t = Instant::now();
        let (mut use_gpu, mut reason) = match self.mode {
            Mode::Cpu => (false, "explicit"),
            Mode::Cuda | Mode::Both => (true, "explicit"),
            Mode::Auto => self.profile.route(
                chip,
                rows.len() / chip.layout().width,
                self.initialized,
                self.repeats,
            ),
        };
        if self.mode == Mode::Auto && use_gpu {
            if !self.unavailable {
                if let Err(e) = self.initialize() {
                    eprintln!("CUDA unavailable during initialization: {e}");
                    self.unavailable = true;
                }
            }
            if self.unavailable {
                use_gpu = false;
                reason = "cuda_unavailable";
            }
        }
        if !use_gpu {
            air::evaluate_reusing(chip, rows, self.workers, &mut self.host_cpu)?;
            return Ok(Outcome {
                values: &self.host_cpu,
                cpu: None,
                selected: "cpu",
                reason,
                time: Timing {
                    wall: ms(t),
                    ..Default::default()
                },
            });
        }
        #[cfg(feature = "cuda")]
        {
            let (values, cost) = self
                .gpu
                .as_mut()
                .ok_or("CUDA device missing")?
                .evaluate_reusing(chip, rows, &mut self.host_gpu)?;
            let cpu = if self.mode == Mode::Both {
                air::evaluate_reusing(chip, rows, self.workers, &mut self.host_cpu)?;
                compare(chip, rows, &self.host_cpu, values, dir)?;
                Some(self.host_cpu.as_slice())
            } else {
                None
            };
            let selected = if cpu.is_some() { "both" } else { "cuda" };
            Ok(Outcome {
                values,
                cpu,
                selected,
                reason,
                time: Timing {
                    wall: ms(t),
                    upload: cost.upload_ms,
                    kernel: cost.kernel_ms,
                    download: cost.download_ms,
                },
            })
        }
        #[cfg(not(feature = "cuda"))]
        {
            let _ = dir;
            Err("CUDA backend not built".into())
        }
    }
}

#[cfg(any(test, feature = "cuda"))]
fn compare(chip: Chip, input: &[u32], cpu: &[u32], gpu: &[u32], dir: &Path) -> Res<()> {
    let layout = chip.layout();
    let n = air::validate(chip, input)?;
    if cpu.len() != n || gpu.len() != n {
        return Err("backend result length mismatch".into());
    }
    if let Some(i) = cpu.iter().zip(gpu).position(|(a, b)| a != b) {
        let r = i / layout.output_width;
        let at = r * layout.width;
        let record = format!(
            r#"{{"chip":"{}","row":{},"column":{},"input":{:?},"cpu":{},"cuda":{}}}"#,
            chip.name(),
            r,
            i % layout.output_width,
            &input[at..at + layout.width],
            cpu[i],
            gpu[i]
        );
        fs::write(dir.join("difference.json"), record)?;
        return Err(
            format!("CPU/CUDA difference at row {r}, word {i}. See difference.json").into(),
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn alternating_batches_keep_only_current_values() {
        let mut b = Backend::open(Mode::Cpu, 2, Profile::default()).unwrap();
        for (chip, n) in [
            (Chip::Jump, 128),
            (Chip::MemoryBump, 3),
            (Chip::ShaExtend, 0),
            (Chip::Lookup, 2),
            (Chip::Jump, 127),
        ] {
            let rows = vec![n; chip.layout().width * n as usize];
            b.host_cpu.fill(u32::MAX);
            let result = b.evaluate(chip, &rows, Path::new(".")).unwrap();
            assert_eq!(result.values, air::evaluate(chip, &rows, 1).unwrap());
            assert!(result.cpu.is_none());
        }
        assert!(b.evaluate(Chip::Jump, &[0], Path::new(".")).is_err());
    }

    #[test]
    fn paired_savings_respect_setup_and_the_measured_band() {
        let old = Profile::parse("zf-row-cost-v2 1 10\nShaExtend 768 100 97", 1).unwrap();
        let new = Profile::parse(
            "zf-row-cost-v3 1 10\nShaExtend 768 100 97\nMemoryBump 22528 100 100",
            1,
        )
        .unwrap();
        assert!(!old.prefer(Chip::ShaExtend, 768).0);
        assert!(new.prefer(Chip::ShaExtend, 768).0);
        assert!(!new.prefer(Chip::ShaExtend, 1536).0);
        assert!(!new.prefer(Chip::MemoryBump, 23424).0);
        assert!(!new.route(Chip::ShaExtend, 768, false, 3).0);
        assert!(new.route(Chip::ShaExtend, 768, false, 4).0);
    }

    #[test]
    fn costs_are_bounded_and_chip_specific() {
        let costs = Profile::parse(
            "zf-row-cost-v1 1\nShaExtend 48 100 94\nShaExtend 96 100 95",
            1,
        )
        .unwrap();
        for (n, expected) in [
            (47, false),
            (48, true),
            (95, true),
            (96, false),
            (192, false),
        ] {
            assert_eq!(costs.prefer(Chip::ShaExtend, n).0, expected);
            assert!(!costs.prefer(Chip::ShaCompress, n).0);
        }
        for bad in [
            "",
            "zf-row-cost-v1 2\nShaExtend 1 1 1",
            "zf-row-cost-v1 1\nShaExtend 0 1 2",
            "zf-row-cost-v1 1\nShaExtend 2 2 1\nShaExtend 2 2 3",
        ] {
            assert!(Profile::parse(bad, 1).is_err());
        }
    }
    #[test]
    fn largest_eval_buckets_are_observed() {
        let costs = Profile::parse(
            "zf-row-cost-v1 1\nShaExtend 12288 7000 3300\nShaCompress 24576 50000 18000",
            1,
        )
        .unwrap();
        for (chip, size) in [(Chip::ShaExtend, 12288), (Chip::ShaCompress, 24576)] {
            assert_eq!(costs.prefer(chip, size), (true, "measured_cuda"));
            assert_eq!(costs.prefer(chip, size * 2), (false, "no_sample"));
        }
    }
    #[test]
    fn startup_requires_enough_confirmed_work() {
        let p = Profile::parse(
            "zf-row-cost-v2 1 400000000\nShaCompress 1024 3000000 1000000",
            1,
        )
        .unwrap();
        assert_eq!(
            p.route(Chip::ShaCompress, 1024, false, 200),
            (false, "cold_start")
        );
        assert_eq!(
            p.route(Chip::ShaCompress, 1024, false, 201),
            (true, "measured_cuda")
        );
        assert_eq!(
            p.route(Chip::ShaCompress, 1024, true, 1),
            (true, "measured_cuda")
        );
        assert!(Profile::parse("zf-row-cost-v2 1 0\nShaCompress 96 40 10", 1).is_err());
    }
    #[test]
    fn save_first_mismatch() {
        let chip = Chip::ShaExtend;
        let rows = vec![1; chip.layout().width * 2];
        let cpu = air::evaluate(chip, &rows, 1).unwrap();
        let mut bad = cpu.clone();
        bad[chip.layout().output_width + 3] ^= 1;
        let dir = std::env::temp_dir().join(format!("zf-divergence-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        assert!(compare(chip, &rows, &cpu, &bad, &dir).is_err());
        let log = fs::read_to_string(dir.join("difference.json")).unwrap();
        assert!(log.contains(r#""row":1,"column":3,"input":[1,"#));
        fs::remove_file(dir.join("difference.json")).unwrap();
        fs::remove_dir(dir).unwrap();
    }
    #[cfg(not(feature = "cuda"))]
    #[test]
    fn no_device_never_means_dual_success() {
        for mode in [Mode::Both, Mode::Cuda] {
            assert!(Backend::open(mode, 1, Profile::default()).is_err());
        }
        let profile = Profile::parse("zf-row-cost-v1 1\nShaExtend 1 100 20", 1).unwrap();
        let mut b = Backend::open(Mode::Auto, 1, profile).unwrap();
        let result = b
            .evaluate(Chip::ShaExtend, &[0; 166], Path::new("."))
            .unwrap();
        assert_eq!(
            (result.selected, result.reason),
            ("cpu", "cuda_unavailable")
        );
    }
}
