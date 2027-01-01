//! Collect columns and native rows inside a freshly unpacked, authenticated stage.
//! The host checks the pinned Lean inventory before promoting the rows.
mod staged;
use std::{
    env,
    fs::{self, File},
    io::{self, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn source(stage: &Path, rev: &str) -> Result<PathBuf> {
    if rev.len() != 40 || !rev.bytes().all(|c| c.is_ascii_hexdigit()) {
        return Err("expected a full Ziren revision".into());
    }
    let repo = stage.join(format!("Ziren-{rev}"));
    if repo.canonicalize()? != repo || !repo.join("Cargo.lock").is_file() {
        return Err("expected an isolated source tree".into());
    }
    let picus = repo.join("crates/fv/picus/src");
    if picus.canonicalize()? != picus || !picus.join("main.rs").symlink_metadata()?.is_file() {
        return Err("invalid Picus source directory".into());
    }
    Ok(repo)
}

fn patch(repo: &Path) -> Result<()> {
    let mut child = Command::new("patch")
        .args(["--batch", "--forward", "--fuzz=0", "--quiet", "-p1"])
        .current_dir(repo)
        .stdin(Stdio::piped())
        .spawn()?;
    let sent = child
        .stdin
        .take()
        .ok_or("missing patch input")?
        .write_all(include_bytes!("columns.patch"));
    let status = child.wait()?;
    sent?;
    if !status.success() {
        return Err(format!("column patch failed: {status}").into());
    }
    File::create_new(repo.join("crates/fv/picus/src/trace_rows.rs"))?
        .write_all(include_bytes!("trace_rows.rs"))?;
    Ok(())
}

fn picus_command(profile: &str) -> Result<Command> {
    let mut cmd = Command::new("cargo");
    cmd.args(["run", "--locked", "--quiet", "-p", "zkm-picus"]);
    let prefix = match profile {
        "dev" | "trace" => {
            cmd.env("CARGO_PROFILE_DEV_DEBUG", "0").env(
                "CARGO_PROFILE_DEV_OPT_LEVEL",
                if profile == "trace" { "2" } else { "0" },
            );
            "CARGO_PROFILE_DEV"
        }
        "fast" => {
            cmd.args(["--profile", "fast"]);
            "CARGO_PROFILE_FAST"
        }
        _ => return Err("invalid Trace profile".into()),
    };
    cmd.env(format!("{prefix}_DEBUG_ASSERTIONS"), "true")
        .env(format!("{prefix}_OVERFLOW_CHECKS"), "true");
    Ok(cmd)
}

fn invoke(repo: &Path, target: &Path, stage: &Path, log: &File, args: &[&str]) -> Result<()> {
    let profile = env::var("ZF_PICUS_PROFILE").unwrap_or_else(|_| "dev".into());
    let status = picus_command(&profile)?
        .args(["--", "--all"])
        .args(args)
        .env("CARGO_TARGET_DIR", target)
        .env("PICUS_SNIPPET_DIR", stage.join("empty"))
        .current_dir(repo)
        .stderr(log.try_clone()?)
        .stdout(log.try_clone()?)
        .status()?;
    if !status.success() {
        return Err(format!("Picus failed at {}: {status}, see extract.log", args[0]).into());
    }
    Ok(())
}

fn collect(
    stage: &Path,
    rev: &str,
    target: &Path,
    cap: usize,
    mutations: usize,
    seed: u64,
    chips: &[String],
) -> Result<()> {
    let stage = stage.canonicalize()?;
    let repo = source(&stage, rev)?;
    if !target.is_absolute() {
        return Err("expected an absolute Cargo target directory".into());
    }
    for child in ["rows", "pending", "columns", "lean", "empty", "extract.log"] {
        if stage.join(child).try_exists()? {
            return Err(format!("already staged: {child}").into());
        }
    }
    let log = File::create_new(stage.join("extract.log"))?;
    fs::create_dir(stage.join("empty"))?;
    patch(&repo)?;
    let repo = if env::var("ZF_PICUS_PROFILE").as_deref() == Ok("trace") {
        // The key only selects a path. Compare every file before running Cargo.
        use std::hash::{DefaultHasher, Hash, Hasher};
        let mut key = DefaultHasher::new();
        include_bytes!("columns.patch").hash(&mut key);
        include_bytes!("trace_rows.rs").hash(&mut key);
        let dir = target.join(format!("inputs-{rev}-{:016x}", key.finish()));
        staged::checked(&repo, &dir)?
    } else {
        repo
    };
    let path = |name| {
        stage
            .join(name)
            .into_os_string()
            .into_string()
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "non-UTF8 stage"))
    };
    let (lean, columns) = (path("lean")?, path("columns")?);
    let (pending, cap, mutations, seed) = (
        path("pending")?,
        cap.to_string(),
        mutations.to_string(),
        seed.to_string(),
    );
    let mut args = vec![
        "--format",
        "lean",
        "--lean-out-dir",
        &lean,
        "--columns",
        &columns,
        "--rows",
        &pending,
        "--rows-cap",
        &cap,
        "--mutations",
        &mutations,
        "--seed",
        &seed,
    ];
    for chip in chips {
        args.extend(["--row-chip", chip.as_str()]);
    }
    invoke(&repo, target, &stage, &log, &args)?;
    if !chips.is_empty() && fs::read_to_string(stage.join("pending/selected"))? != chips.join("\n")
    {
        return Err("row selection mismatch".into());
    }
    for file in ["summary", "byte_table"] {
        if !stage.join("pending").join(file).is_file() {
            return Err(format!("missing capture {file}").into());
        }
    }
    if env::var_os("ZF_TRACE_LOOKUP").is_some() && !stage.join("pending/lookup_bus").is_file() {
        return Err("missing lookup capture".into());
    }
    Ok(())
}

fn main() -> Result<()> {
    let args: Vec<_> = env::args().skip(1).collect();
    let [stage, rev, target, cap, mutations, seed, chips @ ..] = args.as_slice() else {
        return Err("expected STAGE REV TARGET CAP MUTATIONS SEED".into());
    };
    collect(
        Path::new(stage),
        rev,
        Path::new(target),
        cap.parse()?,
        mutations.parse()?,
        seed.parse()?,
        chips,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checked_profiles() {
        for profile in ["dev", "trace", "fast"] {
            let cmd = picus_command(profile).unwrap();
            let env = |name: &str| cmd.get_envs().find(|(k, _)| k == &name).unwrap().1.unwrap();
            let key = if profile == "fast" { "FAST" } else { "DEV" };
            for check in ["DEBUG_ASSERTIONS", "OVERFLOW_CHECKS"] {
                assert_eq!(env(&format!("CARGO_PROFILE_{key}_{check}")), "true");
            }
            if profile == "fast" {
                assert!(cmd.get_args().any(|arg| arg == "fast"));
            } else {
                assert_eq!(
                    env("CARGO_PROFILE_DEV_OPT_LEVEL"),
                    if profile == "trace" { "2" } else { "0" }
                );
            }
        }
        assert!(picus_command("release").is_err());
    }
}
