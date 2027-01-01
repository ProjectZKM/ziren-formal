//! Build from verified stable inputs, but execute in the fresh output directory.
mod staged;

use std::{env, path::Path, process::Command};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let target = env::args_os().nth(1).ok_or("missing target")?;
    let target = Path::new(&target);
    if !target.is_absolute() {
        return Err("expected an absolute Cargo target".into());
    }
    let repo = env::current_dir()?;
    let (verified, target) = staged::prepare(
        &repo,
        target,
        &[
            include_bytes!("air_driver.rs"),
            include_bytes!("machine.py"),
        ],
    )?;
    let status = Command::new("cargo")
        .args([
            "run",
            "--locked",
            "-p",
            "zkm-core-machine",
            "--no-default-features",
            "--bin",
            "formal-trace",
            "--manifest-path",
        ])
        .arg(verified.join("Cargo.toml"))
        .env("CARGO_TARGET_DIR", target)
        .env("CARGO_PROFILE_DEV_DEBUG", "0")
        .status()?;
    if !status.success() {
        return Err(format!("AIR extraction failed: {status}").into());
    }
    Ok(())
}
