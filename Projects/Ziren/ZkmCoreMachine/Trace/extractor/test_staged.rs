//! Exercise the same source comparator and target selector as both extractors.
//! The small local Cargo package makes build and no-build outcomes observable.
mod staged;

use std::{
    collections::BTreeSet,
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

fn build(root: &Path, name: &str, src: &str, generator: &[u8], fresh: bool) -> PathBuf {
    let dir = root.join(name);
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(
        dir.join("Cargo.toml"),
        "[workspace]\n[package]\nname='probe'\nversion='0.1.0'\nedition='2021'\n",
    )
    .unwrap();
    let lock = "version = 4\n[[package]]\nname = 'probe'\nversion = '0.1.0'\n";
    fs::write(
        dir.join("Cargo.lock"),
        if name == "lock" {
            format!("# new\n{lock}")
        } else {
            lock.into()
        },
    )
    .unwrap();
    if name == "toolchain" {
        let tool = Command::new("rustup")
            .args(["show", "active-toolchain"])
            .output()
            .unwrap();
        assert!(tool.status.success());
        let t = std::str::from_utf8(&tool.stdout)
            .unwrap()
            .split_whitespace()
            .next()
            .unwrap();
        fs::write(
            dir.join("rust-toolchain.toml"),
            format!("[toolchain]\nchannel = '{t}'\n"),
        )
        .unwrap();
    }
    let patch = if name == "patch" {
        "patched"
    } else {
        "original"
    };
    fs::write(dir.join("columns.patch"), patch).unwrap();
    fs::write(dir.join("src/main.rs"),format!(
        r#"fn main() {{print!("{{}} {{}} {{}}", "{src}", include_str!("../columns.patch"), cfg!(trial));}}"#
    )).unwrap();
    let (verified, target) = staged::prepare(&dir, &root.join("build"), &[generator]).unwrap();
    let output = Command::new("cargo")
        .args(["build", "--locked", "--offline", "--message-format=json"])
        .current_dir(verified)
        .env("CARGO_TARGET_DIR", &target)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let record = std::str::from_utf8(&output.stdout)
        .unwrap()
        .lines()
        .find(|s| s.contains("\"reason\":\"compiler-artifact\""))
        .unwrap();
    assert!(
        record.contains(&format!("\"fresh\":{fresh}")),
        "{name}: {record}"
    );
    let executable = target.join("debug/probe");
    let ran = Command::new(executable).output().unwrap();
    assert!(ran.status.success());
    assert_eq!(
        ran.stdout,
        format!("{src} {patch} {}", name == "flags").as_bytes()
    );
    println!("PASS {name} fresh={fresh}");
    target
}

fn main() {
    let root = env::temp_dir().join(format!("trace-invalidation-{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    let root = root.canonicalize().unwrap();
    let base = build(&root, "cold", "v1", b"generator", false);
    assert_eq!(base, build(&root, "warm", "v1", b"generator", true));
    let mut targets = BTreeSet::from([base.clone()]);
    for name in ["source", "lock", "toolchain", "generator", "patch"] {
        let src = if name == "source" { "v2" } else { "v1" };
        let generator: &[u8] = if name == "generator" {
            b"new"
        } else {
            b"generator"
        };
        assert!(targets.insert(build(&root, name, src, generator, false)));
    }
    assert_eq!(base, build(&root, "restore", "v1", b"generator", true));
    // This standalone process has no other threads.
    env::set_var("CARGO_ENCODED_RUSTFLAGS", "--cfg\u{1f}trial");
    assert!(targets.insert(build(&root, "flags", "v1", b"generator", false)));
    fs::remove_dir_all(root).unwrap();
}
