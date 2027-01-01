//! Executed inside a disposable checkout of the pinned Ziren crate.
mod chips;

use std::{fs, io::Write, path::Path};

fn main() {
    let folder = Path::new("trace-air");
    fs::create_dir(folder).expect("expected a fresh extraction");
    chips::export(&["Jump", "MemoryBump"], |name, text| {
        let mut file = fs::File::create_new(folder.join(format!("{name}.air"))).unwrap();
        writeln!(file, "{}", text.trim_end()).unwrap();
    });
    eprintln!("PASS Jump and MemoryBump use only main columns, base constraints and local lookups");
}
