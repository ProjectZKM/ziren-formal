//! Cargo must see the same source path across fresh captures. The staging tree
//! is authoritative. Never decide source equality from a cache key or mtime.
use std::{
    fs, io,
    path::{Path, PathBuf},
};

fn mirror(src: &Path, dst: &Path, create: bool) -> io::Result<()> {
    if create {
        fs::create_dir(dst)?;
    }
    if !dst.symlink_metadata()?.is_dir() {
        return Err(io::Error::other("invalid cached source directory"));
    }
    let mut count = 0;
    for item in fs::read_dir(src)? {
        let item = item?;
        let source = item.path();
        let cached = dst.join(item.file_name());
        let kind = item.file_type()?;
        if kind.is_dir() {
            mirror(&source, &cached, create)?;
        } else if !kind.is_file() {
            return Err(io::Error::other("nonregular staged input"));
        } else if create {
            fs::copy(source, cached)?;
        } else if !cached.symlink_metadata()?.is_file() || fs::read(&source)? != fs::read(&cached)?
        {
            return Err(io::Error::other(format!(
                "changed input {}",
                cached.display()
            )));
        }
        count += 1;
    }
    if !create && fs::read_dir(dst)?.count() != count {
        return Err(io::Error::other("unexpected cached source entries"));
    }
    Ok(())
}

pub fn checked(src: &Path, root: &Path) -> io::Result<PathBuf> {
    fs::create_dir_all(root)?;
    let dest = root.join("source");
    if !dest.try_exists()? {
        let temp = root.join(format!("new-{}", std::process::id()));
        mirror(src, &temp, true)?;
        if let Err(e) = fs::rename(&temp, &dest) {
            // A concurrent builder may have published the same inputs first.
            fs::remove_dir_all(temp)?;
            if !dest.try_exists()? {
                return Err(e);
            }
        }
    }
    mirror(src, &dest, false)?;
    Ok(dest)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn inputs_are_compared_on_every_hit() -> io::Result<()> {
        let base = std::env::temp_dir().join(format!("trace-source-{}", std::process::id()));
        fs::create_dir(&base)?;
        let src = base.join("src");
        let cache = base.join("cache");
        fs::create_dir_all(src.join("nested"))?;
        let input = src.join("nested/data");
        fs::write(&input, "v1")?;
        let tree = checked(&src, &cache)?;
        let file = tree.join("nested/data");
        assert_eq!(checked(&src, &cache)?, tree);
        fs::write(&input, "v2")?;
        assert!(checked(&src, &cache).is_err());
        fs::write(&input, "v1")?;
        fs::write(tree.join("extra"), "")?;
        assert!(checked(&src, &cache).is_err());
        fs::remove_file(tree.join("extra"))?;
        fs::write(&file, "xx")?;
        assert!(checked(&src, &cache).is_err());
        fs::remove_file(&file)?;
        assert!(checked(&src, &cache).is_err());
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(&input, &file)?;
            assert!(checked(&src, &cache).is_err());
        }
        fs::remove_dir_all(base)
    }
}
