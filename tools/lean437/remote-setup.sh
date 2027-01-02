#!/usr/bin/env bash
# Build a self-contained Lean v4.37.0 dependency layout for a host without network access.
#
#   tools/lean437/remote-setup.sh [--no-build] <directory>
#
# Run on a machine with network access, from a clean checkout of this repository. The
# directory receives the Lean toolchain, every Lake package at the revision in
# lake-manifest.json with the recorded patches applied, Mathlib's compiled cache and, unless
# --no-build is given, the compiled dependency closure of `lake build`. Nothing outside the
# directory is written. See remote-setup.md for how to install the result.
set -euo pipefail

build=1
if [ "${1:-}" = "--no-build" ]; then build=0; shift; fi
[ $# -eq 1 ] || { echo "usage: $0 [--no-build] <directory>" >&2; exit 2; }
root=$(git rev-parse --show-toplevel)
mkdir -p "$1"
out=$(cd "$1" && pwd)
[ -z "$(ls -A "$out")" ] || { echo "$out is not empty" >&2; exit 2; }
[ -z "$(git -C "$root" status --porcelain)" ] || { echo "commit or stash local changes first" >&2; exit 2; }

want=$(sed 's/.*://' "$root/lean-toolchain")
prefix=$(cd "$root" && lean --print-prefix)
"$prefix/bin/lean" --version | grep -q "version ${want#v}," || { echo "lean $want is not installed" >&2; exit 2; }

# Keep every cache and temporary file inside the output directory.
export TMPDIR="$out/tmp" MATHLIB_CACHE_DIR="$out/tmp/mathlib-cache" XDG_CACHE_HOME="$out/tmp/xdg"
export LAKE_CACHE_DIR="$out/tmp/lake-cache"
mkdir -p "$TMPDIR"

# A pristine copy of the committed tree, so the build cannot depend on local state.
stage="$out/stage"
mkdir "$stage"
git -C "$root" archive HEAD | tar -x -C "$stage"
cd "$stage"
lake resolve-deps
python3 tools/deps.py
lake exe cache get
if [ $build -eq 1 ]; then
  lake build
  python3 tools/status.py
fi
python3 tools/deps.py --check

mv "$stage/.lake/packages" "$out/packages"
cp -a "$prefix" "$out/toolchain"
commit=$(git -C "$root" rev-parse HEAD)
cd "$out"
rm -rf "$stage" "$out/tmp"

cat > "$out/env.sh" <<'EOF'
# Source this file, then run `lean437_link <repository>` once per checkout.
LEAN437_HOME=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
export PATH="$LEAN437_HOME/toolchain/bin:$PATH"
# Mathlib's cache tool must not try to download anything.
export MATHLIB_NO_CACHE_ON_UPDATE=1
lean437_link() {
  mkdir -p "$1/.lake"
  [ ! -e "$1/.lake/packages" ] || { echo "$1/.lake/packages already exists" >&2; return 1; }
  ln -s "$LEAN437_HOME/packages" "$1/.lake/packages"
  (cd "$1" && python3 tools/deps.py --check)
}
EOF

{
  echo "repository commit  $commit"
  echo "lean               $("$out/toolchain/bin/lean" --version)"
  echo "compiled closure   $([ $build -eq 1 ] && echo yes || echo "no (Mathlib cache only)")"
  echo
  echo "package revisions"
  for p in "$out"/packages/*/; do
    printf '  %-20s %s\n' "$(basename "$p")" "$(git -C "$p" rev-parse HEAD)"
  done
  echo
  echo "patches (sha256)"
  (cd "$root/tools/lean437" && sha256sum ./*.patch | sed 's/^/  /')
  echo
  echo "sizes"
  du -sh "$out/toolchain" "$out/packages" | sed 's/^/  /'
  du -sh "$out" | sed 's/^/  total /'
} > "$out/MANIFEST.txt"
cat "$out/MANIFEST.txt"
