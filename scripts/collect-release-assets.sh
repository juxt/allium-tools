#!/usr/bin/env bash
set -euo pipefail

# Gather the files for a GitHub release into one directory, with a
# SHA256SUMS.txt that covers all of them. Fails if an expected file is missing,
# so a release is never published incomplete.
#
# Usage:
#   ./scripts/collect-release-assets.sh <version> <artifacts-dir> <out-dir>
#
# <artifacts-dir> holds one subdirectory per workflow artifact, as
# actions/download-artifact leaves them.

if [[ $# -ne 3 ]]; then
  echo "Usage: collect-release-assets.sh <version> <artifacts-dir> <out-dir>" >&2
  exit 1
fi

VERSION="$1"
ARTIFACTS="$2"
OUT="$3"

ASSETS=(
  "allium-x86_64-unknown-linux-gnu/allium-x86_64-unknown-linux-gnu.tar.gz"
  "allium-aarch64-unknown-linux-gnu/allium-aarch64-unknown-linux-gnu.tar.gz"
  "allium-x86_64-apple-darwin/allium-x86_64-apple-darwin.tar.gz"
  "allium-aarch64-apple-darwin/allium-aarch64-apple-darwin.tar.gz"
  "allium-x86_64-pc-windows-msvc/allium-x86_64-pc-windows-msvc.zip"
  "allium-release-artifacts/allium-vscode-$VERSION.vsix"
  "allium-release-artifacts/allium-lsp-$VERSION.tar.gz"
)

# The bottle's name includes the macOS version it was built on.
shopt -s nullglob
bottles=("$ARTIFACTS"/allium-bottle-*/"allium-$VERSION".*.bottle.tar.gz)
shopt -u nullglob

missing=0
for asset in "${ASSETS[@]}"; do
  if [[ ! -f "$ARTIFACTS/$asset" ]]; then
    echo "Error: missing $asset" >&2
    missing=1
  fi
done
if [[ ${#bottles[@]} -eq 0 ]]; then
  echo "Error: missing the Homebrew bottle for $VERSION" >&2
  missing=1
fi
if [[ $missing -ne 0 ]]; then
  exit 1
fi

mkdir -p "$OUT"
for asset in "${ASSETS[@]}"; do
  cp "$ARTIFACTS/$asset" "$OUT/"
done
cp "${bottles[@]}" "$OUT/"

cd "$OUT"
rm -f SHA256SUMS.txt
if command -v sha256sum >/dev/null 2>&1; then
  sha256sum ./*.tar.gz ./*.vsix ./*.zip > SHA256SUMS.txt
else
  shasum -a 256 ./*.tar.gz ./*.vsix ./*.zip > SHA256SUMS.txt
fi
ls -1
