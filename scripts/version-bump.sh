#!/usr/bin/env bash
set -euo pipefail

# Bump package versions across the monorepo.
# See docs/versioning.md for the versioning policy.
#
# Usage:
#   ./scripts/version-bump.sh [--dry-run] <version>
#
# Examples:
#   ./scripts/version-bump.sh 1.0.0
#   ./scripts/version-bump.sh --dry-run 1.0.0

DRY_RUN=false
VERSION=""

for arg in "$@"; do
  case "$arg" in
    --dry-run) DRY_RUN=true ;;
    -*) echo "Unknown flag: $arg" >&2; exit 1 ;;
    *) VERSION="$arg" ;;
  esac
done

if [[ -z "$VERSION" ]]; then
  echo "Usage: version-bump.sh [--dry-run] <version>" >&2
  exit 1
fi

if ! [[ "$VERSION" =~ ^[0-9]+\.[0-9]+\.[0-9]+$ ]]; then
  echo "Error: version must be in semver format (e.g. 1.0.0)" >&2
  exit 1
fi

ROOT="$(cd "$(dirname "$0")/.." && pwd)"

update_json_version() {
  local file="$1"
  local full_path="$ROOT/$file"

  if [[ ! -f "$full_path" ]]; then
    echo "  SKIP  $file (not found)"
    return
  fi

  local current
  current=$(grep -m1 '"version"' "$full_path" | sed 's/.*"version": *"\([^"]*\)".*/\1/')

  if [[ "$current" == "$VERSION" ]]; then
    echo "  OK    $file (already $VERSION)"
    return
  fi

  if $DRY_RUN; then
    echo "  WOULD $file: $current -> $VERSION"
  else
    sed -i '' "s/\"version\": *\"$current\"/\"version\": \"$VERSION\"/" "$full_path"
    echo "  SET   $file: $current -> $VERSION"
  fi
}

update_cargo_version() {
  local file="$1"
  local full_path="$ROOT/$file"

  if [[ ! -f "$full_path" ]]; then
    echo "  SKIP  $file (not found)"
    return
  fi

  local current
  current=$(grep -m1 '^version' "$full_path" | sed 's/.*"\([^"]*\)".*/\1/')

  if [[ "$current" == "$VERSION" ]]; then
    echo "  OK    $file (already $VERSION)"
    return
  fi

  if $DRY_RUN; then
    echo "  WOULD $file: $current -> $VERSION"
  else
    sed -i '' "s/^version = \"$current\"/version = \"$VERSION\"/" "$full_path"
    echo "  SET   $file: $current -> $VERSION"
  fi
}

# The CLI and the WASM bindings require the parser at exactly the workspace
# version (`[workspace.dependencies]` in Cargo.toml), so a published CLI builds
# against the parser released with it. Cargo refuses to resolve while the two
# disagree, so this runs before the lockfile sync.
PARSER_REQUIREMENT='^allium-parser = { path = "crates/allium-parser", version = "=[^"]*" }$'

# Checked before anything is written, so a missing requirement leaves no file
# half bumped.
check_parser_requirement() {
  if ! grep -q "$PARSER_REQUIREMENT" "$ROOT/Cargo.toml"; then
    echo "Error: Cargo.toml has no exact allium-parser requirement in [workspace.dependencies]" >&2
    exit 1
  fi
}

update_parser_requirement() {
  local file="Cargo.toml"
  local full_path="$ROOT/$file"
  local pattern="$PARSER_REQUIREMENT"

  local current
  current=$(grep -m1 "$pattern" "$full_path" | sed 's/.*version = "=\([^"]*\)".*/\1/')

  if [[ "$current" == "$VERSION" ]]; then
    echo "  OK    $file allium-parser requirement (already =$VERSION)"
    return
  fi

  if $DRY_RUN; then
    echo "  WOULD $file allium-parser requirement: =$current -> =$VERSION"
  else
    sed -i '' "s/^\(allium-parser = { path = \"crates\/allium-parser\", version = \"=\)$current\"/\1$VERSION\"/" "$full_path"
    echo "  SET   $file allium-parser requirement: =$current -> =$VERSION"
  fi
}

# Keep the workspace crate versions in Cargo.lock in step with Cargo.toml, so a
# release commit (`git add -A`) captures a synced lockfile and `--locked` builds
# keep working. `--workspace` touches only the workspace members; `--offline`
# keeps it a pure version sync with no index refresh or external-dep drift.
sync_cargo_lockfile() {
  if [[ ! -f "$ROOT/Cargo.lock" ]]; then
    echo "  SKIP  Cargo.lock (not found)"
    return
  fi
  if $DRY_RUN; then
    echo "  WOULD Cargo.lock: sync workspace crate versions to $VERSION"
  else
    cargo update --workspace --offline --manifest-path "$ROOT/Cargo.toml" >/dev/null
    echo "  SET   Cargo.lock: workspace crate versions synced to $VERSION"
  fi
}

check_parser_requirement

echo "Version bump -> $VERSION"
if $DRY_RUN; then
  echo "(dry run — no files will be modified)"
fi
echo ""

# Cargo workspace
update_cargo_version "Cargo.toml"
update_parser_requirement
sync_cargo_lockfile

# npm packages
update_json_version "package.json"
update_json_version "packages/allium-lsp/package.json"
update_json_version "extensions/allium/package.json"
echo ""
echo "Done."
