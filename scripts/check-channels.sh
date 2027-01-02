#!/usr/bin/env bash
set -euo pipefail

# Check that every channel people install Allium from has the same version.
#
# Usage:
#   ./scripts/check-channels.sh                  # tools and plugin
#   ./scripts/check-channels.sh --tools [3.1.0]  # only what a tools release publishes
#
# The tools version defaults to the one in Cargo.toml. The plugin (skills and
# agents) is released from juxt/allium with version numbers of its own, so its
# channels are compared with the version there.
#
# The AUR package is reported but never fails the check, since neither CI nor
# the release script can publish it.
#
# Exits 1 if a channel is behind, 2 if one could not be read.

ROOT="$(cd "$(dirname "$0")/.." && pwd)"

usage() {
  echo "Usage: check-channels.sh [--tools [version]]" >&2
  exit 2
}

TOOLS_ONLY=false
TOOLS=""
if [[ $# -gt 0 ]]; then
  if [[ "$1" != "--tools" || $# -gt 2 ]]; then usage; fi
  TOOLS_ONLY=true
  TOOLS="${2:-}"
  TOOLS="${TOOLS#v}"
fi
if [[ -z "$TOOLS" ]]; then
  TOOLS="$(sed -n 's/^version = "\(.*\)"/\1/p' "$ROOT/Cargo.toml" | head -1)"
fi

behind=0
unread=0

# Print a URL's contents, or nothing if it can't be fetched.
fetch() {
  curl -fsSL --retry 2 --max-time 30 "$1" 2>/dev/null || true
}

report() {
  local channel="$1" found="$2" expected="$3" advisory="${4:-}"
  local status="ok"
  if [[ -z "$expected" ]]; then
    found="${found:--}"
    status="nothing to compare with"
    unread=1
  elif [[ -z "$found" ]]; then
    found="-"
    status="could not read"
    if [[ -z "$advisory" ]]; then unread=1; fi
  elif [[ "$found" != "$expected" ]]; then
    status="expected $expected"
    if [[ -n "$advisory" ]]; then
      status="$status ($advisory)"
    else
      behind=1
    fi
  fi
  printf '%-32s %-10s %s\n' "$channel" "$found" "$status"
}

# Whether something exists at a URL, as the version expected there. Only a 404
# means it is missing. Anything else that isn't a success can't be read.
version_if_present() {
  local url="$1" version="$2" code
  code="$(curl -sSL -r 0-0 -o /dev/null -w '%{http_code}' --retry 2 --max-time 30 "$url" 2>/dev/null || true)"
  case "$code" in
    200 | 206) echo "$version" ;;
    404) echo "missing" ;;
  esac
}

# The newest version of a crate that hasn't been yanked. The index has one line
# per version, oldest first.
crate_version() {
  fetch "https://index.crates.io/al/li/$1" |
    sed -n '/"yanked":false/s/^{"name":"[^"]*","vers":"\([^"]*\)".*/\1/p' | tail -1
}

json_version() {
  sed -n 's/.*"version": *"\([^"]*\)".*/\1/p' | head -1
}

github="https://github.com/juxt"
raw="https://raw.githubusercontent.com/juxt"

printf '%-32s %-10s %s\n' "CHANNEL" "VERSION" "STATUS"
report "GitHub release" \
  "$(version_if_present "$github/allium-tools/releases/download/v$TOOLS/SHA256SUMS.txt" "$TOOLS")" "$TOOLS"
report "crates.io allium-parser" "$(crate_version allium-parser)" "$TOOLS"
report "crates.io allium-cli" "$(crate_version allium-cli)" "$TOOLS"
report "Homebrew" \
  "$(fetch "$raw/homebrew-allium/HEAD/Formula/allium.rb" | sed -n 's/^  version "\(.*\)"/\1/p' | head -1)" "$TOOLS"
aur="$(fetch "https://aur.archlinux.org/rpc/v5/info?arg[]=allium-tools" |
  sed -n 's/.*"Version":"\([^"]*\)".*/\1/p')"
report "AUR" "${aur%-*}" "$TOOLS" "updated by hand"

if ! $TOOLS_ONLY; then
  plugin="$(fetch "$raw/allium/HEAD/.claude-plugin/plugin.json" | json_version)"
  echo
  # The others are compared with this one. If it can't be read, neither can they.
  report "Plugin (Claude Code)" "$plugin" "${plugin:-unknown}"
  report "Plugin (Codex)" \
    "$(fetch "$raw/allium/HEAD/.codex-plugin/plugin.json" | json_version)" "$plugin"
  if [[ -n "$plugin" ]]; then
    report "Plugin release tag" \
      "$(version_if_present "$raw/allium/refs/tags/v$plugin/.claude-plugin/plugin.json" "$plugin")" "$plugin"
  fi
  report "JUXT plugin marketplace" \
    "$(fetch "$raw/claude-plugins/HEAD/plugins/allium/.claude-plugin/plugin.json" | json_version)" "$plugin"
fi

if [[ $behind -ne 0 ]]; then exit 1; fi
if [[ $unread -ne 0 ]]; then exit 2; fi
