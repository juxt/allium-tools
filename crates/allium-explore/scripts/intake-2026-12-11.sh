#!/bin/sh
# The payment intake as it stands after the decisions of 2026-12-11 (allium-rnd
# frontier/showcase/allium/PaymentIntakeOnLibrary.allium, as the fixture copy in
# allium-surface tests/fixtures/2026-12-11 with its history placeholders in provisional forms),
# with its libraries (allium-pkg tests/fixtures/library-2026-12-11) given directly.
#
# The default scope is undecided, so every run states its own. Two that the report of 2026-12-11
# used:
#   scripts/intake-2026-12-11.sh --size 1 --size Account=2 --size Value=2 --numbers 1 --steps 12
#   scripts/intake-2026-12-11.sh --size 2 --size source.Partition=1 --size source.Consumer=1 \
#     --size Currency=1 --size Value=2 --numbers 1 --steps 9
# Add --state-cap and --time-cap as the ledger's limits section asks.
#
# Build first: cargo build --release -p allium-explore
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tools=$(cd "$here/../../.." && pwd)
cd "$tools"
spec=$(mktemp)
trap 'rm -f "$spec"' EXIT
# The imports name the libraries through a project's lock; here they are given directly.
grep -v '^import ' crates/allium-surface/tests/fixtures/2026-12-11/PaymentIntakeOnLibrary.allium > "$spec"
lib=crates/allium-pkg/tests/fixtures/library-2026-12-11
target/release/allium-explore "$spec" \
  --library "$lib/log" --library "$lib/kafka-3-7-1" --library "$lib/store" \
  "$@"
