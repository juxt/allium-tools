#!/bin/sh
# The payment intake as it stands after the decisions of 2026-12-11 (allium-rnd
# frontier/showcase/allium/PaymentIntakeOnLibrary.allium, as the fixture copy in
# allium-surface tests/fixtures/2026-12-11; its header lists what the copy changes), with its
# libraries (allium-pkg tests/fixtures/library-2026-12-11) given directly.
#
# The spec names its scopes (`def quick = scope(...)`, 2026-12-11); run one with --scope, and one
# cell of the design space with --cell:
#   scripts/intake-2026-12-11.sh --scope quick --state-cap 200000
#   scripts/intake-2026-12-11.sh --scope quick --steps 15 \
#     --cell ledger-db=VolatileStore,out=Outbox,ack-point=on-applied
# With neither --scope nor --size/--steps, the scope is derived from the spec. The engine options
# still work as before (`--size 1 --size Account=2 --size Value=2 --numbers 1 --steps 12`).
# Add --state-cap and --time-cap as the ledger's limits section asks.
#
# The proof record (2026-12-12) is kept beside the fixture, not beside the temporary copy the
# explorer reads: tests/fixtures/2026-12-11/PaymentIntakeOnLibrary.allium.proofs.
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
  --proof-record crates/allium-surface/tests/fixtures/2026-12-11/PaymentIntakeOnLibrary.allium.proofs \
  "$@"
