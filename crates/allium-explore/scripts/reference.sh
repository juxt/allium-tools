#!/bin/sh
# The reference run: the payment intake on the library, at the scope of the reference ledger
# (allium-rnd frontier/increments/increment-1-results/on-library.txt): 2 of each open type, with
# Partition, Consumer and Currency at 1, numbers up to 1, runs up to 7 steps, with both stored
# proof files. A candidate default scope is judged by whether it reproduces every verdict and
# shortest counterexample of this run (2026-12-11: `--size 2 --numbers 1 --steps 6` does, in
# about 500 s; 1 of each reproduces 21 of 50).
#
#   scripts/reference.sh [extra options...]   e.g. --json, or a different --steps
#
# ALLIUM_RND points at the allium-rnd checkout (default: ../allium-rnd beside allium-tools).
# Build first: cargo build --release -p allium-explore
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tools=$(cd "$here/../../.." && pwd)
rnd=$(cd "${ALLIUM_RND:-$tools/../allium-rnd}" && pwd)
cd "$tools"
# Proof files by relative path, as the reference ledger names them.
exec target/release/allium-explore \
  "$rnd/frontier/showcase/allium/PaymentIntakeOnLibrary.allium" \
  --library "$rnd/frontier/library" \
  --proofs crates/allium-elab/tests/fixtures/PaymentIntakeOnLibrary.proofs \
  --proofs crates/allium-elab/tests/fixtures/PaymentIntakeOnLibrary.acked.proofs \
  --size 2 --size source.Partition=1 --size source.Consumer=1 --size Currency=1 \
  --numbers 1 --steps 7 \
  "$@"
