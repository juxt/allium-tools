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
# The spec and its library are the earlier form's fixture copies (allium-surface tests/fixtures):
# allium-rnd's PaymentIntakeOnLibrary.allium has since moved to the form of 2026-12-11, whose
# run is scripts/intake-2026-12-11.sh.
# Build first: cargo build --release -p allium-explore
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tools=$(cd "$here/../../.." && pwd)
cd "$tools"
# Proof files by relative path, as the reference ledger names them.
exec target/release/allium-explore \
  crates/allium-surface/tests/fixtures/PaymentIntakeOnLibrary.allium \
  --library crates/allium-surface/tests/fixtures/library \
  --proofs crates/allium-elab/tests/fixtures/PaymentIntakeOnLibrary.proofs \
  --proofs crates/allium-elab/tests/fixtures/PaymentIntakeOnLibrary.acked.proofs \
  --size 2 --size source.Partition=1 --size source.Consumer=1 --size Currency=1 \
  --numbers 1 --steps 7 \
  "$@"
