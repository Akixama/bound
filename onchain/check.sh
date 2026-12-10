#!/usr/bin/env sh
# Build BoundLaunch and BoundPerp to sBPF, run them in LiteSVM, then have Lean replay every instruction
# through its models.
# Needs lean and lake (4.36.0) on PATH, Rust 1.97.1, and lean-svm cloned into vendor/lean-svm (see lakefile.toml).
set -e
cd "$(dirname "$0")"
mkdir -p build
lake build BoundLaunch BoundPerp
LEAN_PATH="$(lake env printenv LEAN_PATH)" ./vendor/lean-svm/.lake/build/bin/lean-svm build BoundLaunch BoundLaunch.entrypoint -o build/bound_launch.so --certify
LEAN_PATH="$(lake env printenv LEAN_PATH)" ./vendor/lean-svm/.lake/build/bin/lean-svm build BoundPerp BoundPerp.entrypoint -o build/bound_perp.so
(cd test && cargo run --release && cargo run --release --bin perp)
(cd ../lean && lake build Bound)
LEAN_PATH=../lean/.lake/build/lib/lean lean --run CheckTrace.lean build/trace.txt
LEAN_PATH=../lean/.lake/build/lib/lean lean --run CheckPerpTrace.lean build/perp_trace.txt
echo "wrote build/report.json and build/perp_report.json"
