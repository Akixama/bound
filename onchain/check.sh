#!/usr/bin/env sh
# Build BoundLaunch to sBPF, run it in LiteSVM, then have Lean replay every instruction through its model.
# Needs lean and lake (4.36.0) on PATH, Rust 1.97.1, and lean-svm cloned into vendor/lean-svm (see lakefile.toml).
set -e
cd "$(dirname "$0")"
mkdir -p build
lake build BoundLaunch
LEAN_PATH="$(lake env printenv LEAN_PATH)" ./vendor/lean-svm/.lake/build/bin/lean-svm build BoundLaunch BoundLaunch.entrypoint -o build/bound_launch.so
(cd test && cargo run --release)
LEAN_PATH=../lean lean --run CheckTrace.lean build/trace.txt | tee build/replay.txt
node -e "
const fs = require('fs');
const r = JSON.parse(fs.readFileSync('build/litesvm.json', 'utf8'));
r.leanReplay = fs.readFileSync('build/replay.txt', 'utf8').trim();
r.checkedAt = new Date().toISOString();
fs.writeFileSync('build/report.json', JSON.stringify(r, null, 2));
"
echo "wrote build/report.json"
