// Compile Bound's Lean modules in dependency order, then run the proof audit.
// Fails when a module does not compile or the audit finds sorry, a new axiom or native_decide.
//   npm run lean            (uses BOUND_LEAN, or lean on PATH)
const { spawnSync } = require('node:child_process');
const path = require('node:path');

const lean = process.env.BOUND_LEAN || 'lean';
const dir = path.resolve(__dirname, '..', 'lean');
const env = { ...process.env, LEAN_PATH: dir };
const modules = ['Bytes', 'Gate', 'Mint', 'Trade', 'Tx', 'TxCheck', 'Curve', 'Launch'];

function run(args, quiet) {
  const result = spawnSync(lean, args, { cwd: dir, env, encoding: 'utf8', windowsHide: true });
  if (result.error) throw result.error;
  if (!quiet || result.status !== 0) process.stdout.write(result.stdout + result.stderr);
  return result;
}

for (const name of modules) {
  const file = `Bound/${name}.lean`;
  const started = Date.now();
  const result = run(['-o', `Bound/${name}.olean`, file]);
  if (result.status !== 0) { console.error(`\n${file} did not compile`); process.exit(1); }
  console.log(`compiled ${file} in ${((Date.now() - started) / 1000).toFixed(1)}s`);
}
const audit = run(['--run', 'Audit.lean'], true);
let report;
try { report = JSON.parse(audit.stdout); } catch { console.error('the proof audit did not produce a report'); process.exit(1); }
console.log(`audit: ${report.theoremCount} theorems over ${report.declarations} declarations, ${report.problems.length} problems`);
for (const p of report.problems) console.error(`  ${p.name}: ${p.why}`);
process.exit(report.ok ? 0 : 1);
