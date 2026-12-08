import React, { useEffect, useState } from 'react';
import { ArrowRight, Check, X } from 'lucide-react';
import { motion } from 'motion/react';

const ease = [0.22, 1, 0.36, 1];
const reveal = { initial: { opacity: 0, y: 8 }, whileInView: { opacity: 1, y: 0 }, viewport: { once: true, amount: 0.1 }, transition: { duration: 0.4, ease } };

// Human units to raw integers, as decimal strings: no floating point on the way to Lean.
function scaled(value, decimals) {
  const text = String(value).trim();
  if (!/^(0|[1-9]\d*)(\.\d+)?$/.test(text)) throw Error('Enter positive numbers only');
  const [whole, fraction = ''] = text.split('.');
  if (fraction.length > decimals) throw Error(`Use at most ${decimals} decimals`);
  return (BigInt(whole) * 10n ** BigInt(decimals) + BigInt((fraction + '0'.repeat(decimals)).slice(0, decimals) || '0')).toString();
}
const solOf = lamports => (Number(lamports) / 1e9).toLocaleString('en-US', { maximumFractionDigits: 2 });
const millionsOf = raw => (Number(raw) / 1e12).toLocaleString('en-US', { maximumFractionDigits: 2 });

const conditions = [
  ['decimals', 'Decimals', 'l.decimals ≤ 9'],
  ['virtualSol', 'Virtual SOL', '0 < l.virtualSol'],
  ['curveSupply', 'Supply', '0 < l.curveSupply'],
  ['supplyBelowVirtual', 'Supply below virtual tokens', 'l.curveSupply < l.virtualTokens'],
  ['fitsU64', 'Fits a u64', 'l.virtualTokens ≤ u64Max'],
  ['feeCap', 'Fee at most 1%', 'l.feeBps ≤ maxFeeBps'],
  ['graduationSol', 'Graduation target', '0 < l.graduationSol'],
  ['reserveFits', 'Reserve fits a u64', 'l.virtualSol + l.graduationSol ≤ u64Max'],
  ['graduationReachable', 'Graduation is reachable', 'target × (vTok − supply) ≤ vSol × supply'],
  ['poolCovers', 'Reserve covers the pool', 'l.virtualTokens ≤ supply + poolReserve'],
  ['totalFits', 'Total supply fits a u64', 'supply + poolReserve ≤ u64Max'],
  ['poolOpens', 'The pool can always open', 'vSol ≤ target × (vTok − supply − 1)']
];

const defaults = { name: 'Sample coin', ticker: 'SMPL', virtualSol: '30', virtualTokens: '1073', curveSupply: '793.1', poolReserve: '279.9', feeBps: '100', graduationSol: '80', buySol: '0.5' };

function Certificate({ text }) {
  return <div className="code-scroll cert-code" role="region" aria-label="Launch certificate" tabIndex="0">
    {text.trimEnd().split('\n').map((line, i) => {
      const t = line.trim();
      const kind = t.startsWith('/--') || t.startsWith('--') ? 'code-comment' : t.startsWith('theorem') ? 'code-theorem' : t.startsWith('def ') || t.startsWith('#') ? 'code-def' : '';
      return <div className="code-line" key={i}><span className="code-number">{i + 1}</span><span className={kind}>{line || ' '}</span></div>;
    })}
  </div>;
}

export default function LaunchDesk() {
  const [form, setForm] = useState(defaults);
  const [result, setResult] = useState(null);
  const [busy, setBusy] = useState(false);
  const [error, setError] = useState('');
  const [promises, setPromises] = useState([]);
  const [onchain, setOnchain] = useState(null);
  useEffect(() => {
    fetch('/api/proofs').then(r => r.ok ? r.json() : null).then(d => d && setPromises(d.promises || [])).catch(() => {});
    fetch('/api/onchain').then(r => r.ok ? r.json() : null).then(setOnchain).catch(() => {});
  }, []);
  const set = key => e => { setForm({ ...form, [key]: e.target.value }); };
  const check = async e => {
    e?.preventDefault();
    setBusy(true); setError('');
    try {
      const body = {
        name: form.name, ticker: form.ticker,
        virtualSol: scaled(form.virtualSol, 9), virtualTokens: scaled(form.virtualTokens, 12),
        curveSupply: scaled(form.curveSupply, 12), poolReserve: scaled(form.poolReserve, 12), feeBps: scaled(form.feeBps, 0),
        graduationSol: scaled(form.graduationSol, 9), buyLamports: scaled(form.buySol, 9)
      };
      const r = await fetch('/api/launch/check', { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify(body) });
      const d = await r.json();
      if (!r.ok) throw Error(d.error || 'Lean could not check this launch');
      setResult(d);
    } catch (failure) { setError(failure.message); }
    finally { setBusy(false); }
  };
  useEffect(() => { check(); }, []);
  const p = result?.preview;
  return <section className="content-section" id="launch">
    <motion.div className="section-head" {...reveal}>
      <div><h2>Launch a coin whose rules are theorems</h2>
        <p>State the numbers. Lean decides whether they are valid, writes the coin's certificate and proves every promise below for it, before anything is launched</p></div>
    </motion.div>
    <motion.div className="launch-layout" {...reveal}>
      <form className="panel launch-form" onSubmit={check}>
        <div className="launch-pair">
          <label>Name<input value={form.name} maxLength={32} onChange={set('name')}/></label>
          <label>Ticker<input value={form.ticker} maxLength={10} onChange={set('ticker')}/></label>
        </div>
        <label>Virtual SOL<span className="unit-input"><input inputMode="decimal" value={form.virtualSol} onChange={set('virtualSol')}/><span>SOL</span></span></label>
        <label>Virtual tokens<span className="unit-input"><input inputMode="decimal" value={form.virtualTokens} onChange={set('virtualTokens')}/><span>M</span></span></label>
        <div className="launch-pair">
          <label>Supply on the curve<span className="unit-input"><input inputMode="decimal" value={form.curveSupply} onChange={set('curveSupply')}/><span>M</span></span></label>
          <label>Pool reserve<span className="unit-input"><input inputMode="decimal" value={form.poolReserve} onChange={set('poolReserve')}/><span>M</span></span></label>
        </div>
        <div className="launch-pair">
          <label>Fee<span className="unit-input"><input inputMode="numeric" value={form.feeBps} onChange={set('feeBps')}/><span>bps</span></span></label>
          <label>Graduates at<span className="unit-input"><input inputMode="decimal" value={form.graduationSol} onChange={set('graduationSol')}/><span>SOL</span></span></label>
        </div>
        <label>Test buy size<span className="unit-input"><input inputMode="decimal" value={form.buySol} onChange={set('buySol')}/><span>SOL</span></span></label>
        <p className="trade-note">Six decimals. The curve supply and the pool reserve are minted once and the mint authority is revoked in the same instruction. At the target the curve locks until anyone migrates it into a pool with no withdraw.</p>
        <button className="button-primary wide" type="submit" disabled={busy}>{busy ? 'Lean is checking' : 'Check with Lean'} <ArrowRight size={16}/></button>
        {error && <p className="trade-error" role="alert">{error}</p>}
      </form>

      <div className="panel goal launch-goal">
        <div className="goal-head"><div className="goal-title"><strong>{busy && !result ? 'Checking' : result?.certified ? 'Certified' : result ? 'Not valid' : 'Waiting'}</strong><span>l : Launch</span></div><span className="goal-engine">{result?.lean || 'Lean 4'}</span></div>
        <div className="goal-body">
          {result ? <>
            {conditions.map(([key, label, expr]) => <div key={key} className={`hyp ${result.checks[key] ? 'pass' : 'fail'}`}>
              <span className="hyp-label"><strong>{label}</strong><code>{expr}</code></span>
              <span className="hyp-fact"/>
              <span className="hyp-mark">{result.checks[key] ? <Check size={14}/> : <X size={14}/>}</span>
            </div>)}
            <div className={`goal-target ${result.certified ? 'pass' : 'fail'}`}>
              <code><span className="turnstile">⊢</span> Promises launch</code>
              <strong>{result.certified ? 'Proven' : 'Not proven'}</strong>
            </div>
            {result.certified && <p className="launch-axioms">Rests on {result.axioms.length > 1 ? `${result.axioms.slice(0, -1).join(', ')} and ${result.axioms.at(-1)}` : result.axioms[0]}, Lean's own axioms, and nothing else</p>}
            {!result.valid && <p className="launch-axioms">Lean refuses to state a launch that breaks a rule, so no certificate is written</p>}
          </> : <div className="goal-wait">{busy ? <><span className="loading-ring"/>Lean is checking the launch</> : 'Check a launch to see its goal'}</div>}
        </div>
      </div>
    </motion.div>

    {result?.valid && p && <motion.dl className="metric-grid launch-preview" {...reveal}>
      <div><dt>Opening price, per million</dt><dd>{(Number(p.openPricePerMillion) / 1e3).toLocaleString('en-US', { maximumFractionDigits: 3 })} SOL</dd></div>
      <div><dt>First {solOf(p.buyLamports)} SOL buy</dt><dd>{millionsOf(p.firstBuyTokens)} M</dd></div>
      <div><dt>Buys to fill, in Lean</dt><dd>{p.buys}</dd></div>
      <div><dt>{p.graduated ? 'Graduates at' : 'Stops at'}</dt><dd>{solOf(p.realSol)} SOL · {millionsOf(p.sold)} M sold</dd></div>
      {p.migrated && <>
        <div><dt>Pool opens with</dt><dd>{solOf(p.poolSol)} SOL</dd></div>
        <div><dt>Against</dt><dd>{millionsOf(p.poolTokens)} M tokens</dd></div>
        <div><dt>Burned at migration</dt><dd>{millionsOf(p.burned)} M</dd></div>
        <div><dt>Pool price, per million</dt><dd>{(Number(p.poolPricePerMillion) / 1e3).toLocaleString('en-US', { maximumFractionDigits: 3 })} SOL{Number(p.poolPricePerMillion) >= Number(p.lastPricePerMillion) ? ', not below the curve' : ''}</dd></div>
      </>}
    </motion.dl>}
    {result?.valid && p && !p.graduated && <p className="footnote">A {solOf(p.buyLamports)} SOL buy would go past the supply before the target, so Lean's run of equal buys stops short. A smaller final buy still graduates the curve.</p>}

    {result?.valid && <motion.div className="launch-cert" {...reveal}>
      <div className="panel editor">
        <div className="editor-top"><span className="editor-file">Certificate.lean</span><span className="meta">checked by Lean just now</span></div>
        <Certificate text={result.certificate}/>
      </div>
      <aside className="proof-aside">
        <h3>What the certificate proves</h3>
        {promises.map(pr => { const [area, ...rest] = pr.doc.split(' · '); return <div className="proof-item" key={pr.name}><code>{pr.name}</code><p><span className="promise-area">{area}</span> {rest.join(' · ')}</p></div>; })}
      </aside>
    </motion.div>}

    <motion.div className="onchain-note" {...reveal}>
      <h3>The program behind it</h3>
      {onchain?.built
        ? <>
          <p>BoundLaunch is written in Lean and compiled to a {onchain.soBytes.toLocaleString('en-US')} byte Solana program by lean-svm. In LiteSVM, against the real SPL Token program, it refused {onchain.refusedLaunches} launches that break a rule, then ran {onchain.buys} buys, {onchain.sells} sells and {onchain.claims} fee claims in random order. The curve graduated and refused every trade until a stranger migrated it: {solOf(onchain.poolSol)} SOL and {millionsOf(onchain.poolTokens)} M tokens went into the pool, {millionsOf(onchain.burned)} M were burned, and {onchain.poolSteps} more random steps traded in the pool. A second migration was refused.</p>
          {onchain.leanReplay && <p className="onchain-replay"><span className="turnstile">⊢</span> {onchain.leanReplay.replace('Bound.Launch.step', '')}<code>Bound.Launch.step</code></p>}
          <dl className="onchain-stats">
            <div><dt>Launch</dt><dd>{onchain.cuLaunch.toLocaleString('en-US')} CU</dd></div>
            <div><dt>Buy</dt><dd>≤ {onchain.cuBuyMax.toLocaleString('en-US')} CU</dd></div>
            <div><dt>Sell</dt><dd>≤ {onchain.cuSellMax.toLocaleString('en-US')} CU</dd></div>
            {onchain.cuMigrate && <div><dt>Migrate</dt><dd>{onchain.cuMigrate.toLocaleString('en-US')} CU</dd></div>}
            <div><dt>Mainnet</dt><dd>Not deployed</dd></div>
          </dl>
        </>
        : <p>BoundLaunch, the on-chain program, is written in Lean in <code>onchain/BoundLaunch.lean</code>. Build and test it locally to see its report here. It is not deployed to mainnet yet.</p>}
    </motion.div>
  </section>;
}
