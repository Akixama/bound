import React, { useEffect, useMemo, useState } from 'react';
import { motion } from 'motion/react';

const reveal = { initial: { opacity: 0, y: 8 }, whileInView: { opacity: 1, y: 0 }, viewport: { once: true, amount: 0.1 }, transition: { duration: 0.4, ease: [0.22, 1, 0.36, 1] } };
const moduleCopy = {
  'Bound.Launch': 'The launchpad: every promise about a coin',
  'Bound.TxCheck': 'The swap transaction Jupiter builds',
  'Bound.Tx': 'Reading Solana transaction bytes',
  'Bound.Curve': 'pump.fun bonding curves',
  'Bound.Trade': 'Quote limits before signing',
  'Bound.Gate': 'Mint authority rules',
  'Bound.Mint': 'SPL mint accounts',
  'Bound.Bytes': 'Bytes, little-endian numbers, base58'
};

export default function Proofs() {
  const [audit, setAudit] = useState(null);
  const [error, setError] = useState('');
  const [open, setOpen] = useState('Bound.Launch');
  useEffect(() => {
    fetch('/api/proofs').then(async r => { const d = await r.json(); if (!r.ok) throw Error(d.error || 'Audit unavailable'); setAudit(d); })
      .catch(e => setError(e.message));
  }, []);
  const groups = useMemo(() => {
    const map = new Map();
    for (const t of audit?.theorems || []) map.set(t.module, [...(map.get(t.module) || []), t]);
    return [...map.entries()].sort((a, b) => b[1].length - a[1].length);
  }, [audit]);
  return <section className="content-section" id="proofs">
    <motion.div className="section-head" {...reveal}>
      <div><h2>Every proof, audited</h2>
        <p>Lean reads the compiled Bound modules and follows every theorem down to the axioms it rests on. Nothing may rest on <code>sorry</code>, on a new axiom or on compiled code giving the answer</p></div>
    </motion.div>
    {error ? <div className="panel table-state error">{error}</div> : !audit ? <div className="panel table-state"><span className="loading-ring"/> Lean is auditing the proofs</div> : <motion.div {...reveal}>
      <dl className="metric-grid audit-stats">
        <div><dt>Theorems</dt><dd>{audit.theoremCount}</dd></div>
        <div><dt>Declarations read</dt><dd>{audit.declarations}</dd></div>
        <div><dt>Unfinished</dt><dd>{audit.problems.length}</dd></div>
        <div><dt>Axioms used</dt><dd className={audit.ok ? 'up' : 'down'}>{audit.ok ? "Lean's own only" : 'Problems found'}</dd></div>
      </dl>
      <div className="panel audit-list">
        {groups.map(([mod, list]) => <div className="audit-group" key={mod}>
          <button className="audit-head" aria-expanded={open === mod} onClick={() => setOpen(open === mod ? '' : mod)}>
            <span><strong>{mod.replace('Bound.', '')}.lean</strong><small>{moduleCopy[mod] || ''}</small></span>
            <span className="meta">{list.length} theorems</span>
          </button>
          {open === mod && <div className="audit-rows">
            {list.map(t => <div className="audit-row" key={t.name}>
              <code>{t.name.replace(/^Bound\.(Launch\.)?/, '')}</code>
              <span className="audit-axioms">{t.axioms.length ? t.axioms.join(' · ') : 'no axioms'}</span>
            </div>)}
          </div>}
        </div>)}
      </div>
      <p className="footnote">Lean {audit.lean}. A theorem proves what it states: the launchpad's promises are about the model in Launch.lean. That the on-chain program follows the model is tested, not proven.</p>
    </motion.div>}
  </section>;
}
