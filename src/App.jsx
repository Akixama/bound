import React, { useEffect, useMemo, useRef, useState } from 'react';
import { ArrowRight, ArrowUpRight, Check, ChevronDown, CircleHelp, Copy, ExternalLink, Menu, RotateCw, Search, X } from 'lucide-react';
import { AnimatePresence, motion } from 'motion/react';
import LandingHero from './LandingHero.jsx';
import TradePanel from './TradePanel.jsx';
import GoalView from './GoalView.jsx';
import TokenAvatar from './TokenAvatar.jsx';
import useDecision from './useDecision.js';
import LaunchDesk from './LaunchDesk.jsx';
import Proofs from './Proofs.jsx';
import { age, change, liquidity, money, shortMint, validMint } from './format.js';

const initialRules = { blockMint: true, blockFreeze: true, blockUnassessed: true, minLiquidity: 10000 };
const sourceFiles = {
  launch: { path: '/lean/Bound/Launch.lean', name: 'Launch.lean', caption: 'The launchpad model: Valid, Promises and the theorem bound' },
  onchain: { path: '/onchain/BoundLaunch.lean', name: 'BoundLaunch.lean', caption: 'The on-chain program, compiled to sBPF by lean-svm' },
  txcheck: { path: '/lean/Bound/TxCheck.lean', name: 'TxCheck.lean', caption: 'Reads the swap transaction Jupiter builds and checks it against the quote' },
  curve: { path: '/lean/Bound/Curve.lean', name: 'Curve.lean', caption: 'Decodes pump.fun bonding curve accounts' },
  gate: { path: '/lean/Bound/Gate.lean', name: 'Gate.lean', caption: 'Authority policy and the three implications it proves' },
  main: { path: '/lean/Main.lean', name: 'Main.lean', caption: 'The persistent Lean process the server talks to' }
};
const ease = [0.22, 1, 0.36, 1];
const reveal = { initial: { opacity: 0, y: 8 }, whileInView: { opacity: 1, y: 0 }, viewport: { once: true, amount: 0.1 }, transition: { duration: 0.4, ease } };

function Brand() {
  return <a className="brand" href="#top" aria-label="Bound home">
    <svg width="18" height="18" viewBox="0 0 18 18" aria-hidden="true"><path d="M3 2v14M3 9h12M15 4v10" fill="none" stroke="currentColor" strokeWidth="1.75" strokeLinecap="round"/></svg>
    <span>Bound</span>
  </a>;
}

function Header({ status, onRules, onAbout, menuOpen, setMenuOpen }) {
  const close = () => setMenuOpen(false);
  return <header className="site-header">
    <div className="header-inner">
      <Brand/>
      <nav className={menuOpen ? 'site-nav open' : 'site-nav'} aria-label="Main navigation">
        <a href="#live" onClick={close}>Feed</a>
        <a href="#launch" onClick={close}>Launch</a>
        <a href="#proofs" onClick={close}>Proofs</a>
        <a href="#source" onClick={close}>Lean source</a>
        <a href="#limits" onClick={close}>Limits</a>
      </nav>
      <div className="header-right">
        <span className={`net-status ${status.tone}`}><span className="net-dot"/>Mainnet · {status.label}</span>
        <button className="button-secondary small" onClick={onRules}>Your rules</button>
        <button className="icon-button about-button" aria-label="About Bound" onClick={onAbout}><CircleHelp size={16}/></button>
        <button className="icon-button menu-button" aria-label="Menu" aria-expanded={menuOpen} onClick={() => setMenuOpen(!menuOpen)}>{menuOpen ? <X size={18}/> : <Menu size={18}/>}</button>
      </div>
    </div>
  </header>;
}

function SectionHead({ title, copy, action }) {
  return <motion.div className="section-head" {...reveal}>
    <div><h2>{title}</h2>{copy && <p>{copy}</p>}</div>
    {action && <div className="section-head-action">{action}</div>}
  </motion.div>;
}

function TokenRow({ token, onInspect }) {
  return <button className="token-row" onClick={() => onInspect(token.mint)} aria-label={`Inspect ${token.name}`}>
    <span className="row-token"><TokenAvatar token={token}/><span><strong>{token.symbol}</strong><small>{token.name}</small></span></span>
    <span className="row-venue">{token.dex || 'Unknown'}</span>
    <span className="row-age">{age(token.createdAt)}</span>
    <span className={token.liquidityReported === false ? 'row-num quiet' : 'row-num'}>{liquidity(token)}</span>
    <span className="row-num">{money(token.volume24hUsd)}</span>
    <span className={`row-num ${token.change1h >= 0 ? 'up' : 'down'}`}>{change(token.change1h)}</span>
    <ArrowUpRight className="row-arrow" size={16}/>
  </button>;
}

function LiveMarket({ tokens, loading, error, updatedAt, onRefresh, onInspect }) {
  const [query, setQuery] = useState('');
  const [sort, setSort] = useState('recent');
  const [showAll, setShowAll] = useState(false);
  const input = useRef(null);
  const filtered = useMemo(() => [...tokens]
    .filter(t => `${t.name} ${t.symbol} ${t.mint} ${t.dex}`.toLowerCase().includes(query.toLowerCase()))
    .sort((a, b) => sort === 'volume' ? b.volume24hUsd - a.volume24hUsd : sort === 'liquidity' ? b.liquidityUsd - a.liquidityUsd : (b.createdAt || 0) - (a.createdAt || 0)), [tokens, query, sort]);
  const visible = showAll ? filtered : filtered.slice(0, 10);
  const submit = e => {
    e.preventDefault();
    const value = query.trim();
    if (validMint(value)) onInspect(value);
    else if (filtered.length) onInspect(filtered[0].mint);
    else input.current?.focus();
  };
  return <section className="content-section" id="live">
    <SectionHead title="Recent token profiles" copy="DEX Screener's recent Solana profiles with live market figures. Choose one to read its mint and run your rules"
      action={<span className="meta">{loading ? 'Updating' : updatedAt ? `Updated ${new Date(updatedAt).toLocaleTimeString([], { hour: '2-digit', minute: '2-digit' })}` : 'Waiting for feed'}</span>}/>
    <motion.div className="panel market" {...reveal}>
      <div className="market-toolbar">
        <form onSubmit={submit} className="field market-search">
          <Search size={16}/>
          <input ref={input} value={query} onChange={e => setQuery(e.target.value)} placeholder="Search or paste a mint" aria-label="Search tokens"/>
        </form>
        <label className="field market-sort">Sort
          <select value={sort} onChange={e => setSort(e.target.value)}><option value="recent">Newest</option><option value="volume">24h volume</option><option value="liquidity">Liquidity</option></select>
          <ChevronDown size={14}/>
        </label>
        <button className="button-secondary" onClick={onRefresh} disabled={loading}><RotateCw size={14}/> Refresh</button>
      </div>
      <div className="table-head"><span>Token</span><span>Venue</span><span>Age</span><span>Liquidity</span><span>24h volume</span><span>1h</span><span/></div>
      <div className="token-table">
        {error ? <div className="table-state error">Live feed unavailable: {error}</div>
          : loading && !tokens.length ? <div className="table-state"><span className="loading-ring"/> Fetching recent profiles</div>
          : visible.length ? visible.map(t => <TokenRow key={t.mint} token={t} onInspect={onInspect}/>)
          : <div className="table-state">No profiles match. Paste a valid mint to inspect it directly</div>}
      </div>
      <div className="market-foot">
        <span>{filtered.length} profiles · DEX Screener</span>
        {filtered.length > 10 && <button onClick={() => setShowAll(!showAll)}>{showAll ? 'Show fewer' : `Show all ${filtered.length}`}</button>}
      </div>
    </motion.div>
    <p className="footnote">A recent profile sample, not every new launch. Tokens marked on curve still trade on a launchpad bonding curve and have no pool liquidity yet.</p>
  </section>;
}

function Method() {
  const steps = [
    ['Read', 'Bound requests a confirmed Solana mint account and decodes its authority fields.'],
    ['Apply', 'Your rules decide which authority conditions must hold.'],
    ['Evaluate', 'The facts and your rules go to a running Lean 4 process.'],
    ['Explain', 'The result shows each check, the Solana slot and the exact source.']
  ];
  return <section className="content-section" id="method">
    <SectionHead title="From mint to result" copy="One path from a mint address to a result you can inspect. The proof states exactly what a passing authority gate entails"/>
    <motion.ol className="method-steps" {...reveal}>
      {steps.map(([title, copy], i) => <li key={title}><span className="step-n">{i + 1}</span><h3>{title}</h3><p>{copy}</p></li>)}
    </motion.ol>
  </section>;
}

function SourceCode({ file, text }) {
  const lines = text.trimEnd().split('\n');
  return <div className="code-scroll" role="region" aria-label={`${file.name} source code`} tabIndex="0">
    {lines.map((line, i) => {
      const t = line.trim();
      const kind = t.startsWith('/--') || t.startsWith('--') ? 'code-comment' : t.startsWith('theorem') ? 'code-theorem' : t.startsWith('def ') || t.startsWith('structure') ? 'code-def' : '';
      return <div className="code-line" key={i}><span className="code-number">{i + 1}</span><span className={kind}>{line || ' '}</span></div>;
    })}
  </div>;
}

function LeanSource() {
  const [active, setActive] = useState('launch');
  const [sources, setSources] = useState({});
  const [error, setError] = useState('');
  useEffect(() => {
    for (const [key, file] of Object.entries(sourceFiles))
      fetch(file.path).then(r => { if (!r.ok) throw Error('Source unavailable'); return r.text(); })
        .then(text => setSources(s => ({ ...s, [key]: text }))).catch(e => setError(e.message));
  }, []);
  const file = sourceFiles[active];
  const source = sources[active];
  const theorems = [
    ['bound', 'A valid launch keeps every promise, whatever is traded in whatever order'],
    ['tx_one_swap_matches_quote', 'An approved transaction holds one Jupiter swap with the quoted amounts'],
    ['tx_outflow_bounded', 'An approved transaction moves no more SOL than you set'],
    ['pass_implies_mint_allowed', 'A passing gate entails your mint authority rule']
  ];
  return <section className="content-section" id="source">
    <SectionHead title="The Lean source" copy="The launchpad, the on-chain program and the checks that run before a wallet signs, served from the files Bound executes"
      action={<a className="text-link" href={file.path} target="_blank" rel="noopener">Raw {file.name} <ArrowUpRight size={16}/></a>}/>
    <motion.div className="source-layout" {...reveal}>
      <div className="panel editor">
        <div className="editor-top">
          <div className="editor-tabs" role="tablist">
            {Object.entries(sourceFiles).map(([key, item]) => <button key={key} role="tab" aria-selected={key === active} className={key === active ? 'active' : ''} onClick={() => setActive(key)}>{item.name}</button>)}
          </div>
          <span className="meta">{source ? `${source.trimEnd().split('\n').length} lines` : ''}</span>
        </div>
        <div className="editor-caption">{file.caption}</div>
        {source ? <SourceCode file={file} text={source}/> : <div className="code-state">{error || 'Loading source'}</div>}
      </div>
      <aside className="proof-aside">
        <h3>Some of what is proved</h3>
        {theorems.map(([name, copy]) => <div className="proof-item" key={name}><code>{name}</code><p>{copy}</p></div>)}
        <div className="proof-boundary">
          <h3>Where the proof ends</h3>
          <p>Lean does not verify the RPC provider, Jupiter's program, liquidity persistence or future price. The launchpad proofs are about its model; LiteSVM tests that the program follows it.</p>
        </div>
      </aside>
    </motion.div>
  </section>;
}

function VenueSummary({ tokens }) {
  const venues = useMemo(() => {
    const map = new Map();
    tokens.forEach(t => {
      const name = t.dex || 'Unknown';
      const v = map.get(name) || { name, count: 0, volume: 0, liquidity: 0 };
      v.count++; v.volume += t.volume24hUsd || 0; v.liquidity += t.liquidityUsd || 0;
      map.set(name, v);
    });
    return [...map.values()].sort((a, b) => b.volume - a.volume).slice(0, 5);
  }, [tokens]);
  const total = venues.reduce((s, v) => s + v.volume, 0) || 1;
  return <section className="content-section">
    <SectionHead title="Venue activity" copy="The current profile sample grouped by reported DEX venue, ranked by 24h volume"/>
    <motion.div className="venue-list" {...reveal}>
      <div className="venue-head"><span>Venue</span><span>Share of 24h volume</span><span>24h volume</span><span>Liquidity</span></div>
      {venues.map((v, i) => <div className="venue-row" key={v.name}>
        <span className="venue-name">{v.name}<small>{v.count} profiles</small></span>
        <span className="venue-bar"><i className={i === 0 ? 'lead' : ''} style={{ width: `${Math.max(2, v.volume / total * 100)}%` }}/><small>{Math.round(v.volume / total * 100)}%</small></span>
        <span className="row-num">{money(v.volume)}</span>
        <span className="row-num">{money(v.liquidity)}</span>
      </div>)}
      {!venues.length && <div className="table-state">Waiting for the feed</div>}
    </motion.div>
  </section>;
}

function Reality() {
  const rows = [
    ['Mint facts', 'Read from a confirmed Solana account at inspection time.'],
    ['Authority result', 'Evaluated by the running Lean process. A pass entails the three selected authority conditions.'],
    ['Market figures', 'Reported by DEX Screener. They are current observations, not guarantees.'],
    ['Coverage', 'Recent indexed profiles, plus direct inspection of any valid mint address.'],
    ['Swap transaction', 'Lean reads the bytes of the transaction Jupiter builds: who signs, which programs run, how much SOL leaves. It does not execute the Jupiter program.'],
    ['Bonding curves', 'For pump.fun tokens Lean reads the curve account itself. The curve proofs are about whole-number arithmetic, which the account follows.'],
    ['Launchpad', 'Every promise is proven about the model in Launch.lean. The Lean program on chain is tested against that model in LiteSVM and is not deployed to mainnet.'],
    ['Trading', 'A connected wallet can sign a Jupiter SOL-to-token buy after Lean approves a live quote and its transaction. No sells or automated orders.']
  ];
  return <section className="content-section" id="limits">
    <SectionHead title="What Bound checks, and what it does not" copy="The limits matter as much as the verdict"/>
    <motion.dl className="reality-list" {...reveal}>
      {rows.map(([name, copy]) => <div className="reality-row" key={name}><dt>{name}</dt><dd>{copy}</dd></div>)}
    </motion.dl>
  </section>;
}

function Inspection({ mint, token, onClose, rules, onRules }) {
  const decision = useDecision(mint, rules);
  const [copied, setCopied] = useState(false);
  useEffect(() => {
    if (!mint) return;
    const key = e => { if (e.key === 'Escape') onClose(); };
    document.addEventListener('keydown', key);
    return () => document.removeEventListener('keydown', key);
  }, [mint, onClose]);
  const result = decision.result;
  const pair = result?.facts?.pair;
  const shown = token || pair;
  const copy = async () => { await navigator.clipboard.writeText(mint); setCopied(true); setTimeout(() => setCopied(false), 1500); };
  return <AnimatePresence>{mint && <>
    <motion.div className="backdrop" initial={{ opacity: 0 }} animate={{ opacity: 1 }} exit={{ opacity: 0 }} transition={{ duration: 0.2 }} onClick={onClose}/>
    <motion.aside className="drawer" role="dialog" aria-modal="true" aria-label="Mint inspection"
      initial={{ x: '100%' }} animate={{ x: 0 }} exit={{ x: '100%' }} transition={{ duration: 0.36, ease }}>
      <div className="drawer-header">
        <TokenAvatar token={shown} size={40}/>
        <div className="drawer-title">
          <h2>{shown?.symbol || 'Mint inspection'}</h2>
          <button className="drawer-address" onClick={copy} aria-label="Copy mint address">{shortMint(mint)} {copied ? <Check size={14}/> : <Copy size={14}/>}</button>
        </div>
        <button className="icon-button" onClick={onClose} aria-label="Close inspection"><X size={18}/></button>
      </div>
      <div className="drawer-body">
        <div className="panel goal">
          <div className="goal-head"><div className="goal-title"><strong>{decision.busy ? 'Evaluating' : decision.error ? 'Check unavailable' : result?.pass ? 'Your rules pass' : 'Your rules block this mint'}</strong><span>Lean goal view</span></div><span className="goal-engine">Lean 4</span></div>
          <GoalView decision={decision} rules={rules} onRules={onRules}/>
        </div>
        {result && <>
          <dl className="metric-grid">
            <div><dt>Market cap</dt><dd>{money(pair?.marketCapUsd)}</dd></div>
            <div><dt>Liquidity</dt><dd>{liquidity(pair)}</dd></div>
            <div><dt>24h volume</dt><dd>{money(pair?.volume24hUsd)}</dd></div>
            <div><dt>1h change</dt><dd className={pair?.change1h >= 0 ? 'up' : 'down'}>{change(pair?.change1h)}</dd></div>
          </dl>
          <TradePanel mint={mint} rules={rules} inspection={result}/>
          <a className="explorer-link" href={result.facts.sources.explorer} target="_blank" rel="noopener">View mint on Solana Explorer <ExternalLink size={14}/></a>
          <p className="drawer-note">Lean evaluates the authority gate. Liquidity uses DEX Screener data and is checked separately. This verdict is a snapshot, not a trading guarantee.</p>
        </>}
      </div>
    </motion.aside>
  </>}</AnimatePresence>;
}

function Modal({ open, onClose, label, children }) {
  useEffect(() => {
    if (!open) return;
    const key = e => { if (e.key === 'Escape') onClose(); };
    document.addEventListener('keydown', key);
    return () => document.removeEventListener('keydown', key);
  }, [open, onClose]);
  return <AnimatePresence>{open && <>
    <motion.div className="backdrop modal-layer" initial={{ opacity: 0 }} animate={{ opacity: 1 }} exit={{ opacity: 0 }} transition={{ duration: 0.2 }} onClick={onClose}/>
    <div className="modal-wrap">
      <motion.div className="modal" role="dialog" aria-modal="true" aria-label={label}
        initial={{ opacity: 0, y: 8 }} animate={{ opacity: 1, y: 0 }} exit={{ opacity: 0, y: 4 }} transition={{ duration: 0.22, ease }}>
        <div className="modal-top"><h2>{label}</h2><button className="icon-button" onClick={onClose} aria-label="Close"><X size={18}/></button></div>
        {children}
      </motion.div>
    </div>
  </>}</AnimatePresence>;
}

function Switch({ checked, onChange, title, copy }) {
  return <label className="rule-option">
    <span><strong>{title}</strong><small>{copy}</small></span>
    <input type="checkbox" className="switch" checked={checked} onChange={e => onChange(e.target.checked)}/>
  </label>;
}

function RulesModal({ open, rules, onSave, onClose }) {
  const [draft, setDraft] = useState(rules);
  useEffect(() => setDraft(rules), [rules, open]);
  const save = e => {
    e.preventDefault();
    const n = Number(draft.minLiquidity);
    if (!Number.isFinite(n) || n < 0 || n > 1e12) return;
    onSave({ ...draft, minLiquidity: n });
  };
  return <Modal open={open} onClose={onClose} label="Your rules">
    <p className="modal-copy">Lean must satisfy every rule you turn on. Settings stay in this browser.</p>
    <form onSubmit={save}>
      <Switch title="Mint authority revoked" copy="Block a token if more supply can be minted" checked={draft.blockMint} onChange={v => setDraft({ ...draft, blockMint: v })}/>
      <Switch title="Freeze authority revoked" copy="Block a token if an authority can freeze accounts" checked={draft.blockFreeze} onChange={v => setDraft({ ...draft, blockFreeze: v })}/>
      <Switch title="Extensions assessed" copy="Block Token-2022 mints with undecoded extensions" checked={draft.blockUnassessed} onChange={v => setDraft({ ...draft, blockUnassessed: v })}/>
      <label className="rule-option">
        <span><strong>Minimum reported liquidity</strong><small>Checked with market data, outside the Lean proof</small></span>
        <span className="usd-input"><span>$</span><input type="number" min="0" max="1000000000000" step="100" value={draft.minLiquidity} onChange={e => setDraft({ ...draft, minLiquidity: e.target.value })}/></span>
      </label>
      <button className="button-primary wide" type="submit">Save rules</button>
    </form>
  </Modal>;
}

function AboutModal({ open, onClose }) {
  return <Modal open={open} onClose={onClose} label="About Bound">
    <p className="modal-copy">Bound is a Solana desk written mostly in Lean 4. It reads mint accounts, bonding curves and swap transactions from mainnet and checks them against your rules in Lean before a wallet signs. Its launchpad states every rule of a coin as a theorem, and its on-chain program is written in Lean too.</p>
    <a className="text-link" href="#source" onClick={onClose}>Read the Lean source <ArrowRight size={16}/></a>
  </Modal>;
}

function Footer() {
  return <footer className="site-footer">
    <div className="footer-brand"><Brand/><p>Live Solana discovery with rules you can read</p></div>
    <div><h3>Explore</h3><a href="#live">Feed</a><a href="#launch">Launch</a><a href="#proofs">Proofs</a><a href="#method">Method</a><a href="#source">Lean source</a><a href="#limits">Limits</a></div>
    <div><h3>Sources</h3><a href="https://solana.com/docs" target="_blank" rel="noopener">Solana docs <ArrowUpRight size={14}/></a><a href="https://dexscreener.com/solana" target="_blank" rel="noopener">DEX Screener <ArrowUpRight size={14}/></a><a href="https://github.com/aeyakovenko/lean-svm" target="_blank" rel="noopener">lean-svm <ArrowUpRight size={14}/></a></div>
    <p className="footer-bottom">Bound runs on Solana mainnet. Nothing here is financial advice.</p>
  </footer>;
}

export default function App() {
  const [feed, setFeed] = useState([]);
  const [feedError, setFeedError] = useState('');
  const [updatedAt, setUpdatedAt] = useState(null);
  const [loading, setLoading] = useState(true);
  const [selected, setSelected] = useState('');
  const [rulesOpen, setRulesOpen] = useState(false);
  const [aboutOpen, setAboutOpen] = useState(false);
  const [menuOpen, setMenuOpen] = useState(false);
  const [rules, setRules] = useState(() => {
    try { const saved = JSON.parse(localStorage.getItem('bound-rules')); return saved && typeof saved.blockMint === 'boolean' ? saved : initialRules; }
    catch { return initialRules; }
  });
  const load = async () => {
    setLoading(true); setFeedError('');
    try {
      const r = await fetch('/api/feed'); const d = await r.json();
      if (!r.ok) throw Error(d.error || 'Feed unavailable');
      setFeed(d.tokens || []); setUpdatedAt(d.updatedAt);
    } catch (e) { setFeedError(e.message); }
    finally { setLoading(false); }
  };
  useEffect(() => { load(); }, []);
  const saveRules = next => { setRules(next); localStorage.setItem('bound-rules', JSON.stringify(next)); setRulesOpen(false); };
  const status = feedError ? { label: 'feed error', tone: 'fail' } : loading ? { label: 'connecting', tone: 'wait' } : { label: 'live', tone: 'live' };
  const openRules = () => setRulesOpen(true);
  return <>
    <Header status={status} onRules={openRules} onAbout={() => setAboutOpen(true)} menuOpen={menuOpen} setMenuOpen={setMenuOpen}/>
    <main>
      <LandingHero tokens={feed} loading={loading} error={feedError} onInspect={setSelected} rules={rules} onRules={openRules}/>
      <LiveMarket tokens={feed} loading={loading} error={feedError} updatedAt={updatedAt} onRefresh={load} onInspect={setSelected}/>
      <LaunchDesk/>
      <Method/>
      <Proofs/>
      <LeanSource/>
      <VenueSummary tokens={feed}/>
      <Reality/>
    </main>
    <Footer/>
    <Inspection mint={selected} token={feed.find(t => t.mint === selected)} onClose={() => setSelected('')} rules={rules} onRules={openRules}/>
    <RulesModal open={rulesOpen} rules={rules} onSave={saveRules} onClose={() => setRulesOpen(false)}/>
    <AboutModal open={aboutOpen} onClose={() => setAboutOpen(false)}/>
  </>;
}
