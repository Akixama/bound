import React, { useEffect, useMemo, useState } from 'react';
import { ArrowRight, ExternalLink, Search } from 'lucide-react';
import GoalView from './GoalView.jsx';
import TokenAvatar from './TokenAvatar.jsx';
import useDecision from './useDecision.js';
import { age, liquidity, shortMint, validMint } from './format.js';

export default function LandingHero({ tokens, loading, error, onInspect, rules, onRules }) {
  const [query, setQuery] = useState('');
  const [selected, setSelected] = useState('');
  const latest = useMemo(() => [...tokens].sort((a, b) => (b.createdAt || 0) - (a.createdAt || 0)), [tokens]);
  const matches = latest.filter(t => `${t.name} ${t.symbol} ${t.mint} ${t.dex}`.toLowerCase().includes(query.trim().toLowerCase()));
  const visible = matches.slice(0, 7);

  useEffect(() => { if (!selected && latest.length) setSelected(latest[0].mint); }, [latest, selected]);
  const decision = useDecision(selected, rules);
  const token = tokens.find(t => t.mint === selected) || decision.result?.facts?.pair;

  const submit = e => {
    e.preventDefault();
    const value = query.trim();
    if (validMint(value)) setSelected(value);
    else if (matches.length) setSelected(matches[0].mint);
  };

  return <section className="desk" id="top">
    <div className="desk-heading">
      <h1>Lean checks the mint before your wallet signs</h1>
      <p>Pick a recent Solana token or paste any mint. Bound reads its authorities at a confirmed slot and runs your rules through a live Lean 4 process.</p>
    </div>

    <div className="desk-grid">
      <div className="panel desk-feed">
        <form className="desk-search" onSubmit={submit}>
          <Search size={16}/>
          <input value={query} onChange={e => setQuery(e.target.value)} placeholder="Token, venue or mint address" aria-label="Search tokens or paste a mint"/>
          <button type="submit">Evaluate</button>
        </form>
        <div className="desk-cols"><span>Token</span><span>Venue</span><span>Liquidity</span></div>
        <div className="desk-rows" role="listbox" aria-label="Recent tokens">
          {visible.length ? visible.map(t => <button type="button" role="option" aria-selected={t.mint === selected}
              className={t.mint === selected ? 'desk-row selected' : 'desk-row'} key={t.mint} onClick={() => setSelected(t.mint)}>
            <TokenAvatar token={t}/>
            <span className="desk-token"><strong>{t.symbol}</strong><small>{t.name}</small></span>
            <span className="desk-venue">{t.dex || 'Unknown'}<small>{age(t.createdAt)} ago</small></span>
            <span className={t.liquidityReported === false ? 'desk-liq quiet' : 'desk-liq'}>{liquidity(t)}</span>
          </button>) : <div className="desk-empty">{error ? 'The live feed is unavailable. Paste a mint address to evaluate it directly' : loading ? 'Reading recent profiles' : 'No matching profile. Paste a mint address to evaluate it directly'}</div>}
        </div>
        <a className="desk-foot" href="#live">All {tokens.length || ''} recent profiles <ArrowRight size={16}/></a>
      </div>

      <div className="panel goal">
        <div className="goal-head">
          {token || selected ? <>
            <TokenAvatar token={token} size={36}/>
            <div className="goal-title"><strong>{token?.symbol || 'Mint'}</strong><span>{token?.name ? `${token.name} · ` : ''}{shortMint(selected)}</span></div>
          </> : <div className="goal-title"><strong>Goal view</strong><span>No token selected</span></div>}
          <span className="goal-engine">Lean 4</span>
        </div>
        <GoalView decision={decision} rules={rules} onRules={onRules}/>
        <div className="goal-actions">
          <button className="button-primary" disabled={!decision.result} onClick={() => onInspect(selected)}>
            {decision.result?.pass ? 'Inspect and trade' : 'Full inspection'} <ArrowRight size={16}/>
          </button>
          {decision.result && <a className="button-quiet" href={decision.result.facts.sources.explorer} target="_blank" rel="noopener">Explorer <ExternalLink size={14}/></a>}
        </div>
      </div>
    </div>

    <ul className="desk-facts">
      <li>Mint facts from a confirmed Solana account</li>
      <li>Trade limits evaluated in Lean 4</li>
      <li>Your wallet signs only the approved transaction</li>
    </ul>
  </section>;
}
