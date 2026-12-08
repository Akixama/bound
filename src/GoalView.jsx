import React from 'react';
import { Check, Minus, X } from 'lucide-react';
import { liquidity, money, number } from './format.js';

function Hypothesis({ label, expr, fact, required, allowed }) {
  const state = !required ? 'skip' : allowed ? 'pass' : 'fail';
  return <div className={`hyp ${state}`}>
    <span className="hyp-label"><strong>{label}</strong><code>{expr}</code></span>
    <span className="hyp-fact">{fact}</span>
    <span className="hyp-mark" aria-label={state === 'skip' ? 'Not required' : allowed ? 'Allowed' : 'Blocked'}>
      {state === 'skip' ? <Minus size={14}/> : allowed ? <Check size={14}/> : <X size={14}/>}
    </span>
  </div>;
}

// The Lean infoview for one mint: facts above the rule, the goal below it.
export default function GoalView({ decision, rules, onRules }) {
  const { busy, result, error } = decision;

  if (busy) return <div className="goal-body goal-wait"><span className="loading-ring"/>Reading the mint account and evaluating in Lean</div>;
  if (error) return <div className="goal-body goal-wait error">{error}</div>;
  if (!result) return <div className="goal-body goal-wait">Choose a token to evaluate it against your rules</div>;

  const { facts, lean, market, curve } = result;
  const pair = facts.pair;
  return <div className="goal-body">
    <div className="goal-caption"><span>f : MintFacts</span><span>slot {number(facts.slot)}</span></div>
    <Hypothesis label="Mint authority" expr="mintAllowed p f" fact={facts.mintAuthority ? 'Active' : 'Revoked'} required={rules.blockMint} allowed={lean.mintAllowed}/>
    <Hypothesis label="Freeze authority" expr="freezeAllowed p f" fact={facts.freezeAuthority ? 'Active' : 'Revoked'} required={rules.blockFreeze} allowed={lean.freezeAllowed}/>
    <Hypothesis label="Token extensions" expr="extensionsAllowed p f" fact={facts.extensionsAssessed ? (facts.extensionTypes?.length ? `${facts.extensionTypes.length} assessed` : 'None') : 'Unassessed'} required={rules.blockUnassessed} allowed={lean.extensionsAllowed}/>
    <div className={`goal-target ${lean.authorityGate ? 'pass' : 'fail'}`}>
      <code><span className="turnstile">⊢</span> authorityGate p f = true</code>
      <strong>{lean.authorityGate ? 'Holds' : 'Fails'}</strong>
    </div>
    <div className={`goal-market ${market.pass ? 'pass' : 'fail'}`}>
      {market.source === 'curve'
        ? <span>{market.pass ? 'Curve liquidity meets your minimum' : curve?.complete ? 'The curve has graduated and no longer trades' : 'Curve liquidity is below your minimum'}<small>Real SOL on the curve, valued in Lean at the live SOL price</small></span>
        : <span>{market.pass ? 'Reported liquidity meets your minimum' : pair?.onCurve ? 'Still on a launchpad bonding curve, no pool liquidity yet' : 'Reported liquidity is below your minimum'}<small>Market data, checked outside Lean</small></span>}
      <strong>{market.source === 'curve' ? money(market.liquidityUsd) : pair ? liquidity(pair) : 'No pair'} <span className="goal-min">≥ {money(market.minimumUsd)}</span></strong>
      {onRules && <button type="button" onClick={onRules}>Edit rules</button>}
    </div>
    {curve && <div className="goal-curve">
      <span className="goal-caption"><span>c : PumpCurve</span><span>read from the curve account</span></span>
      <div className="curve-bar" aria-label={`Bonding curve ${(curve.progressBps / 100).toFixed(1)}% complete`}><i style={{ width: `${Math.min(100, curve.progressBps / 100)}%` }}/></div>
      <dl>
        <div><dt>Progress</dt><dd>{(curve.progressBps / 100).toFixed(1)}%</dd></div>
        <div><dt>Real SOL</dt><dd>{(Number(curve.realSol) / 1e9).toLocaleString('en-US', { maximumFractionDigits: 2 })}</dd></div>
        <div><dt>Curve liquidity</dt><dd>{money(curve.liquidityUsd)}</dd></div>
        <div><dt>State</dt><dd>{curve.complete ? 'Graduated' : 'Trading'}</dd></div>
      </dl>
    </div>}
  </div>;
}
