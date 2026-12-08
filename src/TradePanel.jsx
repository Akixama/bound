import React, { useEffect, useState } from 'react';
import { VersionedTransaction } from '@solana/web3.js';
import { ArrowRight, ExternalLink } from 'lucide-react';

const provider = () => window.phantom?.solana || window.solana;
const toLamports = value => {
  if (!/^(0|[1-9]\d*)(\.\d{0,9})?$/.test(value)) throw Error('Enter a SOL amount with up to 9 decimals');
  const [whole, fractional = ''] = value.split('.');
  return (BigInt(whole) * 1000000000n + BigInt((fractional + '000000000').slice(0, 9))).toString();
};
const tokenAmount = (raw, decimals) => {
  const divisor = 10 ** Math.min(decimals, 9);
  return new Intl.NumberFormat('en-US', { maximumFractionDigits: 6 }).format(Number(raw) / divisor / 10 ** Math.max(0, decimals - 9));
};
const fromBase64 = value => Uint8Array.from(atob(value), character => character.charCodeAt(0));
const asBase64 = bytes => btoa(Array.from(bytes, byte => String.fromCharCode(byte)).join(''));

const sol = lamports => `${(Number(lamports) / 1e9).toLocaleString('en-US', { maximumFractionDigits: 9 })} SOL`;

// What Lean read out of the transaction bytes Jupiter built, before the wallet sees them.
function TxFacts({ tx }) {
  const rows = [
    ['Signer', tx.payerIsTaker && tx.onlyTakerSigns, 'Only your wallet signs and pays'],
    ['Programs', tx.programsKnown, 'Compute budget, System, Token, ATA and Jupiter only'],
    ['Swap', tx.jupiterSwaps === 1, `${tx.jupiterSwaps} Jupiter route, ${tx.slippageBps} bps slippage, ${tx.platformFeeBps} bps platform fee`],
    ['SOL out', tx.systemOnlyWraps, `${sol(tx.wrapLamports)} wrapped, the amount you set`],
    ['Token ops', tx.tokenOpsSafe && tx.ataOnlyCreates, 'Sync, close and create-account only'],
    ['Priority fee', true, `${Number(tx.priorityLamports).toLocaleString('en-US')} lamports at most`]
  ];
  return <div className="tx-facts">
    <dt>Transaction, read by Lean</dt>
    <dd>{rows.map(([name, ok, copy]) => <span key={name} className={ok ? 'pass' : 'fail'}><b>{name}</b>{copy}</span>)}</dd>
  </div>;
}

export default function TradePanel({ mint, rules, inspection }) {
  const [wallet, setWallet] = useState('');
  const [amount, setAmount] = useState('0.01');
  const [slippage, setSlippage] = useState('100');
  const [maxFee, setMaxFee] = useState('50');
  const [prepared, setPrepared] = useState(null);
  const [preview, setPreview] = useState(null);
  const [executed, setExecuted] = useState(null);
  const [busy, setBusy] = useState('');
  const [error, setError] = useState('');
  useEffect(() => { setPrepared(null); setPreview(null); setExecuted(null); setError(''); }, [mint, rules]);
  const connect = async () => {
    const walletProvider = provider();
    if (!walletProvider?.connect || !walletProvider?.signTransaction) throw Error('Install or unlock a Solana wallet that supports transaction signing');
    const connected = await walletProvider.connect();
    const address = connected.publicKey?.toString() || walletProvider.publicKey?.toString();
    if (!address) throw Error('Wallet did not return an address');
    setWallet(address);
    return address;
  };
  const prepare = async () => {
    setBusy('quote'); setError(''); setPrepared(null); setExecuted(null);
    try {
      const address = wallet || await connect();
      const response = await fetch('/api/trade/prepare', { method: 'POST', headers: { 'content-type': 'application/json' },
        body: JSON.stringify({ mint, wallet: address, amountLamports: toLamports(amount),
          slippageBps: Number(slippage), maxFeeBps: Number(maxFee), rules }) });
      const data = await response.json();
      if (!response.ok) throw Error(data.error || 'Could not prepare trade');
      if (!data.approved) throw Error(data.reason || 'Lean blocked this trade');
      setPrepared(data);
    } catch (failure) { setError(failure.message); }
    finally { setBusy(''); }
  };
  const checkQuote = async () => {
    setBusy('preview'); setError(''); setPreview(null); setPrepared(null);
    try {
      const response = await fetch('/api/trade/quote', { method: 'POST', headers: { 'content-type': 'application/json' },
        body: JSON.stringify({ mint, amountLamports: toLamports(amount),
          slippageBps: Number(slippage), maxFeeBps: Number(maxFee), rules }) });
      const data = await response.json();
      if (!response.ok) throw Error(data.error || 'Could not check quote');
      if (!data.quote) throw Error(data.reason || 'Lean blocked this quote');
      setPreview(data);
    } catch (failure) { setError(failure.message); }
    finally { setBusy(''); }
  };
  const signAndSubmit = async () => {
    if (!prepared) return;
    setBusy('sign'); setError('');
    try {
      if (Date.now() >= prepared.expiresAt) throw Error('Quote expired; prepare a new trade');
      const walletProvider = provider();
      if (!walletProvider?.publicKey || walletProvider.publicKey.toString() !== wallet)
        throw Error('Reconnect the wallet used for this quote');
      const transaction = VersionedTransaction.deserialize(fromBase64(prepared.transaction));
      const signed = await walletProvider.signTransaction(transaction);
      const response = await fetch('/api/trade/execute', { method: 'POST', headers: { 'content-type': 'application/json' },
        body: JSON.stringify({ id: prepared.id, signedTransaction: asBase64(signed.serialize()) }) });
      const data = await response.json();
      if (!response.ok) throw Error(data.error || 'Submission failed');
      setExecuted(data);
      setPrepared(null);
    } catch (failure) { setError(failure.message); }
    finally { setBusy(''); }
  };
  const reset = setter => event => { setter(event.target.value); setPrepared(null); setPreview(null); };
  const Review = ({ data }) => <dl className="trade-review">
    <div><dt>Route</dt><dd>{data.quote.router}</dd></div>
    <div><dt>Expected output</dt><dd>{tokenAmount(data.quote.outAmount, data.token.decimals)} {data.token.symbol}</dd></div>
    <div><dt>Minimum output</dt><dd>{tokenAmount(data.quote.minimumOutput, data.token.decimals)} {data.token.symbol}</dd></div>
    <div><dt>Jupiter fee</dt><dd>{data.quote.feeBps} bps</dd></div>
    <div className="trade-verdict"><dt>Lean quote check</dt><dd className={data.approved ? 'pass' : 'fail'}><span className="turnstile">⊢</span> {data.approved ? 'Within your limits' : 'Blocked'}</dd></div>
    {data.tx && <TxFacts tx={data.tx}/>}
    {data.curve && <div className="trade-curve"><dt>Bonding curve</dt><dd>Lean allows up to {tokenAmount(data.curve.maxOut, data.token?.decimals ?? 6)} for this spend{data.curve.quoteWithinCurve ? ', and the quote is within it' : ', and the quote is above it'}</dd></div>}
  </dl>;
  return <section className="panel trade-panel" aria-label="Lean guarded buy">
    <div className="trade-head"><h3>Guarded buy</h3><span className="meta">SOL → {inspection?.facts?.pair?.symbol || 'token'}</span></div>
    <p className="trade-copy">Set the bounds. Lean checks the live quote against them before your wallet signs.</p>
    <div className="trade-fields">
      <label className="trade-spend">Spend<span className="unit-input"><input type="text" inputMode="decimal" value={amount} onChange={reset(setAmount)}/><span>SOL</span></span></label>
      <label>Max slippage<span className="unit-input"><input type="number" min="0" max="1000" step="1" value={slippage} onChange={reset(setSlippage)}/><span>bps</span></span></label>
      <label>Max Jupiter fee<span className="unit-input"><input type="number" min="0" max="1000" step="1" value={maxFee} onChange={reset(setMaxFee)}/><span>bps</span></span></label>
    </div>
    <p className="trade-note">Your mint rules and the ${Number(rules.minLiquidity).toLocaleString()} minimum reported liquidity also apply.</p>
    {wallet && <p className="trade-wallet">Wallet {wallet.slice(0, 4)}…{wallet.slice(-4)}</p>}
    {!inspection?.pass && <p className="trade-message">Every rule, including the liquidity minimum, must pass before a trade can be prepared.</p>}
    {preview && <Review data={preview}/>}
    {preview && <p className="trade-note">Live quote only. Connect a funded wallet for a signable transaction.</p>}
    {prepared && <><Review data={{ ...prepared, approved: true }}/>
      <div className="trade-actions"><button className="button-primary wide" disabled={!!busy || Date.now() >= prepared.expiresAt} onClick={signAndSubmit}>{busy === 'sign' ? 'Waiting for wallet' : 'Sign and submit buy'}</button></div>
      <p className="trade-note">Wallet approval sends a real Solana mainnet swap. The quote expires 30 seconds after it is prepared.</p></>}
    {!prepared && !executed && <div className="trade-actions">
      <button className="button-secondary" disabled={!!busy || !inspection?.pass} onClick={checkQuote}>{busy === 'preview' ? 'Checking quote' : 'Check live quote'}</button>
      <button className="button-primary" disabled={!!busy || !inspection?.pass} onClick={prepare}>{busy === 'quote' ? 'Preparing' : wallet ? 'Prepare guarded buy' : 'Connect wallet and prepare'} <ArrowRight size={16}/></button>
    </div>}
    {executed && <p className="trade-message">{executed.status === 'Success' ? 'Swap confirmed' : `Swap ${executed.status?.toLowerCase() || 'failed'}`}{executed.signature && <a href={`https://explorer.solana.com/tx/${executed.signature}`} target="_blank" rel="noopener">View transaction <ExternalLink size={14}/></a>}</p>}
    {error && <p className="trade-error" role="alert">{error}</p>}
  </section>;
}
