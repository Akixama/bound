// Bound's only script. Everything else is HTML that Lean renders. This finds a Solana wallet through
// the Wallet Standard, asks the Lean server to prepare a buy for it, and has the wallet sign exactly
// the transaction Lean approved. The server refuses any signed bytes that differ from it.
(() => {
  const wallets = [];
  const register = (...found) => { for (const w of found) if (!wallets.includes(w)) wallets.push(w); return () => {}; };
  window.addEventListener('wallet-standard:register-wallet', e => { try { e.detail({ register }); } catch {} });
  window.dispatchEvent(new CustomEvent('wallet-standard:app-ready', { detail: { register } }));

  const form = document.querySelector('.trade-form');
  if (!form) return;
  const result = document.querySelector('[data-result]');
  const error = document.querySelector('[data-error]');
  const who = document.querySelector('[data-wallet]');
  const fail = message => { error.textContent = message; error.hidden = false; };
  const usable = w => w.features['standard:connect'] && w.features['solana:signTransaction'] &&
    w.chains.includes('solana:mainnet');
  let wallet = null, account = null, prepared = null;

  async function connect() {
    if (account) return account;
    const w = wallets.find(usable);
    if (!w) throw Error('Install or unlock a Solana wallet that supports transaction signing');
    const { accounts } = await w.features['standard:connect'].connect();
    const a = (accounts && accounts[0]) || w.accounts[0];
    if (!a) throw Error('The wallet did not share an account');
    wallet = w; account = a;
    who.textContent = `Wallet ${a.address.slice(0, 4)}…${a.address.slice(-4)}`;
    who.hidden = false;
    return a;
  }

  async function post(url, fields) {
    const r = await fetch(url, { method: 'POST', headers: { 'content-type': 'application/x-www-form-urlencoded' },
      body: new URLSearchParams(fields) });
    const d = await r.json();
    if (!r.ok) throw Error(d.error || 'Request failed');
    return d;
  }

  form.querySelector('[data-prepare]').addEventListener('click', async e => {
    const button = e.currentTarget;
    error.hidden = true; button.disabled = true;
    try {
      const a = await connect();
      const f = new FormData(form);
      const d = await post('/api/trade/prepare', { mint: form.dataset.mint, wallet: a.address,
        amount: f.get('amount'), slippage: f.get('slippage'), fee: f.get('fee') });
      result.innerHTML = d.html; // rendered and escaped by Lean
      prepared = d.approved ? { id: d.id, transaction: d.transaction, at: Date.now() } : null;
    } catch (x) { fail(x.message); }
    finally { button.disabled = false; }
  });

  result.addEventListener('click', async e => {
    const button = e.target.closest('[data-sign]');
    if (!button || !prepared) return;
    error.hidden = true; button.disabled = true; button.textContent = 'Waiting for wallet';
    try {
      if (Date.now() - prepared.at > 30000) throw Error('Quote expired; prepare a new buy');
      const bytes = Uint8Array.from(atob(prepared.transaction), c => c.charCodeAt(0));
      const [out] = await wallet.features['solana:signTransaction'].signTransaction(
        { account, transaction: bytes, chain: 'solana:mainnet' });
      const signed = btoa(Array.from(out.signedTransaction, b => String.fromCharCode(b)).join(''));
      const d = await post('/api/trade/execute', { id: prepared.id, signed });
      prepared = null;
      result.innerHTML = d.html;
    } catch (x) {
      fail(x.message);
      button.disabled = false; button.textContent = 'Sign and submit buy';
    }
  });
})();
