const http = require('node:http');
const fs = require('node:fs');
const path = require('node:path');
const { spawn } = require('node:child_process');
const readline = require('node:readline');
const { randomUUID } = require('node:crypto');
const { PublicKey, VersionedTransaction } = require('@solana/web3.js');

const ROOT = __dirname;
const PORT = Number(process.env.PORT || 4173);
const RPC = 'https://api.mainnet-beta.solana.com';
const DEX = 'https://api.dexscreener.com';
const LEGACY_TOKEN = 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA';
const TOKEN_2022 = 'TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb';
const LEAN = process.env.BOUND_LEAN || 'lean';
const JUPITER = 'https://api.jup.ag/swap/v2';
const SOL = 'So11111111111111111111111111111111111111112';
const cache = new Map();
const preparedTrades = new Map();
let leanWorker = null, leanReady = false, leanActive = null, leanPending = [], leanStartTimer = null, leanStderr = '';

function failLean(reason) {
  const worker = leanWorker;
  leanWorker = null; leanReady = false;
  clearTimeout(leanStartTimer);
  const error = new Error(`${reason.message}${leanStderr ? ': ' + leanStderr.slice(-500) : ''}`);
  if (leanActive) { clearTimeout(leanActive.timer); leanActive.reject(error); leanActive = null; }
  for (const job of leanPending.splice(0)) job.reject(error);
  if (worker && !worker.killed) worker.kill();
}
function flushLean() {
  if (!leanReady || leanActive || !leanPending.length) return;
  leanActive = leanPending.shift();
  leanActive.timer = setTimeout(() => failLean(new Error('Lean decision timed out')), 30000);
  leanWorker.stdin.write(leanActive.args.join(',') + '\n');
}
function startLean() {
  if (leanWorker) return;
  leanStderr = '';
  const worker = spawn(LEAN, ['--run', 'Main.lean', '--serve'], {
    cwd: path.join(ROOT, 'lean'),
    env: { ...process.env, LEAN_PATH: path.join(ROOT, 'lean') },
    windowsHide: true,
    stdio: ['pipe', 'pipe', 'pipe']
  });
  leanWorker = worker;
  leanStartTimer = setTimeout(() => failLean(new Error('Lean failed to start')), 180000);
  worker.stderr.on('data', chunk => { leanStderr += chunk.toString(); });
  readline.createInterface({ input: worker.stdout }).on('line', line => {
    if (leanWorker !== worker) return;
    if (line === 'READY') { leanReady = true; clearTimeout(leanStartTimer); flushLean(); return; }
    if (!leanActive) return;
    const job = leanActive; leanActive = null; clearTimeout(job.timer);
    job.resolve(line); flushLean();
  });
  worker.on('error', error => failLean(error));
  worker.on('exit', code => { if (leanWorker === worker) failLean(new Error(`Lean exited with code ${code}`)); });
}
function runLean(args) {
  return new Promise((resolve, reject) => {
    leanPending.push({ args, resolve, reject });
    startLean(); flushLean();
  });
}

function send(res, status, data, type = 'application/json; charset=utf-8') {
  res.writeHead(status, { 'content-type': type, 'cache-control': 'no-store', 'access-control-allow-origin': 'http://127.0.0.1:4173' });
  res.end(typeof data === 'string' || Buffer.isBuffer(data) ? data : JSON.stringify(data));
}
function error(res, status, message) { send(res, status, { error: message }); }
async function json(url, init = {}) {
  const response = await fetch(url, { ...init, signal: AbortSignal.timeout(12000), headers: { 'user-agent': 'Bound/0.2', ...(init.headers || {}) } });
  if (!response.ok) throw new Error(`Upstream returned ${response.status}`);
  return response.json();
}
async function cached(key, age, work) {
  const hit = cache.get(key);
  if (hit && Date.now() - hit.at < age) return hit.value;
  const value = await work(); cache.set(key, { at: Date.now(), value }); return value;
}
async function rpc(method, params) {
  const body = await json(RPC, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ jsonrpc: '2.0', id: 1, method, params }) });
  if (body.error) throw new Error(body.error.message || 'Solana RPC error');
  return body.result;
}
function validMint(mint) { return /^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(mint || ''); }
function pairView(pair) {
  return {
    mint: pair.baseToken?.address,
    name: pair.baseToken?.name || 'Unnamed token',
    symbol: pair.baseToken?.symbol || '—',
    dex: pair.dexId,
    pair: pair.pairAddress,
    url: pair.url,
    image: pair.info?.imageUrl || null,
    priceUsd: Number(pair.priceUsd || 0),
    marketCapUsd: Number(pair.marketCap || pair.fdv || 0),
    liquidityUsd: Number(pair.liquidity?.usd || 0),
    // Launchpad bonding curves (pump.fun, Meteora DBC, LaunchLab) have no pool yet, so DEX Screener reports no liquidity.
    liquidityReported: Number.isFinite(Number(pair.liquidity?.usd)),
    onCurve: !Number.isFinite(Number(pair.liquidity?.usd)) && /pumpfun|meteoradbc|launchlab|moonshot|boop|bonk/i.test(pair.dexId || ''),
    volume24hUsd: Number(pair.volume?.h24 || 0),
    change1h: Number(pair.priceChange?.h1 || 0),
    createdAt: pair.pairCreatedAt || null,
  };
}
async function readBody(req) {
  let text = '';
  for await (const chunk of req) {
    text += chunk.toString('utf8');
    if (text.length > 20000) throw new Error('Request too large');
  }
  return JSON.parse(text);
}
async function decision(mint, rules) {
  if (!validMint(mint)) throw new Error('Invalid mint address');
  const checks = ['blockMint','blockFreeze','blockUnassessed'];
  if (checks.some(key => typeof rules?.[key] !== 'boolean')) throw new Error('Invalid policy');
  const minLiquidity = Number(rules.minLiquidity);
  if (!Number.isFinite(minLiquidity) || minLiquidity < 0 || minLiquidity > 1e12) throw new Error('Invalid liquidity threshold');
  const facts = await token(mint);
  const args = [rules.blockMint, rules.blockFreeze, rules.blockUnassessed, facts.mintAuthority, facts.freezeAuthority, facts.extensionsAssessed].map(value => value ? '1' : '0');
  const fields = (await runLean(args)).trim().split(',');
  if (fields.length !== 4 || fields.some(x => x !== 'true' && x !== 'false'))
    throw new Error('Lean returned an invalid decision');
  const bits = fields.map(x => x === 'true');
  if (bits[3] !== (bits[0] && bits[1] && bits[2]))
    throw new Error('Lean returned an inconsistent decision');
  const marketPass = !!facts.pair && facts.pair.liquidityUsd >= minLiquidity;
  return { facts, lean: { mintAllowed:bits[0], freezeAllowed:bits[1], extensionsAllowed:bits[2], authorityGate:bits[3] }, market: { pass:marketPass, minimumUsd:minLiquidity }, pass:bits[3] && marketPass, engine:'Lean 4 persistent source runner' };
}

function exactNatural(value, maximum) {
  const raw = String(value);
  if (!/^(0|[1-9][0-9]*)$/.test(raw)) throw new Error('Enter an exact nonnegative integer');
  const parsed = BigInt(raw);
  if (parsed > BigInt(maximum)) throw new Error('Trade limit is too large');
  return raw;
}
function walletKey(value) {
  try { return new PublicKey(value).toBase58(); }
  catch { throw new Error('Connect a valid Solana wallet'); }
}
function tradeBits(line) {
  const fields = line.trim().split(',');
  if (fields.length !== 10 || fields.slice(0, 9).some(x => x !== 'true' && x !== 'false') || !/^[0-9]+$/.test(fields[9]))
    throw new Error('Lean returned an invalid trade decision');
  return {
    approved: fields[0] === 'true', authority: fields[1] === 'true', spend: fields[2] === 'true',
    slippage: fields[3] === 'true', fee: fields[4] === 'true', liquidity: fields[5] === 'true',
    target: fields[6] === 'true', taker: fields[7] === 'true', transaction: fields[8] === 'true',
    minimumOutput: fields[9]
  };
}
async function quoteTrade(input) {
  const mint = input.mint;
  if (!validMint(mint) || mint === SOL) throw new Error('Enter the token mint to buy');
  const amount = exactNatural(input.amountLamports, '100000000000');
  if (BigInt(amount) < 1000000n) throw new Error('Minimum buy is 0.001 SOL');
  const slippage = exactNatural(input.slippageBps, 1000);
  const maxFee = exactNatural(input.maxFeeBps, 1000);
  const rules = input.rules;
  const facts = await token(mint);
  const authority = await decision(mint, rules);
  if (!authority.lean.authorityGate) return { approved: false, reason: 'Mint authority rules blocked this quote' };
  const params = new URLSearchParams({ inputMint: SOL, outputMint: mint, amount, slippageBps: slippage });
  const headers = process.env.JUPITER_API_KEY ? { 'x-api-key': process.env.JUPITER_API_KEY } : {};
  const order = await json(`${JUPITER}/order?${params}`, { headers });
  const actualAmount = exactNatural(order.inAmount, '100000000000');
  const expectedOutput = exactNatural(order.outAmount, '18446744073709551615');
  const guaranteedOutput = exactNatural(order.otherAmountThreshold, '18446744073709551615');
  const quotedFee = exactNatural(order.feeBps, 10000);
  const liquidity = String(Math.floor(Math.max(0, facts.pair?.liquidityUsd || 0)));
  const flags = [rules.blockMint, rules.blockFreeze, rules.blockUnassessed,
    facts.mintAuthority, facts.freezeAuthority, facts.extensionsAssessed,
    order.inputMint === SOL && order.outputMint === mint, false, false].map(x => x ? '1' : '0');
  const args = ['quote', ...flags.slice(0, 6), amount, slippage, maxFee,
    String(Math.floor(rules.minLiquidity)), actualAmount, expectedOutput, guaranteedOutput,
    quotedFee, slippage, liquidity, ...flags.slice(6)];
  const checks = tradeBits(await runLean(args));
  return { approved: checks.approved, checks, quote: { inAmount: actualAmount,
    outAmount: expectedOutput, guaranteedOutput, minimumOutput: checks.minimumOutput,
    feeBps: Number(quotedFee), slippageBps: Number(slippage), router: order.router,
    liquidityUsd: Number(liquidity) },
    token: { mint, symbol: facts.pair?.symbol || mint.slice(0, 5), decimals: facts.decimals } };
}
async function prepareTrade(input) {
  const mint = input.mint;
  if (!validMint(mint) || mint === SOL) throw new Error('Enter the token mint to buy');
  const wallet = walletKey(input.wallet);
  const amount = exactNatural(input.amountLamports, '100000000000');
  if (BigInt(amount) < 1000000n) throw new Error('Minimum buy is 0.001 SOL');
  const slippage = exactNatural(input.slippageBps, 1000);
  const maxFee = exactNatural(input.maxFeeBps, 1000);
  const rules = input.rules;
  const facts = await token(mint);
  const authority = await decision(mint, rules);
  if (!authority.lean.authorityGate) return { approved: false, reason: 'Mint authority rules blocked this trade', facts, checks: { authority: false } };
  const params = new URLSearchParams({ inputMint: SOL, outputMint: mint, amount, taker: wallet, slippageBps: slippage });
  const headers = process.env.JUPITER_API_KEY ? { 'x-api-key': process.env.JUPITER_API_KEY } : {};
  const order = await json(`${JUPITER}/order?${params}`, { headers });
  const actualAmount = exactNatural(order.inAmount, '100000000000');
  const expectedOutput = exactNatural(order.outAmount, '18446744073709551615');
  const guaranteedOutput = exactNatural(order.otherAmountThreshold, '18446744073709551615');
  const quotedFee = exactNatural(order.feeBps, 10000);
  const liquidity = String(Math.floor(Math.max(0, facts.pair?.liquidityUsd || 0)));
  const transactionPresent = typeof order.transaction === 'string' && order.transaction.length > 0;
  const unsigned = transactionPresent ? VersionedTransaction.deserialize(Buffer.from(order.transaction, 'base64')) : null;
  const required = unsigned?.message.staticAccountKeys.slice(0, unsigned.message.header.numRequiredSignatures) || [];
  const takerMatches = required.some(key => key.toBase58() === wallet);
  const flags = [rules.blockMint, rules.blockFreeze, rules.blockUnassessed,
    facts.mintAuthority, facts.freezeAuthority, facts.extensionsAssessed,
    order.inputMint === SOL && order.outputMint === mint, takerMatches,
    transactionPresent].map(x => x ? '1' : '0');
  const args = ['trade', ...flags.slice(0, 6), amount, slippage, maxFee,
    String(Math.floor(rules.minLiquidity)), actualAmount, expectedOutput, guaranteedOutput,
    quotedFee, slippage, liquidity, ...flags.slice(6)];
  const checks = tradeBits(await runLean(args));
  const quote = { inAmount: actualAmount, outAmount: expectedOutput, guaranteedOutput,
    feeBps: Number(quotedFee), slippageBps: Number(slippage), router: order.router,
    liquidityUsd: Number(liquidity), minimumOutput: checks.minimumOutput };
  if (!checks.approved) return { approved: false, reason: order.errorMessage || 'Lean blocked this quote', checks, quote, facts };
  for (const [key, value] of preparedTrades) if (value.expiresAt < Date.now()) preparedTrades.delete(key);
  const id = randomUUID();
  const expiresAt = Date.now() + 30000;
  preparedTrades.set(id, { message: Buffer.from(unsigned.message.serialize()).toString('base64'),
    requestId: order.requestId, wallet, expiresAt });
  return { approved: true, id, expiresAt, transaction: order.transaction, checks, quote,
    token: { mint, symbol: facts.pair?.symbol || mint.slice(0, 5), decimals: facts.decimals },
    slot: facts.slot };
}
async function executeTrade(input) {
  const prepared = preparedTrades.get(input.id);
  if (!prepared) throw new Error('Prepared trade expired or was already submitted');
  preparedTrades.delete(input.id);
  if (Date.now() > prepared.expiresAt) throw new Error('Prepared trade expired; request a fresh quote');
  const signed = VersionedTransaction.deserialize(Buffer.from(input.signedTransaction, 'base64'));
  if (Buffer.from(signed.message.serialize()).toString('base64') !== prepared.message)
    throw new Error('Signed transaction differs from the Lean-approved transaction');
  const required = signed.message.staticAccountKeys.slice(0, signed.message.header.numRequiredSignatures);
  const signerIndex = required.findIndex(key => key.toBase58() === prepared.wallet);
  if (signerIndex < 0 || signed.signatures[signerIndex].every(x => x === 0))
    throw new Error('Wallet signature is missing');
  const headers = { 'content-type': 'application/json', ...(process.env.JUPITER_API_KEY ? { 'x-api-key': process.env.JUPITER_API_KEY } : {}) };
  const result = await json(`${JUPITER}/execute`, { method: 'POST', headers,
    body: JSON.stringify({ signedTransaction: input.signedTransaction, requestId: prepared.requestId }) });
  return { status: result.status, signature: result.signature, error: result.error || null,
    inputAmount: result.totalInputAmount, outputAmount: result.totalOutputAmount };
}
async function feed() {
  return cached('feed', 30000, async () => {
    const profiles = await json(`${DEX}/token-profiles/latest/v1`);
    const addresses = [...new Set(profiles.filter(p => p.chainId === 'solana' && validMint(p.tokenAddress)).map(p => p.tokenAddress))].slice(0, 30);
    if (!addresses.length) return { source: 'DEX Screener latest token profiles', updatedAt: new Date().toISOString(), tokens: [] };
    const pairs = await json(`${DEX}/tokens/v1/solana/${addresses.join(',')}`);
    const best = new Map();
    for (const pair of pairs) {
      if (pair.chainId !== 'solana' || !addresses.includes(pair.baseToken?.address)) continue;
      const old = best.get(pair.baseToken.address);
      if (!old || (pair.liquidity?.usd || 0) > (old.liquidity?.usd || 0)) best.set(pair.baseToken.address, pair);
    }
    return { source: 'DEX Screener latest token profiles', updatedAt: new Date().toISOString(), tokens: addresses.map(a => best.get(a)).filter(Boolean).map(pairView) };
  });
}
async function token(mint) {
  return cached(`token:${mint}`, 15000, async () => {
    const [account, pairs] = await Promise.all([
      rpc('getAccountInfo', [mint, { encoding: 'base64', commitment: 'confirmed' }]),
      json(`${DEX}/latest/dex/tokens/${mint}`)
    ]);
    if (!account.value) throw new Error('Mint account not found on Solana mainnet');
    const owner = account.value.owner;
    if (owner !== LEGACY_TOKEN && owner !== TOKEN_2022) throw new Error('Address is not an SPL token mint');
    const bytes = Buffer.from(account.value.data[0], 'base64');
    const decoded = (await runLean(['mint', owner === TOKEN_2022 ? '1' : '0', bytes.toString('hex')])).trim();
    const fields = decoded.split(',');
    if (fields.length !== 6 || fields.slice(0, 3).some(x => x !== 'true' && x !== 'false') ||
        !/^\d+$/.test(fields[3]) || !/^\d+$/.test(fields[4]) ||
        (fields[5] && !/^\d+(;\d+)*$/.test(fields[5])))
      throw new Error('Lean could not decode this mint account');
    const mintAuthority = fields[0] === 'true';
    const freezeAuthority = fields[1] === 'true';
    const extensionsAssessed = fields[2] === 'true';
    const supply = fields[3];
    const decimals = Number(fields[4]);
    const extensionTypes = fields[5] ? fields[5].split(';').map(Number) : [];
    const bestPair = (pairs.pairs || []).filter(p => p.chainId === 'solana' && p.baseToken?.address === mint).sort((a,b) => (b.liquidity?.usd || 0) - (a.liquidity?.usd || 0))[0];
    return {
      mint, slot: account.context.slot, checkedAt: new Date().toISOString(),
      tokenProgram: owner === TOKEN_2022 ? 'Token-2022' : 'SPL Token',
      mintAuthority, freezeAuthority,
      extensionsAssessed,
      extensionTypes,
      supply, decimals,
      pair: bestPair ? pairView(bestPair) : null,
      sources: { rpc: RPC, market: DEX, explorer: `https://explorer.solana.com/address/${mint}` }
    };
  });
}
const types = { '.html': 'text/html; charset=utf-8', '.css': 'text/css; charset=utf-8', '.js': 'text/javascript; charset=utf-8', '.lean': 'text/plain; charset=utf-8', '.md': 'text/plain; charset=utf-8', '.svg': 'image/svg+xml', '.ttf': 'font/ttf' };
http.createServer(async (req, res) => {
  try {
    const url = new URL(req.url, `http://127.0.0.1:${PORT}`);
    if (url.pathname === '/api/health') return send(res, 200, { ok: true, network: 'solana-mainnet', sources: [RPC, DEX] });
    if (url.pathname === '/api/feed') return send(res, 200, await feed());
    if (url.pathname === '/api/token') {
      const mint = url.searchParams.get('mint');
      if (!validMint(mint)) return error(res, 400, 'Enter a valid Solana mint address');
      return send(res, 200, await token(mint));
    }
    if (url.pathname === '/api/decision' && req.method === 'POST') {
      const input = await readBody(req);
      return send(res, 200, await decision(input.mint, input.rules));
    }
    if (url.pathname === '/api/trade/prepare' && req.method === 'POST') return send(res, 200, await prepareTrade(await readBody(req)));
    if (url.pathname === '/api/trade/quote' && req.method === 'POST') return send(res, 200, await quoteTrade(await readBody(req)));
    if (url.pathname === '/api/trade/execute' && req.method === 'POST') return send(res, 200, await executeTrade(await readBody(req)));
    if (req.method !== 'GET') return error(res, 405, 'Method not allowed');
    const file = path.resolve(ROOT, '.' + (url.pathname === '/' ? '/index.html' : url.pathname));
    if (!file.startsWith(ROOT + path.sep)) return error(res, 403, 'Forbidden');
    const data = fs.readFileSync(file);
    return send(res, 200, data, types[path.extname(file)] || 'application/octet-stream');
  } catch (e) { return error(res, e.code === 'ENOENT' ? 404 : 502, e.message || 'Service unavailable'); }
}).listen(PORT, '127.0.0.1', () => { console.log(`Bound listening on http://127.0.0.1:${PORT}`); startLean(); });
