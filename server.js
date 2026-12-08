const http = require('node:http');
const fs = require('node:fs');
const path = require('node:path');
const { spawn } = require('node:child_process');
const readline = require('node:readline');
const { randomUUID } = require('node:crypto');
const os = require('node:os');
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
const PUMP = new PublicKey('6EF8rrecthR5Dkzon8Nwu78hRvfCKubJ14M5uBEwF6P');
const MAX_PRIORITY_LAMPORTS = '1000000';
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
async function solPriceMicroUsd() {
  return cached('sol-price', 60000, async () => {
    const pairs = await json(`${DEX}/tokens/v1/solana/${SOL}`);
    const best = pairs.filter(p => p.baseToken?.address === SOL && /^USD/.test(p.quoteToken?.symbol || ''))
      .sort((a, b) => (b.liquidity?.usd || 0) - (a.liquidity?.usd || 0))[0];
    const price = Number(best?.priceUsd);
    if (!Number.isFinite(price) || price <= 0) throw new Error('SOL price unavailable');
    return String(Math.round(price * 1e6));
  });
}
function parseCurve(line) {
  const f = line.trim().split(',');
  if (f.length !== 12) throw new Error('Lean could not read the bonding curve');
  return { allowed: f[0] === 'true', complete: f[1] === 'true', virtualSol: f[2], virtualTokens: f[3],
    realSol: f[4], realTokens: f[5], progressBps: Number(f[6]), liquidityUsd: Number(f[7]),
    liquidityPass: f[8] === 'true', tradable: f[9] === 'true', maxOut: f[10], quoteWithinCurve: f[11] === 'true' };
}
async function curveCheck(facts, spend, minLiquidity, quotedOut) {
  if (!facts.curveHex) return null;
  return parseCurve(await runLean(['curve', facts.curveHex, spend, await solPriceMicroUsd(), String(minLiquidity), quotedOut]));
}
async function decision(mint, rules) {
  if (!validMint(mint)) throw new Error('Invalid mint address');
  const checks = ['blockMint','blockFreeze','blockUnassessed'];
  if (checks.some(key => typeof rules?.[key] !== 'boolean')) throw new Error('Invalid policy');
  const minLiquidity = Math.floor(Number(rules.minLiquidity));
  if (!Number.isFinite(minLiquidity) || minLiquidity < 0 || minLiquidity > 1e12) throw new Error('Invalid liquidity threshold');
  const facts = await token(mint);
  const curve = await curveCheck(facts, '0', minLiquidity, '0');
  const liquidity = curve ? curve.liquidityUsd : Math.floor(facts.pair?.liquidityUsd || 0);
  const args = ['gate', rules.blockMint, rules.blockFreeze, rules.blockUnassessed, facts.mintAuthority, facts.freezeAuthority, facts.extensionsAssessed].map(value => value === 'gate' ? value : value ? '1' : '0');
  const fields = (await runLean([...args, String(liquidity), String(minLiquidity)])).trim().split(',');
  if (fields.length !== 6 || fields.some(x => x !== 'true' && x !== 'false'))
    throw new Error('Lean returned an invalid decision');
  const bits = fields.map(x => x === 'true');
  const marketPass = bits[4] && (!curve || curve.tradable);
  return { facts, curve, lean: { mintAllowed: bits[0], freezeAllowed: bits[1], extensionsAllowed: bits[2], authorityGate: bits[3] },
    market: { pass: marketPass, minimumUsd: minLiquidity, liquidityUsd: liquidity, source: curve ? 'curve' : 'market' },
    pass: bits[5] && marketPass, engine: 'Lean 4 persistent source runner' };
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
function parseTx(line) {
  const f = line.trim().split(',');
  if (f.length !== 15) return null;
  return { approved: f[0] === 'true', payerIsTaker: f[1] === 'true', onlyTakerSigns: f[2] === 'true',
    programsKnown: f[3] === 'true', systemOnlyWraps: f[4] === 'true', tokenOpsSafe: f[5] === 'true',
    ataOnlyCreates: f[6] === 'true', jupiterSwaps: Number(f[7]), wrapLamports: f[8], inAmount: f[9],
    quotedOut: f[10], slippageBps: Number(f[11]), platformFeeBps: Number(f[12]),
    computeUnitLimit: Number(f[13]), priorityLamports: f[14] };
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
  const curve = await curveCheck(facts, actualAmount, Math.floor(rules.minLiquidity), expectedOutput);
  const liquidity = String(curve ? curve.liquidityUsd : Math.floor(Math.max(0, facts.pair?.liquidityUsd || 0)));
  const flags = [rules.blockMint, rules.blockFreeze, rules.blockUnassessed,
    facts.mintAuthority, facts.freezeAuthority, facts.extensionsAssessed,
    order.inputMint === SOL && order.outputMint === mint, false, false].map(x => x ? '1' : '0');
  const args = ['quote', ...flags.slice(0, 6), amount, slippage, maxFee,
    String(Math.floor(rules.minLiquidity)), actualAmount, expectedOutput, guaranteedOutput,
    quotedFee, slippage, liquidity, ...flags.slice(6)];
  const checks = tradeBits(await runLean(args));
  const approved = checks.approved && (!curve || curve.allowed);
  return { approved, checks, curve, quote: { inAmount: actualAmount,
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
  const curve = await curveCheck(facts, actualAmount, Math.floor(rules.minLiquidity), expectedOutput);
  const liquidity = String(curve ? curve.liquidityUsd : Math.floor(Math.max(0, facts.pair?.liquidityUsd || 0)));
  const unsigned = typeof order.transaction === 'string' && order.transaction.length > 0
    ? VersionedTransaction.deserialize(Buffer.from(order.transaction, 'base64')) : null;
  const messageHex = unsigned ? Buffer.from(unsigned.message.serialize()).toString('hex') : '';
  const tx = unsigned ? parseTx(await runLean(['tx', messageHex, wallet, actualAmount, expectedOutput,
    slippage, maxFee, MAX_PRIORITY_LAMPORTS])) : null;
  const flags = [rules.blockMint, rules.blockFreeze, rules.blockUnassessed,
    facts.mintAuthority, facts.freezeAuthority, facts.extensionsAssessed,
    order.inputMint === SOL && order.outputMint === mint, !!tx && tx.payerIsTaker && tx.onlyTakerSigns,
    !!tx].map(x => x ? '1' : '0');
  const args = ['trade', ...flags.slice(0, 6), amount, slippage, maxFee,
    String(Math.floor(rules.minLiquidity)), actualAmount, expectedOutput, guaranteedOutput,
    quotedFee, slippage, liquidity, ...flags.slice(6)];
  const checks = tradeBits(await runLean(args));
  const quote = { inAmount: actualAmount, outAmount: expectedOutput, guaranteedOutput,
    feeBps: Number(quotedFee), slippageBps: Number(slippage), router: order.router,
    liquidityUsd: Number(liquidity), minimumOutput: checks.minimumOutput };
  if (!checks.approved) return { approved: false, reason: order.errorMessage || 'Lean blocked this quote', checks, quote, facts, tx, curve };
  if (!tx?.approved) return { approved: false, reason: 'Lean rejected the swap transaction Jupiter built', checks, quote, facts, tx, curve };
  if (curve && !curve.allowed) return { approved: false, reason: 'Lean blocked this buy on the bonding curve', checks, quote, facts, tx, curve };
  for (const [key, value] of preparedTrades) if (value.expiresAt < Date.now()) preparedTrades.delete(key);
  const id = randomUUID();
  const expiresAt = Date.now() + 30000;
  preparedTrades.set(id, { message: Buffer.from(unsigned.message.serialize()).toString('base64'),
    requestId: order.requestId, wallet, expiresAt });
  return { approved: true, id, expiresAt, transaction: order.transaction, checks, quote, tx, curve,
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
    const pairFacts = bestPair ? pairView(bestPair) : null;
    let curveHex = null;
    if (pairFacts?.onCurve && pairFacts.dex === 'pumpfun') {
      const [curveKey] = PublicKey.findProgramAddressSync([Buffer.from('bonding-curve'), new PublicKey(mint).toBuffer()], PUMP);
      const curveAccount = await rpc('getAccountInfo', [curveKey.toBase58(), { encoding: 'base64', commitment: 'confirmed' }]);
      if (curveAccount.value?.owner === PUMP.toBase58())
        curveHex = Buffer.from(curveAccount.value.data[0], 'base64').toString('hex');
    }
    return {
      mint, slot: account.context.slot, checkedAt: new Date().toISOString(),
      tokenProgram: owner === TOKEN_2022 ? 'Token-2022' : 'SPL Token',
      mintAuthority, freezeAuthority,
      extensionsAssessed,
      extensionTypes,
      supply, decimals,
      pair: pairFacts, curveHex,
      sources: { rpc: RPC, market: DEX, explorer: `https://explorer.solana.com/address/${mint}` }
    };
  });
}
/* Lean writes and checks a certificate for a launch: the launch, `stated` by `decide`, `proven` by `bound`. */
const U64_MAX = 18446744073709551615n;
function launchNumber(value, name) {
  const text = String(value ?? '').trim();
  if (!/^\d{1,20}$/.test(text) || BigInt(text) > U64_MAX) throw Object.assign(new Error(`${name} must be a whole number that fits in a u64`), { status: 400 });
  return BigInt(text).toString();
}
function launchLabel(value, max) { return String(value || '').replace(/[^A-Za-z0-9 ._-]/g, '').trim().slice(0, max); }
function certificate(l) {
  return `import Bound.Launch
open Bound.Launch

/-- ${l.name || 'Unnamed'}${l.ticker ? ` (${l.ticker})` : ''}: a launch on the Bound curve. -/
def launch : Launch :=
  { virtualSol := ${l.virtualSol}, virtualTokens := ${l.virtualTokens}, curveSupply := ${l.curveSupply},
    poolReserve := ${l.poolReserve}, feeBps := ${l.feeBps}, graduationSol := ${l.graduationSol} }

/-- Lean works out that the numbers are stated well. -/
theorem stated : launch.Valid := by decide

/-- So every promise in \`Bound.Launch.Promises\` holds for this coin. -/
theorem proven : Promises launch := bound launch stated

#print axioms proven
`;
}
function compileLean(source) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'bound-cert-'));
  const file = path.join(dir, 'Certificate.lean');
  fs.writeFileSync(file, source);
  return new Promise(resolve => {
    const child = spawn(LEAN, [file], { cwd: path.join(ROOT, 'lean'), env: { ...process.env, LEAN_PATH: path.join(ROOT, 'lean') }, windowsHide: true });
    let out = '';
    child.stdout.on('data', c => { out += c; });
    child.stderr.on('data', c => { out += c; });
    const timer = setTimeout(() => child.kill(), 60000);
    child.on('close', code => {
      clearTimeout(timer);
      fs.rmSync(dir, { recursive: true, force: true });
      resolve({ code, output: out.split(file).join('Certificate.lean').trim() });
    });
  });
}
const checkNames = ['decimals', 'virtualSol', 'curveSupply', 'supplyBelowVirtual', 'fitsU64', 'feeCap', 'graduationSol', 'reserveFits', 'graduationReachable', 'poolCovers', 'totalFits', 'poolOpens'];
async function launchCheck(input) {
  const l = {
    name: launchLabel(input.name, 32), ticker: launchLabel(input.ticker, 10).toUpperCase(),
    virtualSol: launchNumber(input.virtualSol, 'Virtual SOL'), virtualTokens: launchNumber(input.virtualTokens, 'Virtual tokens'),
    curveSupply: launchNumber(input.curveSupply, 'Supply'), poolReserve: launchNumber(input.poolReserve, 'Pool reserve'), feeBps: launchNumber(input.feeBps, 'Fee'),
    graduationSol: launchNumber(input.graduationSol, 'Graduation SOL')
  };
  const buy = launchNumber(input.buyLamports ?? '500000000', 'Buy size');
  const key = `launch:${JSON.stringify(l)}:${buy}`;
  return cached(key, 10 * 60 * 1000, async () => {
    const parts = (await runLean(['launch', l.virtualSol, l.virtualTokens, l.curveSupply, l.poolReserve, l.feeBps, l.graduationSol, buy])).split(',');
    const n = checkNames.length;
    if (parts.length !== n + 16) throw new Error('Lean returned an unexpected launch result');
    const checks = Object.fromEntries(checkNames.map((name, i) => [name, parts[i] === 'true']));
    const valid = parts[n] === 'true';
    const [openPricePerMillion, firstBuyTokens, buys, sold, vSol, vTok, realSol, fees, graduated, migrated, poolSol, poolTokens, burned, lastPricePerMillion, poolPricePerMillion] = parts.slice(n + 1);
    const source = certificate(l);
    const compiled = valid ? await compileLean(source) : null;
    const axiomLine = compiled?.output.match(/'proven' depends on axioms: \[([^\]]*)\]/);
    const axioms = axiomLine ? axiomLine[1].split(',').map(a => a.trim()).filter(Boolean) : [];
    const certified = Boolean(compiled && compiled.code === 0 && axiomLine && !axioms.includes('sorryAx') && !/error/.test(compiled.output));
    return {
      launch: l, checks, valid, certified, axioms, certificate: source, leanOutput: compiled?.output || '',
      preview: {
        buyLamports: buy, openPricePerMillion, firstBuyTokens, buys: Number(buys), sold, vSol, vTok, realSol, fees,
        graduated: graduated === 'true', migrated: migrated === 'true', poolSol, poolTokens, burned, lastPricePerMillion, poolPricePerMillion
      },
      lean: 'Lean 4.36.0'
    };
  });
}
let auditPromise = null;
function proofAudit() {
  if (!auditPromise) auditPromise = new Promise((resolve, reject) => {
    const child = spawn(LEAN, ['--run', 'Audit.lean'], { cwd: path.join(ROOT, 'lean'), env: { ...process.env, LEAN_PATH: path.join(ROOT, 'lean') }, windowsHide: true });
    let out = '', err = '';
    child.stdout.on('data', c => { out += c; });
    child.stderr.on('data', c => { err += c; });
    child.on('error', reject);
    child.on('close', () => {
      try { resolve(JSON.parse(out)); } catch { auditPromise = null; reject(new Error(`Proof audit failed: ${err.slice(-300) || out.slice(-300)}`)); }
    });
  });
  return auditPromise;
}
function onchainReport() {
  const file = path.join(ROOT, 'onchain', 'build', 'report.json');
  if (!fs.existsSync(file)) return { built: false };
  return { built: true, ...JSON.parse(fs.readFileSync(file, 'utf8')) };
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
    if (url.pathname === '/api/launch/check' && req.method === 'POST') return send(res, 200, await launchCheck(await readBody(req)));
    if (url.pathname === '/api/proofs') return send(res, 200, await proofAudit());
    if (url.pathname === '/api/onchain') return send(res, 200, onchainReport());
    if (url.pathname === '/api/trade/execute' && req.method === 'POST') return send(res, 200, await executeTrade(await readBody(req)));
    if (req.method !== 'GET') return error(res, 405, 'Method not allowed');
    const file = path.resolve(ROOT, '.' + (url.pathname === '/' ? '/index.html' : url.pathname));
    if (!file.startsWith(ROOT + path.sep)) return error(res, 403, 'Forbidden');
    const data = fs.readFileSync(file);
    return send(res, 200, data, types[path.extname(file)] || 'application/octet-stream');
  } catch (e) { return error(res, e.status || (e.code === 'ENOENT' ? 404 : 502), e.message || 'Service unavailable'); }
}).listen(PORT, '127.0.0.1', () => { console.log(`Bound listening on http://127.0.0.1:${PORT}`); startLean(); });
