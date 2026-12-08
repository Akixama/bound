# Bound

Bound is a Solana trading desk with a Lean 4 decision engine. It reads live mints, shows recent token profiles, and can prepare a SOL-to-token buy through Jupiter. The trader chooses authority, liquidity, spend, slippage, and fee limits. Lean parses the mint bytes and evaluates those limits. The trader's wallet must approve the exact prepared transaction before the server submits it.

## Run

Use Node 22+ and Lean 4.36.0. Compile the Lean modules from `lean/`:

```powershell
$env:LEAN_PATH=(Get-Location).Path
lean -o Bound/Gate.olean Bound/Gate.lean
lean -o Bound/Mint.olean Bound/Mint.lean
lean -o Bound/Trade.olean Bound/Trade.lean
lean Main.lean
```

Then run from this directory:

```powershell
npm install
npm run build
node server.js
```

Open http://127.0.0.1:4173/. If Lean is not on `PATH`, set `BOUND_LEAN` to the executable path. Bound fails closed if Lean is unavailable. Jupiter's keyless API currently supports low request rates; `JUPITER_API_KEY` is optional and increases capacity. No key or paid service is required for local use.

## What Lean runs

- `Gate.lean` decides whether the selected mint authority, freeze authority, and extension conditions pass.
- `Mint.lean` decodes the raw SPL mint account bytes, including Token-2022 extension tags. Unknown or malformed extensions are marked unassessed.
- `Trade.lean` checks the live quote against spend, slippage, fee, liquidity, target, required signer, and minimum output conditions. Its theorems show that an approved quote satisfies the stated limits.
- `Main.lean` is the persistent Lean process used by the Node transport. The interface serves these exact source files.

The server stores the approved transaction message for 30 seconds. On submission it rejects a signed transaction whose message differs from the prepared one. The wallet signs locally; Bound never receives a private key. Jupiter handles swap construction and landing.

## Trust boundaries

The proofs cover Lean's definitions and the facts supplied to them. They do not prove that Solana RPC or DEX Screener reports are honest, that Jupiter's assembled transaction has the quoted economic effect, that a route remains liquid, or that a wallet extension behaves correctly. The transaction is only signed after the trader reviews it in their wallet. The current implementation supports injected Phantom-style wallets and SOL-to-token buys; it does not provide sells or automated orders.

The feed is DEX Screener's recent **token profile sample**, not every launch. Reported liquidity is checked at quote time and can change. The public RPC and keyless Jupiter endpoints can rate limit. An unfunded wallet can inspect a live quote but cannot receive a signable transaction.

## Lean share

Measured on 2026-12-08 over handwritten source, counting non-blank lines and excluding dependencies and build output:

| Language | Files | Lines | Share |
| --- | --- | --- | --- |
| Lean 4 | `lean/Main.lean`, `lean/Bound/*.lean` | 294 | 18% |
| JavaScript / JSX | `server.js`, `src/*.js(x)`, config | 974 | 59% |
| CSS | `src/styles.css` | 370 | 23% |

Excluding styling, Lean is 23% of the logic. Lean decides every verdict (mint decoding, the authority gate, the trade limits), while JavaScript handles transport, RPC, the Jupiter calls and the interface.

## Where this is going

The starting point was Toly's [lean-svm](https://github.com/aeyakovenko/lean-svm), which compiles Lean 4 to Solana sBPF and ships a pump-style bonding-curve launchpad (`Examples/BondingCurve.lean`) with kernel-checked curve and solvency proofs. Bound is the off-chain half of that idea today. The goal is to move more of it into Lean:

1. Decode the Jupiter-assembled transaction in Lean and prove it matches the approved quote, instead of trusting the route.
2. Read bonding-curve state for launchpad tokens (pump.fun, Meteora DBC) in Lean, so curve tokens get a real liquidity and price check instead of "on curve".
3. Deploy a small Lean program on-chain through lean-svm, such as a guarded-buy wrapper or a launchpad whose curve invariant is proved, once lean-svm is audited enough to hold funds.

lean-svm is experimental and unaudited. Bound does not currently deploy or custody funds in an on-chain Lean program.
