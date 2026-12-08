# Bound

Bound is a Solana desk and launchpad written mostly in Lean 4.

- **Desk.** Before a wallet signs a SOL-to-token buy, Lean reads the token's mint account and its bonding curve, and decodes the exact transaction Jupiter built. It checks all of them against the trader's rules.
- **Launchpad.** Every rule of a coin is a theorem. A creator states the numbers. Lean decides whether they are valid, writes the coin's certificate and proves twelve promises about it. The on-chain program is written in Lean too, compiled to Solana bytecode with [lean-svm](https://github.com/aeyakovenko/lean-svm).

## Run

Use Node 22+ and Lean 4.36.0. If `lean` is not on `PATH`, set `BOUND_LEAN` to the executable.

```powershell
npm install
npm run lean
npm run build
node server.js
```

`npm run lean` compiles the Lean modules in order and runs the proof audit. It fails if any proof rests on `sorry`, on a new axiom or on `native_decide`. Then open http://127.0.0.1:4173/. Bound fails closed if Lean is unavailable. `JUPITER_API_KEY` is optional.

The on-chain program has its own check (Lean, Rust 1.97.1, lean-svm cloned into `onchain/vendor/lean-svm`, see `onchain/lakefile.toml`):

```powershell
sh onchain/check.sh
```

## The launchpad

`lean/Bound/Launch.lean` is the model:

```lean
def launch : Launch :=
  { virtualSol := 30000000000, virtualTokens := 1073000000000000, curveSupply := 793100000000000,
    feeBps := 100, graduationSol := 80000000000 }

theorem stated : launch.Valid := by decide
theorem proven : Promises launch := bound launch stated
```

`Valid` holds nine conditions, including a fee of at most 1% and a graduation target the curve can reach. `Promises` holds for any list of buys, sells and claims, in any order:

| Promise | What it says |
| --- | --- |
| `vault_always_covers` | The curve holds every lamport of reserve and fees it owes |
| `supply_is_fixed` | No trades sell more than the supply minted into the curve |
| `k_never_falls` | The product of the reserves never falls |
| `never_runs_dry` | The token reserve never runs out |
| `never_below_open` | The coin never trades below its opening price |
| `locked_after_graduation` | A graduated curve takes no buy and no sell |
| `graduation_is_final` | Once graduated, always graduated |
| `buyer_gets_min` | A buy delivers at least the tokens asked for |
| `seller_gets_min` | A sell pays at least what was asked, never more than the real reserve |
| `fee_is_capped` | A trade pays at most 1% in fees |
| `claim_takes_only_fees` | A claim pays exactly the fees and leaves the reserve |
| `passes_bound_gate` | The mint a launch leaves passes Bound's strictest authority rules |

The Launch section of the app lets anyone state a coin. The server writes its `Certificate.lean`, Lean checks it, and the page shows each condition and the axioms the proof rests on: `propext` and `Quot.sound`.

`onchain/BoundLaunch.lean` is the program: Launch, Buy, Sell and Claim. A launch accepts only a plain SPL mint with no freeze authority, whose mint authority is the curve's PDA and whose supply is zero. It mints the whole supply once into the curve and revokes the mint authority in the same instruction. lean-svm compiles it to a 12,400-byte sBPF program.

`onchain/test` runs it in LiteSVM against the real SPL Token program:
- It refuses four bad launches.
- It runs random buys, sells and claims until the curve graduates.
- It checks that the curve then refuses every trade.

`onchain/CheckTrace.lean` replays every instruction through `Bound.Launch.step`. Last run: 124 instructions (94 ran, 30 refused), every one matching the model.

## The desk

| Module | What Lean does |
| --- | --- |
| `Bytes.lean` | Hex, little-endian integers, Solana compact-u16, base58 |
| `Mint.lean` | Decodes SPL and Token-2022 mint accounts, including extension tags |
| `Gate.lean` | Your mint authority, freeze authority and extension rules |
| `Curve.lean` | Decodes pump.fun bonding curves: progress, real SOL, curve liquidity, the most a buy can get |
| `Trade.lean` | Checks the live quote against spend, slippage, fee, liquidity and minimum output |
| `Tx.lean` | Parses legacy and v0 Solana transaction messages from bytes |
| `TxCheck.lean` | Reads the Jupiter transaction: only your wallet signs and pays, only known programs, one swap with the quoted amounts, wrapped SOL equal to your spend, bounded priority fee |

`lean/Main.lean` is the persistent Lean process the server talks to. `lean/Audit.lean` is the proof audit, shown in the Proofs section. The server keeps the approved transaction message for 30 seconds and rejects a signed transaction whose message differs. The wallet signs locally, and Bound never sees a private key.

## Trust boundaries

- **What the proofs cover.** A theorem proves what it states. The proofs cover Lean's definitions and the facts given to them. They do not prove that the RPC or DEX Screener report honestly, that a route stays liquid, or that a wallet extension behaves.
- **The swap transaction.** Lean checks the bytes of the transaction Jupiter assembles. It does not execute Jupiter's program, so the economic effect of the route is checked against the quote, not proven.
- **pump.fun curves.** Curve checks use whole-number arithmetic on the account Lean decodes, the same arithmetic the account follows.
- **The on-chain program.** The launchpad promises are proven about the model. That `BoundLaunch` follows the model is tested in LiteSVM, not proven. The program is not deployed to mainnet and custodies no funds. lean-svm is experimental and unaudited.
- **Graduation.** Graduation locks the curve. Moving its reserve into a pool is not built yet.
- **The feed.** It is DEX Screener's recent token profile sample, not every launch.

## Lean share

Measured on 2026-12-08 over handwritten source, counting non-blank lines and excluding dependencies and build output:

| Language | Files | Lines | Share |
| --- | --- | --- | --- |
| Lean 4 | `lean/**/*.lean`, `onchain/*.lean` | 1,620 | 42% |
| JavaScript / JSX | `server.js`, `src/*.js(x)`, scripts, config | 1,352 | 35% |
| CSS | `src/styles.css` | 429 | 11% |
| Rust | `onchain/test/src/main.rs` (LiteSVM test) | 407 | 11% |

Excluding styling, Lean is 48% of the code. Lean makes every decision Bound takes and holds every proof. JavaScript moves bytes between Solana, Jupiter, Lean and the browser.

## Next

1. Graduation: move the curve's reserve into a pool from the Lean program, with the split stated as a theorem.
2. Prove, not test, that `BoundLaunch` follows `Bound.Launch.step`, using lean-svm's certification.
3. Deploy to devnet, then let the desk buy BoundLaunch coins with a certificate shown beside the goal view.
