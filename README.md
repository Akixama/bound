# Bound

Bound is a Solana desk and launchpad written mostly in Lean 4.

- **Desk.** Before a wallet signs a SOL-to-token buy, Lean reads the token's mint account and its bonding curve, and decodes the exact transaction Jupiter built. It checks all of them against the trader's rules.
- **Launchpad.** Every rule of a coin is a theorem. A creator states the numbers. Lean decides whether they are valid, writes the coin's certificate and proves twenty promises about it, from the first trade on the curve to the last trade in the pool it graduates into. The on-chain program is written in Lean too, compiled to Solana bytecode with [lean-svm](https://github.com/aeyakovenko/lean-svm).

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
    poolReserve := 279900000000000, feeBps := 100, graduationSol := 80000000000 }

theorem stated : launch.Valid := by decide
theorem proven : Promises launch := bound launch stated
```

A coin has two phases. On the curve it trades against virtual reserves until the real SOL reaches the graduation target. Then the curve locks until anyone sends `migrate`. The real SOL becomes the pool's SOL reserve, the pool keeps exactly the tokens that price it at the curve's last price, and every other token the program holds is burned. The pool is constant-product on real reserves and has no withdraw instruction, so its liquidity stays locked.

`Valid` holds twelve conditions, including a fee of at most 1%, a graduation target the curve can reach, and a pool reserve large enough that migration can never fail. `Promises` holds for any list of buys, sells, claims and migrations, in any order:

| Promise | What it says |
| --- | --- |
| `vault_always_covers` | The program holds every lamport of reserve and fees it owes |
| `supply_is_conserved` | Every token minted is held by the program, held by a trader or burned |
| `curve_sells_at_most_its_supply` | The curve never sells more than its supply |
| `never_below_open` | On the curve, the coin never trades below its opening price |
| `trades_never_lower_k` | No buy and no sell, on the curve or in the pool, lowers the product of the reserves |
| `never_runs_dry` | The token reserve never runs out |
| `locked_until_migration` | A graduated curve takes no buy and no sell until it migrates |
| `graduation_is_final` | Once graduated, always graduated |
| `migration_always_succeeds` | Once the curve graduates, anyone can migrate it, and it succeeds |
| `migration_keeps_every_lamport` | Every lamport of the curve goes into the pool, and none leaves |
| `pool_opens_at_curve_price` | The pool opens at no lower a price than the curve's last |
| `migration_burns_the_rest` | The pool holds exactly its reserve and every other token is burned, none sold |
| `migration_is_final` | Migration happens once, and the pool is final |
| `pool_never_drains` | The pool's reserves never reach zero |
| `liquidity_is_locked` | Only trades move the pool's reserves; claims take only fees |
| `buyer_gets_min` | A buy delivers at least the tokens asked for |
| `seller_gets_min` | A sell pays at least what was asked, never more than the real reserve |
| `fee_is_capped` | A trade pays at most 1% in fees |
| `claim_takes_only_fees` | A claim pays exactly the fees and leaves the reserve |
| `passes_bound_gate` | The mint a launch leaves passes Bound's strictest authority rules |

The Launch section of the app lets anyone state a coin. The server writes its `Certificate.lean`, Lean checks it, and the page shows each condition and the axioms the proof rests on: `propext`, `Classical.choice` and `Quot.sound`, Lean's standard three. For the default launch Lean also previews the pool: 162 buys of 0.5 SOL graduate it at 80.19 SOL, and migration opens the pool with 80.19 SOL against 212.6 M tokens at the curve's last price, burning 79.5 M.

`onchain/BoundLaunch.lean` is the program: Launch, Buy, Sell, Claim and Migrate. A launch checks all twelve `Valid` conditions and accepts only a plain SPL mint with no freeze authority, whose mint authority is the curve's PDA and whose supply is zero. It mints the curve supply and pool reserve once and revokes the mint authority in the same instruction. Migrate takes no signer, burns the surplus with a PDA-signed SPL `Burn`, and reads what the program holds from its own state, so tokens sent to its account change nothing. lean-svm compiles it to a 15,376-byte sBPF program.

`onchain/test` runs it in LiteSVM against the real SPL Token program:
- It refuses five bad launches.
- It runs random buys, sells and claims until the curve graduates.
- It checks that the curve then refuses every trade.
- A stranger migrates it. The test checks the pool against the model, the mint's supply against the burn, and that a second migration fails.
- It runs 160 more random steps in the pool.

`onchain/CheckTrace.lean` replays every instruction through `Bound.Launch.step`. Last run: 286 instructions (226 ran, 60 refused, 162 after migration), every one matching the model. Compute: launch 4,935 CU, buy at most 3,121, sell at most 1,801, migrate 1,716.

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
- **The pool.** The pool is Bound's own constant-product pool inside the same program, not an external AMM. Its liquidity is locked because the program has no instruction that withdraws it.
- **The feed.** It is DEX Screener's recent token profile sample, not every launch.

## Lean share

Measured on 2026-12-08 over handwritten source, counting non-blank lines and excluding dependencies and build output:

| Language | Files | Lines | Share |
| --- | --- | --- | --- |
| Lean 4 | `lean/**/*.lean`, `onchain/*.lean` | 1,899 | 45% |
| JavaScript / JSX | `server.js`, `src/*.js(x)`, scripts, Vite config | 1,397 | 33% |
| Rust | `onchain/test/src/main.rs` (LiteSVM test) | 522 | 12% |
| CSS | `src/styles.css` | 429 | 10% |

Excluding styling, Lean is 50% of the code. Lean makes every decision Bound takes and holds every proof. JavaScript moves bytes between Solana, Jupiter, Lean and the browser.

## Next

1. Prove, not test, that `BoundLaunch` follows `Bound.Launch.step`, using lean-svm's certification.
2. Deploy to devnet, then let the desk buy BoundLaunch coins with a certificate shown beside the goal view.
