# LeanPad

LeanPad is a Solana desk and launchpad written in Lean 4, down to the web server and the pages it serves. Its Lean code keeps the project's first name, Bound: the `Bound` namespace, the `lean/Bound/` folder and the on-chain programs BoundLaunch and BoundPerp.

- **Desk.** Before a wallet signs a SOL-to-token buy, Lean reads the token's mint account and its bonding curve, and decodes the exact transaction Jupiter built. It checks all of them against the trader's rules.
- **Launchpads.** Lean reads the curve accounts of pump.fun, Raydium LaunchLab and Meteora DBC itself and judges every one of them with the same verdict, so one set of rules covers every launchpad.
- **Perps.** An LP pool takes the other side of every position. Lean proves the pool can always pay every open position its largest win, reads Pyth's prices from Solana itself and runs each trade through the same `step` the proofs are about. Holding a position costs a borrow fee that goes to the LPs.
- **Launchpad.** Every rule of a coin is a theorem. A creator states the numbers. Lean decides whether they are valid, writes the coin's certificate and proves twenty promises about it, from the first trade on the curve to the last trade in the pool it graduates into. The on-chain program is written in Lean too, compiled to Solana bytecode with [lean-svm](https://github.com/aeyakovenko/lean-svm).

## Run

Use Lean 4.36.0 with Lake, and `curl` on `PATH`. If `lean` is not on `PATH`, set `BOUND_LEAN` to the executable.

```powershell
cd lean; lake build; cd ..
lean/.lake/build/bin/bound
```

Then open http://127.0.0.1:4173/. `lake build` checks every proof and builds the server, a native Lean program. Run it from the repository root: it serves the wallet script and fonts from `static/` and shows the source files beside the proofs. `PORT`, `BOUND_RPC`, `BOUND_DEVNET_RPC` and `JUPITER_API_KEY` are optional.

The proof audit also runs on its own. It exits 1 if any proof rests on `sorry`, on a new axiom or on `native_decide`:

```powershell
cd lean; $env:LEAN_PATH = ".lake/build/lib/lean"; lean --run Audit.lean
```

The on-chain programs have their own check (Lean, Rust 1.97.1, lean-svm cloned into `onchain/vendor/lean-svm`, see `onchain/lakefile.toml`):

```powershell
sh onchain/check.sh
```

To deploy your own BoundPerp to devnet, build it with `onchain/check.sh`, then build and run the Lean deployer from the repository root:

```powershell
cd lean; lake build deploy; cd ..
lean/.lake/build/bin/deploy
```

It makes devnet-only keys in `onchain/.devnet-keys/`, which git ignores, or in `BOUND_DEVNET_KEYS` if you set it. If the deploy key has too little devnet SOL, it asks you to send about 1 SOL to it. It writes `onchain/devnet.json`, which the page reads.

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
| `borrow_is_capped` | Holding a position costs at most 0.1% of its notional at entry an hour, and the fee stays in the pool, for the LPs |
| `claim_takes_only_fees` | A claim pays exactly the fees and leaves the reserve |
| `passes_bound_gate` | The mint a launch leaves passes LeanPad's strictest authority rules |

The Launch section lets anyone state a coin. The server writes its `Certificate.lean`, Lean checks it, and the page shows each condition and the axioms the proof rests on: `propext`, `Classical.choice` and `Quot.sound`, Lean's standard three. For the default launch Lean also previews the pool: 162 buys of 0.5 SOL graduate it at 80.19 SOL, and migration opens the pool with 80.19 SOL against 212.6 M tokens at the curve's last price, burning 79.5 M.

`onchain/BoundLaunch.lean` is the program: Launch, Buy, Sell, Claim and Migrate. A launch checks all twelve `Valid` conditions and accepts only a plain SPL mint with no freeze authority, whose mint authority is the curve's PDA and whose supply is zero. It mints the curve supply and pool reserve once and revokes the mint authority in the same instruction. Migrate takes no signer, burns the surplus with a PDA-signed SPL `Burn`, and reads what the program holds from its own state, so tokens sent to its account change nothing. lean-svm compiles it to a 15,376-byte sBPF program.

`onchain/test` runs it in LiteSVM against the real SPL Token program:
- It refuses five bad launches.
- It runs random buys, sells and claims until the curve graduates.
- It checks that the curve then refuses every trade.
- A stranger migrates it. The test checks the pool against the model, the mint's supply against the burn, and that a second migration fails.
- It runs 160 more random steps in the pool.

`onchain/CheckTrace.lean` replays every instruction through `Bound.Launch.step` and writes the report the site shows. Last run: 286 instructions (226 ran, 60 refused, 162 after migration), every one matching the model. Compute: launch 4,935 CU, buy at most 3,121, sell at most 1,801, migrate 1,716.

## Every launchpad, one set of rules

DEX Screener reports no liquidity for a token still on a launchpad curve, so a liquidity rule alone would either block every new coin or let all of them through. LeanPad reads the curve itself:

| Launchpad | Where the curve is | How Lean bounds a buy |
| --- | --- | --- |
| pump.fun | `BondingCurve` at the mint's PDA, derived in Lean | Constant product: the exact output |
| Raydium LaunchLab | `PoolState` at the pair, with its `GlobalConfig` | Constant product exactly, fixed price by its spot price; linear curves are refused |
| Meteora DBC | `VirtualPool` at the pair, with its `PoolConfig` | The spot price from `sqrt_price`, which a buy only raises |

A curve counts only if the launchpad's program owns both accounts and the pool trades the mint it was found under. Its liquidity is the real SOL on it, valued in Lean at the live SOL price. The verdict is the same everywhere: the curve still trades, in SOL; Lean can price it; its liquidity meets your minimum; and the routed quote asks for no more than the curve can sell. `launchpad_pass_implies` states exactly that, and `unknown_never_allowed` proves Lean never allows a buy on a curve it cannot price. The Launchpads section runs this over every curve in the feed at once, with two batched account reads.

## Perps

`lean/Bound/Perp.lean` is a perpetual market with an LP pool on the other side of every position. A market states seven numbers: maximum leverage, maintenance margin, fee, win cap, oracle confidence band, oldest price and borrow fee. The default is 20x, 2.5%, 0.06%, 5x, 1%, 60 seconds and 0.01% an hour. `Valid` holds eleven conditions on them, among them that a position at full leverage opens above its maintenance margin.

When a position opens, the pool sets aside its largest possible win, the win cap times its collateral, and refuses the open if its free liquidity cannot cover that. `Promises` then holds for any list of deposits, withdrawals, opens, closes, liquidations and claims, in any order:

| Promise | What it says |
| --- | --- |
| `vault_always_covers` | The program holds every dollar of LP liquidity, trader collateral and fees it owes |
| `every_win_is_payable` | Every open position could be closed at its largest win at once, and the pool would pay them all |
| `leverage_capped` | No position is ever open above the market's leverage, and each one's win is reserved in full |
| `fresh_position_is_healthy` | A position just opened is never liquidatable at its entry price |
| `close_always_succeeds` | Any open position can be closed at any good oracle price; no one can trap it |
| `close_pays_value` | A close pays the position's value less the borrow fee and a capped fee, and never charges the trader |
| `wins_paid_in_full` | Below the cap, a win is paid in full; a loss never takes more than the collateral |
| `healthy_positions_are_safe` | Only a position below the maintenance margin can be liquidated |
| `liquidation_always_possible` | Anyone can liquidate a position below the margin, and it always succeeds |
| `liquidation_pays_like_close` | A liquidation pays the trader exactly what a close at that price would |
| `withdraw_keeps_reserve` | An LP withdrawal never touches liquidity reserved for open positions |
| `deposit_never_dilutes` | A deposit never mints shares worth more than it brings |
| `trades_need_good_oracle` | No position opens or closes at a price the oracle is unsure of |
| `fee_is_capped` | A trade pays at most 1% in fees |
| `claim_takes_only_fees` | A claim pays exactly the fees, and leaves the pool and every position as they were |

Prices come from Pyth's sponsored price accounts on Solana. Lean derives each account's address from its feed ID, reads it, checks that Pyth's receiver program owns it and that it carries that feed, and decodes the `PriceUpdateV2` itself. A trade needs a price that is fully verified, positive, younger than the market's limit and within its confidence band. `unverified_never_trades` proves that a partly verified or non-positive price never trades.

The Perps page (`/perps`) runs a ticket for SOL or BTC through `step` at the live Pyth price. It shows the five checks that decide an open (`openChecks_iff` proves they are exactly `step`'s), the liquidation price Lean finds by bisection on its own `liquidatable`, what the position is worth and what a close pays at prices around the entry, and the borrow fee and liquidation price after a day held. The market parameters get a certificate, as a launch does, that Lean checks before the page says the promises hold.

`onchain/BoundPerp.lean` is the program: InitMarket, Deposit, Withdraw, Open, Close, Liquidate and Claim. Collateral, liquidity and fees are one 6-decimal SPL token (USDC) in a vault owned by the market's PDA. InitMarket checks all eleven `Valid` conditions. Every trade reads a Pyth `PriceUpdateV2` account and the clock. The program checks that Pyth's receiver program owns the account, that its discriminator is `sha256("account:PriceUpdateV2")` and that it carries the market's feed, then turns it into the same oracle `PythPrice.oracle` gives. A position is its own account and records when it opened, so a close or liquidation takes the borrow fee for the time held. A close pays its owner; a liquidation pays the owner's token account exactly what a close would, and the liquidator keeps only the position account's rent. lean-svm compiles it to a 21,784-byte sBPF program.

`onchain/test/src/bin/perp.rs` runs it in LiteSVM against the real SPL Token program:
- It refuses seven bad markets, among them one with a borrow fee over 0.1% an hour.
- It runs 603 random steps on a market at that highest borrow fee, while the price wanders and jumps, and sometimes goes stale, too uncertain or only partly verified. Eleven times the clock jumps up to three days ahead, so positions owe a borrow fee that matters. The steps include 29 deposits, 19 withdrawals, 93 opens, 62 closes, 23 liquidations and 21 fee claims.
- After every step it checks that the market's record of its vault equals the vault token account and that every win stays payable.
- It refuses a stranger closing someone's position, a liquidation paying anyone but the owner, an LP withdrawing more than their shares, a price account Pyth does not own, and another feed's price.

`onchain/CheckPerpTrace.lean` replays every instruction. Lean decodes the raw bytes of the price account each one read, runs `Bound.Perp.step`, and requires the same success and the same market afterwards, position by position. Last run: 603 instructions (247 ran, 356 refused, 23 on an oracle price Lean rejects, 23 liquidations), every one matching the model, with $16,212.87 of borrow fees left in the pool. Most refusals are liquidations a keeper tried on healthy positions. A trace tampered by one micro-dollar of pool, one flipped result, one changed price byte or a position's open time moved an hour fails at that line. Compute: open at most 2,500 CU, close 3,321, liquidate 3,653.

### On devnet

BoundPerp is deployed on Solana devnet as [`6LSKbu3hrC8unQ9UkmZmAAkkc3BeFeeKHv6mwYwpKGvG`](https://explorer.solana.com/address/6LSKbu3hrC8unQ9UkmZmAAkkc3BeFeeKHv6mwYwpKGvG?cluster=devnet), with one SOL market, [`B8Yy88pPu4J5fWuPcrBzhGdyDyS1nbapCCE3KyYzSFu9`](https://explorer.solana.com/address/B8Yy88pPu4J5fWuPcrBzhGdyDyS1nbapCCE3KyYzSFu9?cluster=devnet). It uses Circle's devnet USDC, Pyth's sponsored SOL price account on devnet, and the page's default rules. `onchain/devnet.json` records every address. `lean/Deploy.lean` deploys it through the upgradeable loader, checks that the bytes on devnet are `build/bound_perp.so`, and reads the market back. It is all Lean: the keys, the transactions and the signatures, with SHA-512 and Ed25519 in `lean/Bound/Sign.lean`, checked against the RFC 8032 test vectors on every build. Lean also checks that the market's rules are `Valid` before it sends anything. It runs again safely: it never deploys twice or makes a second market. Devnet tokens have no value, and the upgrade authority is a devnet-only key.

The Perps page has a Live on devnet section. On every load, Lean reads these from devnet and decodes the bytes itself:
- the program and its ProgramData
- the market
- every position in the market
- the vault
- the Pyth price

Then it checks seven things:
- the program's sha256 equals the local build
- the market's rules are `Valid`
- the live state meets `Inv`: the vault equals pool plus fees plus collateral, the reserves fit in the pool, and every position is within its leverage and reserve
- its own sums match the market's tallies
- the vault token account holds what the market records

With a wallet connected, you can deposit into the pool, open a long or short, close a position or withdraw your shares. Each action first passes `step` in Lean, with the same checks the ticket shows. Lean then compiles the transaction byte by byte: a system `CreateAccountWithSeed` for a new position or LP account, so your wallet is the only signer, followed by the BoundPerp instruction. The wallet signs exactly those bytes. The server refuses any other bytes and sends the signed transaction to devnet. Simulated on devnet, an open passed every account and oracle check, and BoundPerp refused it with `0x5` because the pool was empty, which is `openChecks`' last check. You need devnet USDC from [faucet.circle.com](https://faucet.circle.com) and a little devnet SOL. The pool starts empty, so deposit before you open.

## The desk

| Module | What Lean does |
| --- | --- |
| `Bytes.lean` | Hex, little-endian integers, Solana compact-u16, base58 |
| `Crypto.lean` | SHA-256, base64 and program-derived addresses, proved off the ed25519 curve |
| `Mint.lean` | Decodes SPL and Token-2022 mint accounts, including extension tags |
| `Gate.lean` | Your mint authority, freeze authority and extension rules |
| `Curve.lean` | Decodes pump.fun bonding curves: progress, real SOL, curve liquidity, the most a buy can get |
| `Launchpads.lean` | Reads pump.fun, LaunchLab and Meteora DBC curves into one `CurveReading` and judges them with one verdict |
| `Trade.lean` | Checks the live quote against spend, slippage, fee, liquidity and minimum output |
| `Tx.lean` | Parses legacy and v0 Solana transaction messages from bytes |
| `TxCheck.lean` | Reads the Jupiter transaction: only your wallet signs and pays, only known programs, one swap with the quoted amounts, wrapped SOL equal to your spend, bounded priority fee |
| `Html.lean` | Escapes every outside string on every page, with a proof that escaped text cannot open a tag or end an attribute |
| `Web/Net.lean` | Solana RPC, DEX Screener and Jupiter over `curl`, with a short cache |
| `Web/Desk.lean` | Token facts, the verdict under your rules, every curve in the feed, guarded buys, the launch check |
| `Perp.lean` | The perp market, its sixteen promises and Pyth's price accounts |
| `Web/Pages.lean` | Every page, rendered as HTML |
| `Web/Api.lean` | The public JSON API under `/v1` |
| `Web/Perps.lean` | The perps page: oracles, the ticket and the market certificate |
| `Serve.lean` | The server: routes, the rules cookie, static files |

The server uses Lean's own `Std.Http`. The pages need no script: search, sorting, the source tabs, the proofs and the rules dialog are all links, forms and CSS, and your rules live in a cookie. The one script, `static/wallet.js`, finds a wallet through the Wallet Standard and has it sign the transaction Lean approved. The server keeps the approved transaction message for 30 seconds and rejects a signed transaction whose message differs. The wallet signs locally, and LeanPad never sees a private key.

## API

Read-only JSON under `/v1`, answered by the same Lean code as the pages. Every request is a GET, with no key and no account, and any site may call it.

| Endpoint | Returns |
| --- | --- |
| `/v1` | The Lean version, the theorem count and every endpoint |
| `/v1/token/:mint` | One mint: its authorities, its market and its launchpad curve, judged under your rules |
| `/v1/feed` | The newest Solana tokens LeanPad watches |
| `/v1/launchpads` | Every pump.fun, LaunchLab and Meteora curve in the feed, read and judged by Lean |
| `/v1/launch` | A launch's numbers checked, with a certificate the Lean kernel checked for them |
| `/v1/proofs` | Every theorem and the axioms it rests on |
| `/v1/onchain` | The launch program's LiteSVM test report |

`token` and `launchpads` take `blockMint`, `blockFreeze` and `blockUnassessed` (1 or 0) and `minLiquidity` in USD; the defaults are 1, 1, 1 and 10000. `launch` takes the same fields as the launch form. Lean checks one certificate at a time, so a second `launch` request during a check gets an error asking to retry.

```
curl http://127.0.0.1:4173/v1/token/EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v?blockFreeze=0
```

## Trust boundaries

- **What the proofs cover.** A theorem proves what it states. The proofs cover Lean's definitions and the facts given to them. They do not prove that the RPC or DEX Screener report honestly, that a route stays liquid, or that a wallet extension behaves.
- **The swap transaction.** Lean checks the bytes of the transaction Jupiter assembles. It does not execute Jupiter's program, so the economic effect of the route is checked against the quote, not proven.
- **Launchpad curves.** Lean decodes the account layouts each launchpad publishes, checked against live mainnet accounts. It does not run a launchpad's program. A spot-price bound is an upper bound, not the exact output, and fees only lower the real output further.
- **The on-chain programs.** The launchpad and perp promises are proven about the models. That `BoundLaunch` and `BoundPerp` follow them is tested in LiteSVM and replayed by Lean, not proven. BoundPerp runs on devnet only, where tokens have no value; neither program is on mainnet. lean-svm is experimental and unaudited.
- **The pool.** The pool is LeanPad's own constant-product pool inside the same program, not an external AMM. Its liquidity is locked because the program has no instruction that withdraws it.
- **Perps.** The ticket's positions are paper, run through the model in `Perp.lean`. Live on devnet trades the deployed program; Lean checks each action at the price it reads, and the program checks again at the price when the transaction lands. The LiteSVM test's Pyth account is written by the test in Pyth's layout; it is not a signed Pyth update. Positions pay a borrow fee to the pool but no funding rate between longs and shorts, and they open and close at the oracle price with no price impact. Pyth sponsors no ETH account at the standard address, so the markets are SOL and BTC.
- **The feed.** It is DEX Screener's recent profiles and boosts, not every launch.

## Lean share

Measured on 2026-12-09, after the stylesheet moved to Lean, over handwritten source, counting non-blank lines and excluding dependencies and build output:

| Language | Files | Lines | Share |
| --- | --- | --- | --- |
| Lean 4 | `lean/**/*.lean`, `onchain/*.lean` | 6,387 | 84% |
| Rust | `onchain/test/src/` (the two LiteSVM tests) | 1,105 | 15% |
| JavaScript | `static/wallet.js` | 108 | 1% |
| Shell | `onchain/check.sh` | 15 | 0.2% |

By bytes, as GitHub counts, Lean is 88%. The stylesheet is Lean data in `lean/Bound/Web/Style.lean`, which the server renders to CSS. Lean checks on every build that every CSS variable a rule uses is defined. The Rust that remains drives LiteSVM, which runs the programs against the real SPL Token program. The devnet deployer and the transactions the page builds for your wallet are Lean. The server, the pages and every decision are Lean; JavaScript only connects the wallet.

## Next

1. Prove, not test, that `BoundLaunch` follows `Bound.Launch.step`, using lean-svm's certification.
2. Deploy to devnet, then let the desk buy BoundLaunch coins with a certificate shown beside the goal view.
3. Run a keeper that liquidates devnet positions below the margin, and show its record on the perps page.
