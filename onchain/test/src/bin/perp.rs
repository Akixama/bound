//! BoundPerp in LiteSVM, against the real SPL Token program, a Pyth `PriceUpdateV2` account and the clock.
//!
//! 1. Markets that break a rule are refused: maintenance too high for the leverage, a fee over 1%, no
//!    price age limit, a borrow fee over 0.1% an hour, a collateral mint without 6 decimals, a vault
//!    someone else controls.
//! 2. Random deposits, withdrawals, opens, closes, liquidations and fee claims run while the oracle
//!    price wanders and jumps, and sometimes goes stale, too uncertain or only partly verified. Now and
//!    then the clock jumps hours ahead, so positions owe a borrow fee that matters.
//!    Every instruction, the oracle account's raw bytes and the market afterwards go to
//!    `build/perp_trace.txt`, so Lean can replay them through `Bound.Perp.step` (`CheckPerpTrace.lean`).
//! 3. Attacks that must fail: a stranger closing someone's position, an LP withdrawing more than their
//!    shares, a liquidation paying someone else, a price account Pyth does not own, another feed.
//!
//! The market's own record of its vault must equal the vault token account after every step.

use {
    litesvm::LiteSVM,
    solana_account::Account,
    solana_address::{address, Address},
    solana_clock::Clock,
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
    std::{fmt::Write as _, path::PathBuf},
};

const SPL_TOKEN_ID: Address = address!("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const PYTH_RECEIVER: Address = address!("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ");
const PYTH_DISC: [u8; 8] = [0x22, 0xf1, 0x23, 0x63, 0x9d, 0x7e, 0xf4, 0xcd];
const SOL_FEED: &str = "ef0d8b6fda2ceba41da15d4095d1da392a0d2f8ed0c6c7bc0f4cfac8c280b56d";
const MARKET_SIZE: usize = 280;
const POSITION_SIZE: usize = 112;
const LP_SIZE: usize = 80;
const USDC: u64 = 1_000_000;

// The perps page's default market, 20x, 2.5% maintenance, 0.06% fee, 5x win cap, 1% band, 60 s, with the
// highest borrow fee, 0.1% an hour, so that holding a position costs something worth checking
const MAX_LEV: u64 = 20;
const MAINT: u64 = 250;
const FEE: u64 = 6;
const PROFIT: u64 = 5;
const BAND: u64 = 100;
const MAX_AGE: u64 = 60;
const BORROW: u64 = 10;

fn build_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..").join("build")
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

fn u64_at(d: &[u8], off: usize) -> u64 {
    u64::from_le_bytes(d[off..off + 8].try_into().unwrap())
}

fn send(svm: &mut LiteSVM, payer: &Keypair, signers: &[&Keypair], ix: Instruction) -> Result<u64, String> {
    svm.expire_blockhash();
    let msg = Message::new(&[ix], Some(&payer.pubkey()));
    let mut all: Vec<&Keypair> = vec![payer];
    for s in signers {
        if s.pubkey() != payer.pubkey() {
            all.push(s);
        }
    }
    let tx = Transaction::new(&all, msg, svm.latest_blockhash());
    svm.send_transaction(tx).map(|m| m.compute_units_consumed).map_err(|e| format!("{:?}", e.err))
}

fn create_mint(svm: &mut LiteSVM, payer: &Keypair, decimals: u8) -> Address {
    let mint = Address::new_unique();
    svm.set_account(mint, Account { lamports: 10_000_000, data: vec![0u8; 82], owner: SPL_TOKEN_ID, ..Default::default() })
        .unwrap();
    let mut data = vec![20u8, decimals];
    data.extend_from_slice(payer.pubkey().as_ref());
    data.push(0);
    let ix = Instruction { program_id: SPL_TOKEN_ID, accounts: vec![AccountMeta::new(mint, false)], data };
    send(svm, payer, &[], ix).expect("InitializeMint2");
    mint
}

fn create_token_account(svm: &mut LiteSVM, payer: &Keypair, mint: Address, owner: Address) -> Address {
    let acc = Address::new_unique();
    svm.set_account(acc, Account { lamports: 10_000_000, data: vec![0u8; 165], owner: SPL_TOKEN_ID, ..Default::default() })
        .unwrap();
    let mut data = vec![18u8];
    data.extend_from_slice(owner.as_ref());
    let ix = Instruction {
        program_id: SPL_TOKEN_ID,
        accounts: vec![AccountMeta::new(acc, false), AccountMeta::new_readonly(mint, false)],
        data,
    };
    send(svm, payer, &[], ix).expect("InitializeAccount3");
    acc
}

fn mint_to(svm: &mut LiteSVM, payer: &Keypair, mint: Address, dest: Address, amount: u64) {
    let mut data = vec![7u8];
    data.extend_from_slice(&amount.to_le_bytes());
    let ix = Instruction {
        program_id: SPL_TOKEN_ID,
        accounts: vec![AccountMeta::new(mint, false), AccountMeta::new(dest, false), AccountMeta::new_readonly(payer.pubkey(), true)],
        data,
    };
    send(svm, payer, &[], ix).expect("MintTo");
}

fn token_balance(svm: &LiteSVM, acc: &Address) -> u64 {
    u64_at(&svm.get_account(acc).unwrap().data, 64)
}

fn new_account(svm: &mut LiteSVM, owner: Address, size: usize) -> Address {
    let a = Address::new_unique();
    svm.set_account(a, Account { lamports: 2_000_000, data: vec![0u8; size], owner, ..Default::default() }).unwrap();
    a
}

/// A Pyth `PriceUpdateV2` account: discriminator, write authority, verification level, the price message.
#[derive(Clone, Copy)]
struct Pyth {
    full: bool,
    price: i64,
    conf: u64,
    expo: i32,
    publish: i64,
}

fn pyth_bytes(p: &Pyth, feed: &[u8]) -> Vec<u8> {
    let mut d = Vec::with_capacity(134);
    d.extend_from_slice(&PYTH_DISC);
    d.extend_from_slice(&[7u8; 32]);
    if p.full {
        d.push(1);
    } else {
        d.push(0);
        d.push(5);
    }
    d.extend_from_slice(feed);
    d.extend_from_slice(&p.price.to_le_bytes());
    d.extend_from_slice(&p.conf.to_le_bytes());
    d.extend_from_slice(&p.expo.to_le_bytes());
    d.extend_from_slice(&p.publish.to_le_bytes());
    d.extend_from_slice(&(p.publish - 1).to_le_bytes());
    d.extend_from_slice(&p.price.to_le_bytes());
    d.extend_from_slice(&p.conf.to_le_bytes());
    d.resize(134, 0);
    d
}

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 33
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// The market account's numbers.
struct MarketState {
    vault: u64,
    pool: u64,
    shares: u64,
    fees: u64,
    collateral: u64,
    reserved: u64,
    open: u64,
}

fn read_market(svm: &LiteSVM, market: &Address) -> MarketState {
    let d = svm.get_account(market).unwrap().data;
    MarketState {
        vault: u64_at(&d, 216),
        pool: u64_at(&d, 224),
        shares: u64_at(&d, 232),
        fees: u64_at(&d, 240),
        collateral: u64_at(&d, 248),
        reserved: u64_at(&d, 256),
        open: u64_at(&d, 264),
    }
}

/// long, size, entry, collateral, reserve, opened at
fn read_position(svm: &LiteSVM, pos: &Address) -> (u8, u64, u64, u64, u64, u64) {
    let d = svm.get_account(pos).unwrap().data;
    assert_eq!(d[0], 1, "an open position is initialized");
    (d[1], u64_at(&d, 72), u64_at(&d, 80), u64_at(&d, 88), u64_at(&d, 96), u64_at(&d, 104))
}

struct Env {
    svm: LiteSVM,
    program: Address,
    mint: Address,
    market: Address,
    pda: Address,
    vault: Address,
    pyth: Address,
    feed: Vec<u8>,
    now: i64,
}

impl Env {
    fn set_clock(&mut self) {
        let mut c: Clock = self.svm.get_sysvar();
        c.unix_timestamp = self.now;
        self.svm.set_sysvar(&c);
    }
    fn set_oracle(&mut self, p: &Pyth) -> String {
        let data = pyth_bytes(p, &self.feed);
        self.svm
            .set_account(self.pyth, Account { lamports: 2_000_000, data: data.clone(), owner: PYTH_RECEIVER, ..Default::default() })
            .unwrap();
        format!("{} {}", hex(&data), self.now)
    }
    fn init_ix(&self, authority: &Address, market: Address, pda: Address, bump: u8, mint: Address, vault: Address, params: [u64; 7]) -> Instruction {
        let mut data = vec![0u8, bump];
        data.extend_from_slice(&self.feed);
        for v in params {
            data.extend_from_slice(&v.to_le_bytes());
        }
        Instruction {
            program_id: self.program,
            accounts: vec![
                AccountMeta::new(*authority, true),
                AccountMeta::new(market, false),
                AccountMeta::new_readonly(pda, false),
                AccountMeta::new_readonly(mint, false),
                AccountMeta::new_readonly(vault, false),
                AccountMeta::new_readonly(SPL_TOKEN_ID, false),
            ],
            data,
        }
    }
    fn deposit_ix(&self, lp: &Address, lp_acc: Address, tokens: Address, amount: u64) -> Instruction {
        let mut data = vec![1u8];
        data.extend_from_slice(&amount.to_le_bytes());
        Instruction {
            program_id: self.program,
            accounts: vec![
                AccountMeta::new(*lp, true),
                AccountMeta::new(self.market, false),
                AccountMeta::new(lp_acc, false),
                AccountMeta::new(tokens, false),
                AccountMeta::new(self.vault, false),
                AccountMeta::new_readonly(self.mint, false),
                AccountMeta::new_readonly(SPL_TOKEN_ID, false),
            ],
            data,
        }
    }
    fn withdraw_ix(&self, lp: &Address, lp_acc: Address, tokens: Address, shares: u64) -> Instruction {
        let mut data = vec![2u8];
        data.extend_from_slice(&shares.to_le_bytes());
        Instruction {
            program_id: self.program,
            accounts: vec![
                AccountMeta::new(*lp, true),
                AccountMeta::new(self.market, false),
                AccountMeta::new(lp_acc, false),
                AccountMeta::new(tokens, false),
                AccountMeta::new(self.vault, false),
                AccountMeta::new_readonly(self.pda, false),
                AccountMeta::new_readonly(self.mint, false),
                AccountMeta::new_readonly(SPL_TOKEN_ID, false),
            ],
            data,
        }
    }
    fn open_ix(&self, trader: &Address, position: Address, tokens: Address, long: bool, size: u64, collateral: u64, pyth: Address) -> Instruction {
        let mut data = vec![3u8, long as u8];
        data.extend_from_slice(&size.to_le_bytes());
        data.extend_from_slice(&collateral.to_le_bytes());
        Instruction {
            program_id: self.program,
            accounts: vec![
                AccountMeta::new(*trader, true),
                AccountMeta::new(self.market, false),
                AccountMeta::new(position, false),
                AccountMeta::new(tokens, false),
                AccountMeta::new(self.vault, false),
                AccountMeta::new_readonly(self.mint, false),
                AccountMeta::new_readonly(SPL_TOKEN_ID, false),
                AccountMeta::new_readonly(pyth, false),
            ],
            data,
        }
    }
    fn settle_ix(&self, tag: u8, signer: &Address, position: Address, tokens: Address, pyth: Address) -> Instruction {
        Instruction {
            program_id: self.program,
            accounts: vec![
                AccountMeta::new(*signer, true),
                AccountMeta::new(self.market, false),
                AccountMeta::new(position, false),
                AccountMeta::new(tokens, false),
                AccountMeta::new(self.vault, false),
                AccountMeta::new_readonly(self.pda, false),
                AccountMeta::new_readonly(self.mint, false),
                AccountMeta::new_readonly(SPL_TOKEN_ID, false),
                AccountMeta::new_readonly(pyth, false),
            ],
            data: vec![tag],
        }
    }
    fn claim_ix(&self, authority: &Address, dest: Address) -> Instruction {
        Instruction {
            program_id: self.program,
            accounts: vec![
                AccountMeta::new(*authority, true),
                AccountMeta::new(self.market, false),
                AccountMeta::new(dest, false),
                AccountMeta::new(self.vault, false),
                AccountMeta::new_readonly(self.pda, false),
                AccountMeta::new_readonly(self.mint, false),
                AccountMeta::new_readonly(SPL_TOKEN_ID, false),
            ],
            data: vec![6u8],
        }
    }
}

fn main() {
    let so = std::fs::read(build_dir().join("bound_perp.so")).expect("build/bound_perp.so: build it first");
    let mut svm = LiteSVM::new();
    let program = Address::new_unique();
    svm.add_program(program, &so).expect("load bound_perp.so");
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 1_000_000_000_000).unwrap();
    let mint = create_mint(&mut svm, &payer, 6);
    let pyth = Address::new_unique();
    let mut env = Env {
        svm,
        program,
        mint,
        market: Address::default(),
        pda: Address::default(),
        vault: Address::default(),
        pyth,
        feed: unhex(SOL_FEED),
        now: 1_765_000_000,
    };
    env.set_clock();
    let mut passed = 0;
    let params = [MAX_LEV, MAINT, FEE, PROFIT, BAND, MAX_AGE, BORROW];

    // 1. Markets that break a rule are refused
    let mut refused_markets = 0;
    let bad: Vec<(&str, [u64; 7], bool, bool)> = vec![
        ("maintenance × leverage reaches 100%", [20, 500, FEE, PROFIT, BAND, MAX_AGE, BORROW], false, false),
        ("a fee over 1%", [MAX_LEV, MAINT, 150, PROFIT, BAND, MAX_AGE, BORROW], false, false),
        ("no oldest price", [MAX_LEV, MAINT, FEE, PROFIT, BAND, 0, BORROW], false, false),
        ("a win cap over 100x", [MAX_LEV, MAINT, FEE, 101, BAND, MAX_AGE, BORROW], false, false),
        ("a borrow fee over 0.1% an hour", [MAX_LEV, MAINT, FEE, PROFIT, BAND, MAX_AGE, 11], false, false),
        ("a collateral mint without 6 decimals", params, true, false),
        ("a vault the market's PDA does not own", params, false, true),
    ];
    for (what, p, nine, foreign) in bad {
        let market = new_account(&mut env.svm, program, MARKET_SIZE);
        let (pda, bump) = Address::find_program_address(&[b"bprp", market.as_ref()], &program);
        let m = if nine { create_mint(&mut env.svm, &payer, 9) } else { mint };
        let owner = if foreign { payer.pubkey() } else { pda };
        let vault = create_token_account(&mut env.svm, &payer, m, owner);
        let ix = env.init_ix(&payer.pubkey(), market, pda, bump, m, vault, p);
        assert!(send(&mut env.svm, &payer, &[], ix).is_err(), "{what} must be refused");
        refused_markets += 1;
    }
    passed += 1;

    // The market
    let authority = Keypair::new();
    env.svm.airdrop(&authority.pubkey(), 1_000_000_000).unwrap();
    env.market = new_account(&mut env.svm, program, MARKET_SIZE);
    let (pda, bump) = Address::find_program_address(&[b"bprp", env.market.as_ref()], &program);
    env.pda = pda;
    env.vault = create_token_account(&mut env.svm, &payer, mint, pda);
    let ix = env.init_ix(&authority.pubkey(), env.market, pda, bump, mint, env.vault, params);
    let cu_init = send(&mut env.svm, &payer, &[&authority], ix).expect("init market");
    let ix = env.init_ix(&authority.pubkey(), env.market, pda, bump, mint, env.vault, params);
    assert!(send(&mut env.svm, &payer, &[&authority], ix).is_err(), "a market initializes once");
    let authority_tokens = create_token_account(&mut env.svm, &payer, mint, authority.pubkey());
    passed += 1;

    let lps: Vec<Keypair> = (0..3).map(|_| Keypair::new()).collect();
    let traders: Vec<Keypair> = (0..4).map(|_| Keypair::new()).collect();
    let keeper = Keypair::new();
    let mut lp_tokens = Vec::new();
    let mut lp_accs = Vec::new();
    for k in &lps {
        env.svm.airdrop(&k.pubkey(), 1_000_000_000).unwrap();
        let t = create_token_account(&mut env.svm, &payer, mint, k.pubkey());
        mint_to(&mut env.svm, &payer, mint, t, 5_000_000 * USDC);
        lp_tokens.push(t);
        lp_accs.push(new_account(&mut env.svm, program, LP_SIZE));
    }
    let mut trader_tokens = Vec::new();
    for k in &traders {
        env.svm.airdrop(&k.pubkey(), 10_000_000_000).unwrap();
        let t = create_token_account(&mut env.svm, &payer, mint, k.pubkey());
        mint_to(&mut env.svm, &payer, mint, t, 1_000_000 * USDC);
        trader_tokens.push(t);
    }
    env.svm.airdrop(&keeper.pubkey(), 1_000_000_000).unwrap();

    // 2. Random trading, every step recorded for Lean
    let mut trace = String::new();
    writeln!(trace, "market {MAX_LEV} {MAINT} {FEE} {PROFIT} {BAND} {MAX_AGE} {BORROW} {SOL_FEED}").unwrap();
    let mut rng = Lcg(0xB0D_9E2F);
    let mut oracle = Pyth { full: true, price: 6_000_000_000, conf: 1_500_000, expo: -8, publish: env.now - 3 };
    let mut book: Vec<(Address, usize)> = Vec::new();
    let mut c = [0u64; 7]; // deposits, withdrawals, opens, closes, liquidations, claims, refused
    let mut oracle_refusals = 0;
    let mut cu = [0u64; 6]; // deposit, withdraw, open, close, liquidate, claim (most used)
    let mut most_open = 0;
    let mut hours_jumped = 0;
    let mut lowest_price = i64::MAX;
    let mut highest_price = 0;
    let mut step = 0;

    macro_rules! record {
        ($label:expr, $orc:expr, $result:expr, $kind:expr, $on_ok:block) => {{
            step += 1;
            let result: Result<u64, String> = $result;
            if let Ok(units) = result {
                cu[$kind] = cu[$kind].max(units);
                c[$kind] += 1;
                $on_ok
            } else {
                c[6] += 1;
            }
            let m = read_market(&env.svm, &env.market);
            assert_eq!(m.vault, token_balance(&env.svm, &env.vault), "step {step}: the market's vault record differs from the vault");
            let mut line = format!("{} {} {} {}", m.vault, m.pool, m.shares, m.fees);
            let (mut coll, mut res) = (0u64, 0u64);
            for (pos, _) in &book {
                let (l, s, e, col, r, at) = read_position(&env.svm, pos);
                coll += col;
                res += r;
                write!(line, " ; {l} {s} {e} {col} {r} {at}").unwrap();
            }
            assert_eq!((m.collateral, m.reserved, m.open), (coll, res, book.len() as u64), "step {step}: the market's totals differ from its positions");
            assert!(m.reserved <= m.pool, "step {step}: every win must stay payable");
            most_open = most_open.max(book.len());
            writeln!(trace, "{} | {} | {} | {}", $label, $orc, if result.is_ok() { "ok" } else { "fail" }, line).unwrap();
        }};
    }

    while step < 600 {
        // The clock moves; the price wanders, sometimes jumps
        env.now += 2 + rng.below(9) as i64;
        if rng.below(100) < 4 {
            // Hours pass: open positions owe a real borrow fee
            env.now += 3600 * (1 + rng.below(72)) as i64;
            hours_jumped += 1;
        }
        let jump = rng.below(100) < 7;
        let pct = if jump { 6 + rng.below(10) as i64 } else { rng.below(4) as i64 };
        let down = rng.below(2) == 0;
        let moved = oracle.price * (100 + if down { -pct } else { pct }) / 100;
        oracle.price = moved.clamp(1_500_000_000, 25_000_000_000);
        lowest_price = lowest_price.min(oracle.price);
        highest_price = highest_price.max(oracle.price);
        oracle.conf = oracle.price as u64 / 4000 + rng.below(1_000_000);
        oracle.publish = env.now - rng.below(20) as i64;
        oracle.full = true;
        env.set_clock();
        let mut orc = env.set_oracle(&oracle);

        // Now and then the oracle misbehaves: stale, too uncertain or only partly verified
        let anomaly = rng.below(100) < 8;
        if anomaly {
            let mut bad = oracle;
            match rng.below(3) {
                0 => bad.publish = env.now - 61 - rng.below(500) as i64,
                1 => bad.conf = bad.price as u64 / 50,
                _ => bad.full = false,
            }
            orc = env.set_oracle(&bad);
        }
        let micro = (oracle.price / 100) as u64;

        let roll = rng.below(100);
        if roll < 10 {
            let i = rng.below(lps.len() as u64) as usize;
            let amount = (1_000 + rng.below(60_000)) * USDC;
            let ix = env.deposit_ix(&lps[i].pubkey(), lp_accs[i], lp_tokens[i], amount);
            let lp = lps[i].insecure_clone();
            record!(format!("deposit {amount}"), "-", send(&mut env.svm, &payer, &[&lp], ix), 0, {});
        } else if roll < 17 {
            let i = rng.below(lps.len() as u64) as usize;
            let mine = u64_at(&env.svm.get_account(&lp_accs[i]).unwrap().data, 72);
            if mine == 0 {
                continue;
            }
            let sh = if rng.below(3) == 0 { mine } else { 1 + rng.below(mine) };
            let ix = env.withdraw_ix(&lps[i].pubkey(), lp_accs[i], lp_tokens[i], sh);
            let lp = lps[i].insecure_clone();
            record!(format!("withdraw {sh}"), "-", send(&mut env.svm, &payer, &[&lp], ix), 1, {});
        } else if roll < 55 {
            let t = rng.below(traders.len() as u64) as usize;
            let long = rng.below(2) == 0;
            let collateral = (10 + rng.below(3_000)) * USDC;
            // Mostly within the cap; one in eight asks for more leverage than the market allows
            let lev = if rng.below(8) == 0 { MAX_LEV + 1 + rng.below(10) } else { 1 + rng.below(MAX_LEV) };
            let notional = (lev * collateral) as u128 * 10000 / (10000 + (lev * FEE) as u128);
            let size = (notional * 1_000_000_000 / micro as u128) as u64;
            let position = new_account(&mut env.svm, program, POSITION_SIZE);
            let ix = env.open_ix(&traders[t].pubkey(), position, trader_tokens[t], long, size, collateral, env.pyth);
            let tr = traders[t].insecure_clone();
            let r = send(&mut env.svm, &payer, &[&tr], ix);
            if anomaly {
                assert!(r.is_err(), "no position opens on a bad oracle");
                oracle_refusals += 1;
            }
            record!(format!("open {} {size} {collateral}", long as u8), orc, r, 2, { book.push((position, t)); });
        } else if roll < 80 {
            if book.is_empty() {
                continue;
            }
            let i = rng.below(book.len() as u64) as usize;
            let (pos, t) = book[i];
            if rng.below(10) == 0 {
                // A stranger cannot close someone else's position
                let ix = env.settle_ix(4, &keeper.pubkey(), pos, trader_tokens[t], env.pyth);
                let k = keeper.insecure_clone();
                assert!(send(&mut env.svm, &payer, &[&k], ix).is_err(), "only the owner closes a position");
            }
            let ix = env.settle_ix(4, &traders[t].pubkey(), pos, trader_tokens[t], env.pyth);
            let tr = traders[t].insecure_clone();
            let r = send(&mut env.svm, &payer, &[&tr], ix);
            if anomaly {
                assert!(r.is_err(), "no position closes on a bad oracle");
                oracle_refusals += 1;
            }
            record!(format!("close {i}"), orc, r, 3, { book.remove(i); });
        } else if roll < 95 {
            // A keeper sweeps the book: only positions below the maintenance margin may go
            let mut i = 0;
            while i < book.len() {
                let (pos, t) = book[i];
                let ix = env.settle_ix(5, &keeper.pubkey(), pos, trader_tokens[t], env.pyth);
                let k = keeper.insecure_clone();
                let r = send(&mut env.svm, &payer, &[&k], ix);
                let went = r.is_ok();
                record!(format!("liquidate {i}"), orc, r, 4, { book.remove(i); });
                if !went {
                    i += 1;
                }
            }
        } else {
            let ix = env.claim_ix(&authority.pubkey(), authority_tokens);
            let a = authority.insecure_clone();
            let before = token_balance(&env.svm, &authority_tokens);
            let fees = read_market(&env.svm, &env.market).fees;
            let r = send(&mut env.svm, &payer, &[&a], ix);
            if r.is_ok() {
                assert_eq!(token_balance(&env.svm, &authority_tokens) - before, fees, "a claim pays exactly the fees");
            }
            record!("claim", "-", r, 5, {});
        }
    }
    passed += 1;

    // 3. Attacks that must fail
    oracle.publish = env.now;
    env.set_oracle(&oracle);
    if let Some(&(pos, t)) = book.first() {
        let other = (t + 1) % traders.len();
        let ix = env.settle_ix(5, &keeper.pubkey(), pos, trader_tokens[other], env.pyth);
        let k = keeper.insecure_clone();
        assert!(send(&mut env.svm, &payer, &[&k], ix).is_err(), "a liquidation pays only the position's owner");
        // A price account Pyth does not own
        let fake = Address::new_unique();
        let data = pyth_bytes(&oracle, &env.feed);
        env.svm.set_account(fake, Account { lamports: 2_000_000, data, owner: program, ..Default::default() }).unwrap();
        let ix = env.settle_ix(4, &traders[t].pubkey(), pos, trader_tokens[t], fake);
        let tr = traders[t].insecure_clone();
        assert!(send(&mut env.svm, &payer, &[&tr], ix).is_err(), "a price account Pyth does not own is refused");
        // Another feed, owned by Pyth
        let other_feed = Address::new_unique();
        let data = pyth_bytes(&oracle, &unhex("e62df6c8b4a85fe1a67db44dc12de5db330f7ac66b72dc658afedf0f4a415b43"));
        env.svm.set_account(other_feed, Account { lamports: 2_000_000, data, owner: PYTH_RECEIVER, ..Default::default() }).unwrap();
        let ix = env.settle_ix(4, &traders[t].pubkey(), pos, trader_tokens[t], other_feed);
        assert!(send(&mut env.svm, &payer, &[&tr], ix).is_err(), "another feed's price is refused");
    }
    let mine = u64_at(&env.svm.get_account(&lp_accs[0]).unwrap().data, 72);
    let ix = env.withdraw_ix(&lps[0].pubkey(), lp_accs[0], lp_tokens[0], mine + 1);
    let lp = lps[0].insecure_clone();
    assert!(send(&mut env.svm, &payer, &[&lp], ix).is_err(), "an LP cannot withdraw more than their shares");
    let ix = env.withdraw_ix(&lps[1].pubkey(), lp_accs[0], lp_tokens[1], 1);
    let lp1 = lps[1].insecure_clone();
    assert!(send(&mut env.svm, &payer, &[&lp1], ix).is_err(), "an LP cannot withdraw another LP's shares");
    passed += 1;

    std::fs::write(build_dir().join("perp_trace.txt"), &trace).unwrap();
    let m = read_market(&env.svm, &env.market);
    let report = format!(
        "{{\"soBytes\":{},\"checks\":{passed},\"refusedMarkets\":{refused_markets},\"steps\":{step},\"deposits\":{},\"withdrawals\":{},\"opens\":{},\"closes\":{},\"liquidations\":{},\"claims\":{},\"refused\":{},\"oracleRefusals\":{oracle_refusals},\"mostOpen\":{most_open},\"clockJumps\":{hours_jumped},\"borrowBps\":{BORROW},\"lowestPrice\":{},\"highestPrice\":{},\"finalPool\":{},\"finalOpen\":{},\"cuInit\":{cu_init},\"cuDepositMax\":{},\"cuWithdrawMax\":{},\"cuOpenMax\":{},\"cuCloseMax\":{},\"cuLiquidateMax\":{},\"cuClaimMax\":{}}}",
        so.len(), c[0], c[1], c[2], c[3], c[4], c[5], c[6], lowest_price / 100, highest_price / 100, m.pool, m.open, cu[0], cu[1], cu[2], cu[3], cu[4], cu[5]
    );
    std::fs::write(build_dir().join("perp_litesvm.json"), report).unwrap();
    println!(
        "[PASS] BoundPerp | {passed} checks | .so = {} B | {step} steps: {} deposits, {} withdrawals, {} opens, {} closes, {} liquidations, {} claims, {} refused ({oracle_refusals} on a bad oracle) | \
         SOL ${:.2}..${:.2} | CUs: open<={}, close<={}, liquidate<={}",
        so.len(), c[0], c[1], c[2], c[3], c[4], c[5], c[6], lowest_price as f64 / 1e8, highest_price as f64 / 1e8, cu[2], cu[3], cu[4]
    );
}
