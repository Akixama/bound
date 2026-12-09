//! Deploys `build/bound_perp.so` to Solana devnet with the upgradeable loader, then opens one market on it.
//!
//!   cargo run --release --bin deploy
//!
//! Its keypairs are devnet-only. They live in `$BOUND_DEVNET_KEYS`, or else in `onchain/.devnet-keys/`, which git
//! ignores. It talks to the devnet
//! RPC with `curl`. A deployed program is not deployed again; a market that exists is not created again.
//! What it made goes to `onchain/devnet.json`.
//!
//! The market: devnet USDC (Circle's devnet mint) as collateral, Pyth's sponsored SOL/USD price account, and
//! the perps page's default rules: 20x, 2.5% maintenance, 0.06% fee, 5x win cap, 1% band, 60 s, 0.01% an hour.

use {
    serde_json::{json, Value},
    solana_address::{address, Address},
    solana_hash::Hash,
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
    std::{io::Write as _, path::PathBuf, process::Command, str::FromStr, thread::sleep, time::Duration},
};

const RPC: &str = "https://api.devnet.solana.com";
const LOADER: Address = address!("BPFLoaderUpgradeab1e11111111111111111111111");
const SYSTEM: Address = address!("11111111111111111111111111111111");
const COMPUTE_BUDGET: Address = address!("ComputeBudget111111111111111111111111111111");
const RENT_SYSVAR: Address = address!("SysvarRent111111111111111111111111111111111");
const CLOCK_SYSVAR: Address = address!("SysvarC1ock11111111111111111111111111111111");
const SPL_TOKEN: Address = address!("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const DEVNET_USDC: Address = address!("4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU");
const PYTH_SOL: Address = address!("7UVimffxr9ow1uXYxsr4LHAcV58mLzhmwaeKvJ1pjLiE");
const SOL_FEED: &str = "ef0d8b6fda2ceba41da15d4095d1da392a0d2f8ed0c6c7bc0f4cfac8c280b56d";
/// maxLeverage, maintenanceBps, feeBps, maxProfit, maxConfBps, maxAgeSec, borrowBps
const PARAMS: [u64; 7] = [20, 250, 6, 5, 100, 60, 1];
const MARKET_SIZE: u64 = 280;
const CHUNK: usize = 900;

fn manifest() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn keys_dir() -> PathBuf {
    match std::env::var("BOUND_DEVNET_KEYS") {
        Ok(dir) if !dir.is_empty() => PathBuf::from(dir),
        _ => manifest().join("..").join(".devnet-keys"),
    }
}

/// A keypair from `<keys dir>/<name>.json` in the Solana CLI's format, made the first time it is asked for.
fn keypair(name: &str) -> Keypair {
    let path = keys_dir().join(format!("{name}.json"));
    if let Ok(text) = std::fs::read_to_string(&path) {
        let bytes: Vec<u8> = serde_json::from_str(&text).expect("keypair file");
        return Keypair::try_from(bytes.as_slice()).expect("keypair bytes");
    }
    std::fs::create_dir_all(keys_dir()).unwrap();
    let k = Keypair::new();
    std::fs::write(&path, serde_json::to_string(&k.to_bytes().to_vec()).unwrap()).unwrap();
    k
}

fn rpc(method: &str, params: Value) -> Result<Value, String> {
    let body = json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).to_string();
    for attempt in 0..4 {
        let mut child = Command::new("curl")
            .args(["-sS", "-m", "30", RPC, "-H", "content-type: application/json", "--data-binary", "@-"])
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .spawn()
            .map_err(|e| e.to_string())?;
        child.stdin.take().unwrap().write_all(body.as_bytes()).unwrap();
        let out = child.wait_with_output().map_err(|e| e.to_string())?;
        let text = String::from_utf8_lossy(&out.stdout).to_string();
        match serde_json::from_str::<Value>(&text) {
            Ok(v) if v.get("error").is_some() => return Err(v["error"].to_string()),
            Ok(v) => return Ok(v["result"].clone()),
            Err(_) if attempt < 3 => sleep(Duration::from_secs(2 << attempt)),
            Err(_) => return Err(format!("{method}: {text}")),
        }
    }
    unreachable!()
}

fn balance(a: &Address) -> u64 {
    rpc("getBalance", json!([a.to_string(), {"commitment": "confirmed"}])).unwrap()["value"].as_u64().unwrap()
}

fn rent(space: u64) -> u64 {
    rpc("getMinimumBalanceForRentExemption", json!([space])).unwrap().as_u64().unwrap()
}

fn account(a: &Address) -> Option<Value> {
    let v = rpc("getAccountInfo", json!([a.to_string(), {"encoding": "base64", "commitment": "confirmed"}])).unwrap();
    if v["value"].is_null() { None } else { Some(v["value"].clone()) }
}

fn account_data(a: &Address) -> Vec<u8> {
    use base64::Engine;
    let v = account(a).expect("account exists");
    base64::engine::general_purpose::STANDARD.decode(v["data"][0].as_str().unwrap()).unwrap()
}

fn confirm(sig: &str) -> Result<(), String> {
    for _ in 0..90 {
        let v = rpc("getSignatureStatuses", json!([[sig]]))?;
        let s = &v["value"][0];
        if !s.is_null() {
            if !s["err"].is_null() {
                return Err(format!("{sig} failed: {}", s["err"]));
            }
            let status = s["confirmationStatus"].as_str().unwrap_or("");
            if status == "confirmed" || status == "finalized" {
                return Ok(());
            }
        }
        sleep(Duration::from_millis(800));
    }
    Err(format!("{sig} was not confirmed in time"))
}

/// Sign, send and wait for one transaction; the first signer pays.
fn send(signers: &[&Keypair], ixs: &[Instruction]) -> Result<String, String> {
    use base64::Engine;
    let hash = rpc("getLatestBlockhash", json!([{"commitment": "confirmed"}]))?;
    let hash = Hash::from_str(hash["value"]["blockhash"].as_str().unwrap()).map_err(|e| format!("{e:?}"))?;
    let msg = Message::new(ixs, Some(&signers[0].pubkey()));
    let tx = Transaction::new(signers, msg, hash);
    // The wire format: the signatures, as a compact-u16 count, then the message
    let mut wire = vec![tx.signatures.len() as u8];
    for s in &tx.signatures {
        wire.extend_from_slice(s.as_ref());
    }
    wire.extend_from_slice(&tx.message.serialize());
    assert!(wire.len() <= 1232, "transaction too large: {} bytes", wire.len());
    let b64 = base64::engine::general_purpose::STANDARD.encode(&wire);
    let sig = rpc("sendTransaction", json!([b64, {"encoding": "base64", "preflightCommitment": "confirmed"}]))?;
    let sig = sig.as_str().unwrap().to_string();
    confirm(&sig)?;
    Ok(sig)
}

fn create_account(payer: &Address, new: &Address, lamports: u64, space: u64, owner: &Address) -> Instruction {
    let mut data = vec![0u8; 4];
    data.extend_from_slice(&lamports.to_le_bytes());
    data.extend_from_slice(&space.to_le_bytes());
    data.extend_from_slice(owner.as_ref());
    Instruction { program_id: SYSTEM, accounts: vec![AccountMeta::new(*payer, true), AccountMeta::new(*new, true)], data }
}

fn compute_limit(units: u32) -> Instruction {
    let mut data = vec![2u8];
    data.extend_from_slice(&units.to_le_bytes());
    Instruction { program_id: COMPUTE_BUDGET, accounts: vec![], data }
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

fn sha256_hex(b: &[u8]) -> String {
    use sha2::Digest;
    sha2::Sha256::digest(b).iter().map(|x| format!("{x:02x}")).collect()
}

fn main() {
    let so = std::fs::read(manifest().join("..").join("build").join("bound_perp.so")).expect("build/bound_perp.so: build it first");
    let payer = keypair("payer");
    let program = keypair("bound_perp-program");
    let market = keypair("bound_perp-market");
    let vault = keypair("bound_perp-vault");
    let me = payer.pubkey();
    println!("deployer (devnet only) {me}");
    println!("program                {}", program.pubkey());

    // 1. Devnet SOL from the faucet, when the deployer is short of it
    let mut lamports = balance(&me);
    if lamports < 1_000_000_000 {
        match rpc("requestAirdrop", json!([me.to_string(), 2_000_000_000u64])) {
            Ok(sig) => {
                confirm(sig.as_str().unwrap()).expect("airdrop");
                lamports = balance(&me);
            }
            Err(e) => {
                eprintln!("The devnet faucet refused: {e}\nSend devnet SOL to {me} (for example from faucet.solana.com) and run this again.");
                std::process::exit(2);
            }
        }
    }
    println!("balance                {:.4} SOL", lamports as f64 / 1e9);

    // 2. The program, through a buffer, with room to grow to twice its size
    let (program_data, _) = Address::find_program_address(&[program.pubkey().as_ref()], &LOADER);
    let mut deploy_sig = String::new();
    if account(&program.pubkey()).is_some() {
        println!("program already deployed; leaving it as it is");
    } else {
        let buffer = Keypair::new();
        let space = 37 + so.len() as u64;
        let init = vec![0u8; 4]; // InitializeBuffer
        let sig = send(&[&payer, &buffer], &[
            create_account(&me, &buffer.pubkey(), rent(space), space, &LOADER),
            Instruction { program_id: LOADER, accounts: vec![AccountMeta::new(buffer.pubkey(), false), AccountMeta::new_readonly(me, false)], data: init },
        ])
        .expect("create the buffer");
        println!("buffer {} ({sig})", buffer.pubkey());
        for (n, chunk) in so.chunks(CHUNK).enumerate() {
            let offset = (n * CHUNK) as u32;
            let mut data = 1u32.to_le_bytes().to_vec(); // Write { offset, bytes }
            data.extend_from_slice(&offset.to_le_bytes());
            data.extend_from_slice(&(chunk.len() as u64).to_le_bytes());
            data.extend_from_slice(chunk);
            let ix = Instruction { program_id: LOADER, accounts: vec![AccountMeta::new(buffer.pubkey(), false), AccountMeta::new_readonly(me, true)], data };
            send(&[&payer], &[ix]).unwrap_or_else(|e| panic!("write at {offset}: {e}"));
            print!("\rwrote {} of {} bytes", (offset as usize + chunk.len()), so.len());
            std::io::stdout().flush().unwrap();
        }
        println!();
        let max_len = 2 * so.len() as u64;
        let mut data = 2u32.to_le_bytes().to_vec(); // DeployWithMaxDataLen
        data.extend_from_slice(&max_len.to_le_bytes());
        deploy_sig = send(&[&payer, &program], &[
            compute_limit(400_000),
            create_account(&me, &program.pubkey(), rent(36), 36, &LOADER),
            Instruction {
                program_id: LOADER,
                accounts: vec![
                    AccountMeta::new(me, true),
                    AccountMeta::new(program_data, false),
                    AccountMeta::new(program.pubkey(), false),
                    AccountMeta::new(buffer.pubkey(), false),
                    AccountMeta::new_readonly(RENT_SYSVAR, false),
                    AccountMeta::new_readonly(CLOCK_SYSVAR, false),
                    AccountMeta::new_readonly(SYSTEM, false),
                    AccountMeta::new_readonly(me, true),
                ],
                data,
            },
        ])
        .expect("deploy");
        println!("deployed ({deploy_sig})");
    }
    let info = account(&program.pubkey()).expect("the program account");
    assert!(info["executable"].as_bool().unwrap(), "the program account is executable");
    // The bytes on chain are the bytes built here: ProgramData is 45 bytes of header, then the program
    let on_chain = account_data(&program_data);
    assert_eq!(&on_chain[45..45 + so.len()], &so[..], "the deployed program is build/bound_perp.so");
    println!("on chain: executable, and its bytes are build/bound_perp.so");

    // 3. One market: devnet USDC, Pyth SOL/USD, the page's default rules
    let (pda, bump) = Address::find_program_address(&[b"bprp", market.pubkey().as_ref()], &program.pubkey());
    let mut market_sig = String::new();
    if account(&market.pubkey()).is_some() {
        println!("market already exists");
    } else {
        let mut init_vault = vec![18u8]; // InitializeAccount3, owned by the market's PDA
        init_vault.extend_from_slice(pda.as_ref());
        let mut data = vec![0u8, bump];
        data.extend_from_slice(&unhex(SOL_FEED));
        for v in PARAMS {
            data.extend_from_slice(&v.to_le_bytes());
        }
        market_sig = send(&[&payer, &market, &vault], &[
            create_account(&me, &market.pubkey(), rent(MARKET_SIZE), MARKET_SIZE, &program.pubkey()),
            create_account(&me, &vault.pubkey(), rent(165), 165, &SPL_TOKEN),
            Instruction {
                program_id: SPL_TOKEN,
                accounts: vec![AccountMeta::new(vault.pubkey(), false), AccountMeta::new_readonly(DEVNET_USDC, false)],
                data: init_vault,
            },
            Instruction {
                program_id: program.pubkey(),
                accounts: vec![
                    AccountMeta::new(me, true),
                    AccountMeta::new(market.pubkey(), false),
                    AccountMeta::new_readonly(pda, false),
                    AccountMeta::new_readonly(DEVNET_USDC, false),
                    AccountMeta::new_readonly(vault.pubkey(), false),
                    AccountMeta::new_readonly(SPL_TOKEN, false),
                ],
                data,
            },
        ])
        .expect("init the market");
        println!("market {} ({market_sig})", market.pubkey());
    }
    let m = account_data(&market.pubkey());
    let u = |o: usize| u64::from_le_bytes(m[o..o + 8].try_into().unwrap());
    assert_eq!(m[0], 1, "the market is initialized");
    assert_eq!(&m[104..136], &unhex(SOL_FEED)[..], "the market's feed is SOL/USD");
    assert_eq!([u(168), u(176), u(184), u(192), u(200), u(208), u(272)], PARAMS, "the market's rules");
    println!("market on chain: initialized, SOL/USD, rules {PARAMS:?}");

    let report = json!({
        "cluster": "devnet",
        "programId": program.pubkey().to_string(),
        "programData": program_data.to_string(),
        "upgradeAuthority": me.to_string(),
        "soSha256": sha256_hex(&so),
        "soBytes": so.len(),
        "market": market.pubkey().to_string(),
        "marketPda": pda.to_string(),
        "vault": vault.pubkey().to_string(),
        "mint": DEVNET_USDC.to_string(),
        "pyth": PYTH_SOL.to_string(),
        "feed": SOL_FEED,
        "rules": {"maxLeverage": PARAMS[0], "maintenanceBps": PARAMS[1], "feeBps": PARAMS[2], "maxProfit": PARAMS[3],
                  "maxConfBps": PARAMS[4], "maxAgeSec": PARAMS[5], "borrowBps": PARAMS[6]},
    });
    let path = manifest().join("..").join("devnet.json");
    let mut report = report;
    // Keep the transaction signatures of the first run
    if let Ok(old) = std::fs::read_to_string(&path).map(|t| serde_json::from_str::<Value>(&t).unwrap()) {
        report["deployTx"] = old["deployTx"].clone();
        report["marketTx"] = old["marketTx"].clone();
    }
    if !deploy_sig.is_empty() {
        report["deployTx"] = json!(deploy_sig);
    }
    if !market_sig.is_empty() {
        report["marketTx"] = json!(market_sig);
    }
    std::fs::write(&path, serde_json::to_string_pretty(&report).unwrap() + "\n").unwrap();
    println!("wrote onchain/devnet.json");
}
