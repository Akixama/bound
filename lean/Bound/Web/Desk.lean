import Bound.Web.Net
import Bound.Mint
import Bound.Trade
import Bound.TxCheck
import Bound.Launchpads
import Bound.Launch
import Bound.Perp
import Bound.Html

/-!
# The desk

What each page needs, read from the chain and the market and decided in Lean: a token's facts,
the verdict under the trader's rules, every launchpad curve in the feed, a guarded Jupiter buy and
a launch check with its certificate.
-/

namespace Bound.Web
open Lean

def tokenProgramId : String := "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"
def token2022Id : String := "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb"

def validMint (s : String) : Bool :=
  32 ≤ s.length && s.length ≤ 44 && s.all (fun c => (base58Digit c).isSome) && (base58Decode32 s).isSome

/-! ## Rules: kept in a cookie, `1.1.1.10000` -/

structure Rules where
  blockMint : Bool := true
  blockFreeze : Bool := true
  blockUnassessed : Bool := true
  minLiquidity : Nat := 10000

def Rules.policy (r : Rules) : AuthorityPolicy :=
  { blockMintAuthority := r.blockMint, blockFreezeAuthority := r.blockFreeze,
    blockUnassessedExtensions := r.blockUnassessed }

def Rules.encode (r : Rules) : String :=
  let b (x : Bool) := if x then "1" else "0"
  s!"{b r.blockMint}.{b r.blockFreeze}.{b r.blockUnassessed}.{r.minLiquidity}"

def Rules.decode (s : String) : Rules :=
  match s.splitOn "." with
  | [a, b, c, n] => match n.toNat? with
    | some m => if m ≤ 1000000000000 then { blockMint := a == "1", blockFreeze := b == "1", blockUnassessed := c == "1", minLiquidity := m } else {}
    | none => {}
  | _ => {}

#guard (Rules.decode (Rules.encode { blockFreeze := false, minLiquidity := 250 })).blockFreeze == false
#guard (Rules.decode "junk").minLiquidity == 10000

/-! ## Market pairs, as DEX Screener reports them -/

structure Pair where
  mint : String
  name : String
  symbol : String
  dex : String
  pair : String
  image : String
  marketCapUsd : Float
  liquidityUsd : Float
  liquidityReported : Bool
  onCurve : Bool
  volume24hUsd : Float
  change1h : Float
  createdAt : Nat
  deriving Inhabited

def launchpadDexes : List String := ["pumpfun", "meteoradbc", "meteora-dbc", "launchlab", "raydium-launchlab", "moonshot", "boop", "bonk"]

def pairOf (p : Json) : Pair :=
  let base := p.getObjValD "baseToken"
  let liq := num (p.getObjValD "liquidity") "usd"
  let dex := str p "dexId"
  { mint := str base "address", name := (str base "name").take 60 |>.toString,
    symbol := (str base "symbol").take 16 |>.toString, dex, pair := str p "pairAddress",
    image := str (p.getObjValD "info") "imageUrl",
    marketCapUsd := (num p "marketCap").getD ((num p "fdv").getD 0),
    liquidityUsd := liq.getD 0, liquidityReported := liq.isSome,
    onCurve := liq.isNone && launchpadDexes.contains dex.toLower,
    volume24hUsd := (num (p.getObjValD "volume") "h24").getD 0,
    change1h := (num (p.getObjValD "priceChange") "h1").getD 0,
    createdAt := (natOf (p.getObjValD "pairCreatedAt")).getD 0 }

/-- The pair with the most liquidity for each mint, keeping `order`. -/
def bestPairs (pairs : Array Json) (order : Array String) : Array Pair := Id.run do
  let mut best : Std.HashMap String Pair := {}
  for j in pairs do
    if str j "chainId" != "solana" then continue
    let p := pairOf j
    if !order.contains p.mint then continue
    match best[p.mint]? with
    | some old => if p.liquidityUsd > old.liquidityUsd then best := best.insert p.mint p
    | none => best := best.insert p.mint p
  return order.filterMap (best[·]?)

/-- Recent Solana tokens: the latest profiles and boosts on DEX Screener, with their best pair. -/
def feed : IO (Array Pair × Nat) := do
  let lists := #["token-profiles/latest/v1", "token-boosts/latest/v1", "token-boosts/top/v1"]
  let mut addresses : Array String := #[]
  let mut age := 0
  for l in lists do
    let (j, a) ← cachedAge s!"{dexScreener}/{l}" 60000 (fetchJson s!"{dexScreener}/{l}") (stale := true)
    age := max age a
    for e in arr j do
      let a := str e "tokenAddress"
      if str e "chainId" == "solana" && validMint a && !addresses.contains a then addresses := addresses.push a
  let picked := addresses.extract 0 60
  let mut pairs : Array Json := #[]
  for i in [0:(picked.size + 29) / 30] do
    let batch := picked.extract (30 * i) (30 * i + 30)
    pairs := pairs ++ arr (← getJson s!"{dexScreener}/tokens/v1/solana/{",".intercalate batch.toList}" 60000)
  return (bestPairs pairs picked, age)

/-- The SOL price in micro-dollars from DEX Screener's deepest SOL/USD pair. -/
def dexSolPrice : IO Nat := do
  let pairs := arr (← getJson s!"{dexScreener}/tokens/v1/solana/{wrappedSol}" 60000)
  let usdPairs := pairs.filter fun p =>
    str (p.getObjValD "baseToken") "address" == wrappedSol && (str (p.getObjValD "quoteToken") "symbol").startsWith "USD"
  let best := usdPairs.foldl (fun (acc : Option Json) p => match acc with
    | some b => if (num (p.getObjValD "liquidity") "usd").getD 0 > (num (b.getObjValD "liquidity") "usd").getD 0 then some p else acc
    | none => some p) none
  match best >>= (num · "priceUsd") with
  | some price => if price > 0 then pure (Html.floatNat (price * 1000000)) else throw <| IO.userError "SOL price unavailable"
  | none => throw <| IO.userError "SOL price unavailable"

/-- Pyth's SOL/USD feed. -/
def solUsdFeed : String := "ef0d8b6fda2ceba41da15d4095d1da392a0d2f8ed0c6c7bc0f4cfac8c280b56d"

/-- The SOL price in micro-dollars from Pyth's SOL/USD account on Solana, checked the way the perps
    check it: Pyth's receiver owns the account, it is fully verified, it holds this feed, and the price
    is positive and under two minutes old. -/
def pythSolPrice : IO Nat := do
  let some key := (Perp.feedAccount solUsdFeed).map base58Encode | throw <| IO.userError "Lean could not derive the SOL price account"
  let some a := (← getAccounts #[key] 5000)[0]?.join | throw <| IO.userError "SOL price account not found"
  let some p := (if a.owner == Perp.pythReceiver then Perp.decodePyth a.data else none) | throw <| IO.userError "SOL price account is not Pyth's"
  let o := p.oracle (((← wallMs) / 1000 : Nat) : Int)
  if p.feedId != solUsdFeed || o.price == 0 || o.age > 120 then throw <| IO.userError "SOL price is unverified or stale"
  return o.price

/-- The live SOL price in micro-dollars: Pyth on Solana, read through the same RPC as everything else,
    or DEX Screener when Pyth's account cannot be used. -/
def solPriceMicroUsd : IO Nat := do
  try pythSolPrice catch _ => dexSolPrice

/-! ## Launchpad curves -/

/-- Where a pair's curve lives: pump.fun's is a PDA of the mint; LaunchLab's and DBC's is the pair. -/
def curveKeyOf (p : Pair) : Option (Launchpad × String) :=
  if !p.onCurve then none else
  match Launchpad.ofDex p.dex.toLower with
  | some .pumpFun => (base58Decode32 p.mint >>= pumpCurveAddress).map fun k => (.pumpFun, base58Encode k)
  | some pad => if validMint p.pair then some (pad, p.pair) else none
  | none => none

/-- The config account a pool points at, which says how it prices and when it graduates. -/
def configKeyOf : Launchpad → Array UInt8 → Option String
  | .launchLab, data => (launchLabConfigOf data).map base58Encode
  | .meteoraDbc, data => (dbcConfigOf data).map base58Encode
  | .pumpFun, _ => none

/-- Lean's reading of an account pair, kept only when both belong to the launchpad's program and the
    pool trades the mint it was found under. -/
def decodeCurve (pad : Launchpad) (mint : String) (pool : Account) (config : Option Account) : Option CurveReading := do
  if pool.owner != pad.program then none
  let reading ← match pad with
    | .pumpFun => (decodePumpCurve pool.data).map readingOfPump
    | .launchLab => do
      let c ← config
      if c.owner != pad.program then none
      decodeLaunchLab pool.data (← decodeLaunchLabCurveType c.data)
    | .meteoraDbc => do
      let c ← config
      if c.owner != pad.program then none
      decodeDbc pool.data c.data
  match reading.baseMint with
  | some m => if base58Decode32 mint == some m then some reading else none
  | none => some reading

structure CurveRead where
  pad : Launchpad
  key : String
  reading : Option CurveReading

/-- Read every curve behind these pairs with two batched requests: pools, then configs. -/
def readCurves (pairs : Array Pair) : IO (Std.HashMap String CurveRead) := do
  let targets := pairs.filterMap fun p => (curveKeyOf p).map fun (pad, key) => (p.mint, pad, key)
  if targets.isEmpty then return {}
  let pools ← getAccounts (targets.map (·.2.2))
  let configKeys := (targets.zip pools).filterMap fun ((_, pad, _), acc) => acc >>= fun a => configKeyOf pad a.data
  let configKeys := configKeys.foldl (fun acc k => if acc.contains k then acc else acc.push k) #[]
  let configs ← if configKeys.isEmpty then pure #[] else getAccounts configKeys
  let configMap : Std.HashMap String Account :=
    (configKeys.zip configs).foldl (fun m (k, a) => match a with | some a => m.insert k a | none => m) {}
  let mut out := {}
  for ((mint, pad, key), pool) in targets.zip pools do
    let reading := pool >>= fun a => decodeCurve pad mint a ((configKeyOf pad a.data) >>= (configMap[·]?))
    out := out.insert mint { pad, key, reading }
  return out

def _root_.Bound.Pricing.describe : Pricing → String
  | .constantProduct .. => "Exact, constant product"
  | .spot .. => "Bounded by the spot price"
  | .unknown => "Cannot price, refused"

/-! ## Token facts and the verdict -/

structure TokenFacts where
  mint : String
  slot : Nat
  token2022 : Bool
  decoded : DecodedMint
  pair : Option Pair
  curve : Option CurveRead

def decodeMintAccount (acc : Account) : Except String (Bool × DecodedMint) :=
  if acc.owner != tokenProgramId && acc.owner != token2022Id then .error "Address is not an SPL token mint"
  else match decodeMint (acc.owner == token2022Id) acc.data with
    | some d => .ok (acc.owner == token2022Id, d)
    | none => .error "Lean could not decode this mint account"

def tokenFacts (mint : String) : IO TokenFacts := do
  if !validMint mint then throw <| IO.userError "Enter a valid Solana mint address"
  let (slot, acc) ← getAccount mint 15000
  let some acc := acc | throw <| IO.userError "Mint account not found on Solana mainnet"
  let (token2022, decoded) ← IO.ofExcept (decodeMintAccount acc |>.mapError IO.userError)
  let pairs := arr ((← getJson s!"{dexScreener}/latest/dex/tokens/{mint}" 15000).getObjValD "pairs")
  let pair := (bestPairs pairs #[mint])[0]?
  let curve ← match pair with
    | some p => pure (← readCurves #[p])[mint]?
    | none => pure none
  return { mint, slot, token2022, decoded, pair, curve }

structure Decision where
  facts : TokenFacts
  mintOk : Bool
  freezeOk : Bool
  extensionsOk : Bool
  gate : Bool
  verdict : Option LaunchpadVerdict
  liquidityUsd : Nat
  marketPass : Bool
  pass : Bool

/-- The trader's rules applied to a token. On a curve, liquidity is the real SOL on it, valued in
    Lean; elsewhere it is what DEX Screener reports. -/
def decide' (rules : Rules) (f : TokenFacts) (solPrice : Nat) : Decision :=
  let p := rules.policy
  let m := f.decoded.facts
  let verdict := f.curve >>= (·.reading) |>.map fun r => launchpadVerdict r 0 solPrice rules.minLiquidity 0
  let liquidity := match verdict with
    | some v => v.liquidityUsd
    | none => Html.floatNat ((f.pair.map (·.liquidityUsd)).getD 0)
  let curveOk := match verdict with
    | some v => v.tradable && v.priced
    | none => true
  let marketPass := marketAllowed rules.minLiquidity liquidity && curveOk
  { facts := f, mintOk := mintAllowed p m, freezeOk := freezeAllowed p m,
    extensionsOk := extensionsAllowed p m, gate := authorityGate p m, verdict,
    liquidityUsd := liquidity, marketPass, pass := inspectionPass p m rules.minLiquidity liquidity && curveOk }

def decision (rules : Rules) (mint : String) : IO Decision := do
  let f ← tokenFacts mint
  let price ← if (f.curve >>= (·.reading)).isSome then solPriceMicroUsd else pure 0
  return decide' rules f price

/-! ## The aggregator: every curve in the feed, under one set of rules -/

structure CurveRow where
  pair : Pair
  curve : CurveRead
  verdict : Option LaunchpadVerdict
  gate : Option Bool
  pass : Bool

def curveRows (rules : Rules) (pairs : Array Pair) : IO (Array CurveRow) := do
  let onCurve := pairs.filter fun p => (curveKeyOf p).isSome
  if onCurve.isEmpty then return #[]
  let curves ← readCurves onCurve
  let mints ← getAccounts (onCurve.map (·.mint))
  let price ← solPriceMicroUsd
  return (onCurve.zip mints).filterMap fun (p, acc) => do
    let c ← curves[p.mint]?
    let gate := acc >>= fun a => (decodeMintAccount a).toOption.map fun (_, d) => authorityGate rules.policy d.facts
    let verdict := c.reading.map fun r => launchpadVerdict r 0 price rules.minLiquidity 0
    let pass := gate == some true && match verdict with
      | some v => v.liquidityPass && v.tradable && v.priced
      | none => false
    pure { pair := p, curve := c, verdict, gate, pass }

/-! ## Guarded buys through Jupiter -/

def maxPriorityLamports : Nat := 1000000

/-- `0.25` SOL as lamports, exactly, with at most `decimals` places. -/
def parseScaled (s : String) (decimals : Nat) : Except String Nat :=
  let t := s.trimAscii.toString
  match t.splitOn "." with
  | [w] => if !w.isEmpty && w.all Char.isDigit then .ok (w.toNat! * 10 ^ decimals) else .error "Enter positive numbers only"
  | [w, f] =>
    if w.isEmpty || !w.all Char.isDigit || !f.all Char.isDigit then .error "Enter positive numbers only"
    else if f.length > decimals then .error s!"Use at most {decimals} decimals"
    else .ok (w.toNat! * 10 ^ decimals + (f ++ String.ofList (List.replicate (decimals - f.length) '0')).toNat!)
  | _ => .error "Enter positive numbers only"

#guard (parseScaled "0.25" 9).toOption == some 250000000 && (parseScaled "793.1" 12).toOption == some 793100000000000 && (parseScaled "1.5" 0).toOption == none

structure BuyRequest where
  mint : String
  lamports : Nat
  slippageBps : Nat
  maxFeeBps : Nat
  wallet : Option String

structure Quote where
  inAmount : Nat
  outAmount : Nat
  guaranteed : Nat
  feeBps : Nat
  router : String
  liquidityUsd : Nat
  minimumOutput : Nat

structure BuyCheck where
  approved : Bool
  reason : String
  quote : Option Quote
  checks : List (String × Bool)
  tx : Option TxFacts
  curve : Option (CurveReading × LaunchpadVerdict)
  symbol : String
  decimals : Nat
  transaction : String
  id : String

def jupiterHeaders : IO (List (String × String)) := do
  match ← IO.getEnv "JUPITER_API_KEY" with
  | some k => pure [("x-api-key", k)]
  | none => pure []

/-- A wire transaction is a compact count of 64-byte signatures, then the message they sign. -/
def splitTransaction (tx : Array UInt8) : Option (Array (Array UInt8) × Array UInt8) := do
  let (n, w) ← readCompactU16 tx 0
  if tx.size < w + 64 * n then none
  pure ((List.range n).toArray.map (fun i => slice tx (w + 64 * i) 64), tx.extract (w + 64 * n) tx.size)

structure Prepared where
  message : Array UInt8
  requestId : String
  wallet : String
  expires : Nat

initialize preparedRef : IO.Ref (Std.HashMap String Prepared) ← IO.mkRef {}

def blocked (reason : String) (symbol : String) (decimals : Nat) : BuyCheck :=
  { approved := false, reason, quote := none, checks := [], tx := none, curve := none,
    symbol, decimals, transaction := "", id := "" }

/-- Quote a SOL buy on Jupiter and check it in Lean. With a wallet, Jupiter also builds the
    transaction and Lean reads every byte of it; an approved one is kept for 30 seconds. -/
def checkBuy (rules : Rules) (req : BuyRequest) : IO BuyCheck := do
  if !validMint req.mint || req.mint == wrappedSol then throw <| IO.userError "Enter the token mint to buy"
  if req.lamports < 1000000 then throw <| IO.userError "Minimum buy is 0.001 SOL"
  if req.lamports > 100000000000 then throw <| IO.userError "Trade limit is too large"
  if req.slippageBps > 1000 || req.maxFeeBps > 1000 then throw <| IO.userError "Slippage and fee are capped at 1000 bps"
  let d ← decision rules req.mint
  let f := d.facts
  let symbol := (f.pair.map (·.symbol)).getD (req.mint.take 5).toString
  let decimals := f.decoded.decimals
  if !d.gate then return blocked "Mint authority rules blocked this buy" symbol decimals
  let taker := match req.wallet with | some w => s!"&taker={w}" | none => ""
  let order ← fetchJson s!"{jupiter}/order?inputMint={wrappedSol}&outputMint={req.mint}&amount={req.lamports}&slippageBps={req.slippageBps}{taker}" none (← jupiterHeaders)
  let some inAmount := natOf (order.getObjValD "inAmount") | throw <| IO.userError ((order.getObjValAs? String "errorMessage").toOption.getD "Jupiter returned no route")
  let outAmount := (natOf (order.getObjValD "outAmount")).getD 0
  let guaranteed := (natOf (order.getObjValD "otherAmountThreshold")).getD 0
  let feeBps := (natOf (order.getObjValD "feeBps")).getD 10001
  let curve ← match f.curve >>= (·.reading) with
    | some r => pure (some (r, launchpadVerdict r inAmount (← solPriceMicroUsd) rules.minLiquidity outAmount))
    | none => pure none
  let liquidity := match curve with
    | some (_, v) => v.liquidityUsd
    | none => d.liquidityUsd
  let targetOk := str order "inputMint" == wrappedSol && str order "outputMint" == req.mint
  -- The transaction Jupiter built, read by Lean.
  let encoded := str order "transaction"
  let parsed := do
    let w ← req.wallet
    let taker ← base58Decode32 w
    let bytes ← base64Decode encoded
    let (_, message) ← splitTransaction bytes
    let m ← parseMessage message
    let policy : TxPolicy := { taker, spend := inAmount, quotedOut := outAmount, maxSlippageBps := req.slippageBps, maxPlatformFeeBps := req.maxFeeBps, maxPriorityLamports := maxPriorityLamports }
    let facts := readFacts m taker
    pure (message, facts, txAllowed policy facts)
  let limits : TradeLimits := { maxSpend := req.lamports, maxSlippageBps := req.slippageBps, maxFeeBps := req.maxFeeBps, minLiquidityUsd := rules.minLiquidity }
  let q : TradeQuote := { spend := inAmount, expectedOutput := outAmount, guaranteedOutput := guaranteed, quotedFeeBps := feeBps, requestedSlippageBps := req.slippageBps, reportedLiquidityUsd := liquidity, mintMatches := targetOk, takerMatches := match parsed with | some (_, tf, _) => tf.payerIsTaker && tf.onlyTakerSigns | none => false, transactionPresent := parsed.isSome }
  let ap := rules.policy
  let mf := f.decoded.facts
  let quoteOk := if req.wallet.isSome then tradeAllowed ap mf limits q else quoteWithinLimits ap mf limits q
  let quote : Quote := { inAmount, outAmount, guaranteed, feeBps, router := str order "router", liquidityUsd := liquidity, minimumOutput := minimumOutput q }
  let checks := [("Authority", authorityGate ap mf), ("Spend", spendAllowed limits q),
    ("Slippage", slippageAllowed limits q), ("Fee", feeAllowed limits q), ("Liquidity", liquidityAllowed limits q),
    ("Target", targetOk)]
  let curveOk := match curve with | some (_, v) => v.allowed | none => true
  let base : BuyCheck := { approved := false, reason := "", quote := some quote, checks, tx := parsed.map (·.2.1), curve, symbol, decimals, transaction := "", id := "" }
  if !quoteOk then return { base with reason := (order.getObjValAs? String "errorMessage").toOption.getD "Lean blocked this quote" }
  if !curveOk then return { base with reason := "Lean blocked this buy on the launchpad curve" }
  match req.wallet, parsed with
  | none, _ => return { base with approved := true, reason := "Within your limits" }
  | some _, none => return { base with reason := "Jupiter built no transaction Lean could read" }
  | some w, some (message, _, txOk) =>
    if !txOk then return { base with reason := "Lean rejected the swap transaction Jupiter built" }
    let id ← randomHex 16
    let now ← IO.monoMsNow
    preparedRef.modify fun m => (m.filter fun _ p => p.expires > now).insert id
      { message, requestId := str order "requestId", wallet := w, expires := now + 30000 }
    return { base with approved := true, reason := "Approved", transaction := encoded, id }

structure Executed where
  status : String
  signature : String
  error : String

/-- Submit a signed buy, only if it signs exactly the message Lean approved. -/
def executeBuy (id signedB64 : String) : IO Executed := do
  let some p := (← preparedRef.get)[id]? | throw <| IO.userError "Prepared trade expired or was already submitted"
  preparedRef.modify (·.erase id)
  if (← IO.monoMsNow) > p.expires then throw <| IO.userError "Prepared trade expired; request a fresh quote"
  let some bytes := base64Decode signedB64 | throw <| IO.userError "The wallet returned an unreadable transaction"
  let some (sigs, message) := splitTransaction bytes | throw <| IO.userError "The wallet returned an unreadable transaction"
  if message != p.message then throw <| IO.userError "Signed transaction differs from the Lean-approved transaction"
  let some m := parseMessage message | throw <| IO.userError "The wallet returned an unreadable transaction"
  let some key := base58Decode32 p.wallet | throw <| IO.userError "Connect a valid Solana wallet"
  let signers := (m.keys.extract 0 m.numSigners).toList
  let some i := signers.idxOf? key | throw <| IO.userError "Wallet signature is missing"
  if (sigs[i]?.getD #[]).all (· == 0) then throw <| IO.userError "Wallet signature is missing"
  let body := (Json.mkObj [("signedTransaction", signedB64), ("requestId", p.requestId)]).compress
  let r ← fetchJson s!"{jupiter}/execute" (some body) (← jupiterHeaders)
  return { status := str r "status", signature := str r "signature", error := str r "error" }

/-! ## Launch check -/

structure LaunchInput where
  name : String := "Sample coin"
  ticker : String := "SMPL"
  virtualSol : String := "30"
  virtualTokens : String := "1073"
  curveSupply : String := "793.1"
  poolReserve : String := "279.9"
  feeBps : String := "100"
  graduationSol : String := "80"
  buySol : String := "0.5"

def label (s : String) (n : Nat) : String :=
  (String.ofList (s.toList.filter fun c => c.isAlphanum || c == ' ' || c == '.' || c == '_' || c == '-')).trimAscii.toString.take n |>.toString

def certificate (name ticker : String) (l : Launch.Launch) : String :=
  let title := (if name.isEmpty then "Unnamed" else name) ++ (if ticker.isEmpty then "" else s!" ({ticker})")
  s!"import Bound.Launch
open Bound.Launch

/-- {title}: a launch on the LeanPad curve. -/
def launch : Launch :=
  \{ virtualSol := {l.virtualSol}, virtualTokens := {l.virtualTokens}, curveSupply := {l.curveSupply},
    poolReserve := {l.poolReserve}, feeBps := {l.feeBps}, graduationSol := {l.graduationSol} }

/-- Lean works out that the numbers are stated well. -/
theorem stated : launch.Valid := by decide

/-- So every promise in `Bound.Launch.Promises` holds for this coin. -/
theorem proven : Promises launch := bound launch stated

#print axioms proven
"

structure LaunchResult where
  input : LaunchInput
  launch : Launch.Launch
  checks : List Bool
  valid : Bool
  certified : Bool
  axioms : List String
  certificate : String
  output : String
  buy : Nat
  openPrice : Nat
  firstOut : Nat
  buys : Nat
  final : Launch.State
  pool : Launch.State
  lastPrice : Nat
  poolPrice : Nat

initialize compiledRef : IO.Ref (Std.HashMap String (Bool × List String × String)) ← IO.mkRef {}
/-- One certificate at a time: each Lean check takes a few hundred megabytes. -/
initialize compilingRef : IO.Ref Bool ← IO.mkRef false

/-- Write the certificate to a file and have Lean check it. -/
def compileCertificate (source : String) : IO (Bool × List String × String) := do
  if let some r := (← compiledRef.get)[source]? then return r
  if ← compilingRef.modifyGet (fun b => (b, true)) then
    throw <| IO.userError "Lean is checking another certificate. Try again in a few seconds"
  try
    let dir ← IO.FS.createTempDir
    let file := dir / "Certificate.lean"
    IO.FS.writeFile file source
    let (code, out) ← runLean #[file.toString]
    IO.FS.removeDirAll dir
    let out := (out.replace file.toString "Certificate.lean").trimAscii.toString
    let axioms := match (out.splitOn "'proven' depends on axioms: [").drop 1 |>.head? with
      | some rest => ((rest.splitOn "]").headD "").splitOn "," |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
      | none => []
    let ok := code == 0 && !axioms.isEmpty && !axioms.contains "sorryAx" && (out.splitOn "error").length == 1
    let r := (ok, axioms, out)
    compiledRef.modify (·.insert source r)
    return r
  finally compilingRef.set false

def launchCheck (i : LaunchInput) : IO LaunchResult := do
  let n (s : String) (d : Nat) (what : String) : IO Nat := match parseScaled s d with
    | .ok v => if v ≤ 18446744073709551615 then pure v else throw <| IO.userError s!"{what} must fit in a u64"
    | .error e => throw <| IO.userError s!"{what}: {e}"
  let l : Launch.Launch := { virtualSol := ← n i.virtualSol 9 "Virtual SOL", virtualTokens := ← n i.virtualTokens 12 "Virtual tokens", curveSupply := ← n i.curveSupply 12 "Supply", poolReserve := ← n i.poolReserve 12 "Pool reserve", feeBps := ← n i.feeBps 0 "Fee", graduationSol := ← n i.graduationSol 9 "Graduation SOL" }
  let buy ← n i.buySol 9 "Buy size"
  let name := label i.name 32
  let ticker := (label i.ticker 10).toUpper
  let valid := decide l.Valid
  let s0 := Launch.start l
  let (_, firstOut) := Launch.quoteBuy l s0 buy
  let (s, buys) := if valid then Launch.fillToGraduation l buy 100000 s0 0 else (s0, 0)
  let p := if valid then (Launch.fillAndMigrate l buy).1 else s0
  let source := certificate name ticker l
  let (certified, axioms, output) ← if valid then compileCertificate source else pure (false, [], "")
  return { input := { i with name, ticker }, launch := l, checks := Launch.validChecks l, valid, certified, axioms, certificate := source, output, buy, openPrice := Launch.openPricePerMillion l, firstOut, buys, final := s, pool := p, lastPrice := Launch.pricePerMillion s, poolPrice := Launch.pricePerMillion p }

/-! ## The proof audit and the on-chain report -/

initialize auditRef : IO.Ref (Option Json) ← IO.mkRef none

/-- Lean's audit of every LeanPad theorem, run once and kept. -/
def proofAudit : IO Json := do
  if let some j := ← auditRef.get then return j
  -- A container image runs the audit once at build time, where there is memory for it, and saves it here
  let saved : System.FilePath := "lean/.lake/audit.json"
  let out ← if ← saved.pathExists then IO.FS.readFile saved else pure (← runLean #["--run", "Audit.lean"]).2
  match Json.parse ((out.splitOn "\n").find? (·.startsWith "{") |>.getD "") with
  | .ok j => auditRef.set (some j); pure j
  | .error _ => throw <| IO.userError s!"Proof audit failed: {(out.takeEnd 300).toString}"

def onchainReport (file : String := "report.json") : IO (Option Json) := do
  let path : System.FilePath := "onchain/build" / file
  if !(← path.pathExists) then return none
  return (Json.parse (← IO.FS.readFile path)).toOption

end Bound.Web
