/-
BoundPerp · a perpetual market for Solana, written in Lean 4 and compiled to sBPF by lean-svm.

The numbers follow `Bound.Perp` (lean/Bound/Perp.lean), where every promise about them is a theorem.
This file is the program; LiteSVM tests that it behaves like the model, and `CheckPerpTrace.lean`
replays every instruction through `Bound.Perp.step`.

An LP pool is the other side of every position. Collateral, liquidity and fees are one SPL token with
6 decimals (USDC), held in a vault owned by the market's PDA. Prices come from a Pyth `PriceUpdateV2`
account: the program checks that Pyth's receiver program owns it, that it is a price update and that it
carries the market's feed, then reads the price exactly as `Bound.Perp.PythPrice.oracle` does.

Instructions (tag = ix[0]):
  0 InitMarket  [authority S, market W, pda, mint, vault, tokenProgram]
                bump u8 · feedId [32] · maxLeverage u64 · maintenanceBps u64 · feeBps u64 · maxProfit u64
                · maxConfBps u64 · maxAgeSec u64 · borrowBps u64
  1 Deposit     [lp S, market W, lpAccount W, lpTokens W, vault W, mint, tokenProgram]        amount u64
  2 Withdraw    [lp S, market W, lpAccount W, lpTokens W, vault W, pda, mint, tokenProgram]   shares u64
  3 Open        [trader S, market W, position W, traderTokens W, vault W, mint, tokenProgram, pyth]
                long u8 · size u64 · collateral u64
  4 Close       [trader S W, market W, position W, traderTokens W, vault W, pda, mint, tokenProgram, pyth]
  5 Liquidate   [anyone S W, market W, position W, ownerTokens W, vault W, pda, mint, tokenProgram, pyth]
  6 Claim       [authority S, market W, authorityTokens W, vault W, pda, mint, tokenProgram]

Market account (280 bytes):
  [0] initialized  [1] bump  [2] decimals
  [8..40] authority  [40..72] mint  [72..104] vault  [104..136] Pyth feed id  [136..168] pda ("bprp", market, bump)
  168 maxLeverage · 176 maintenanceBps · 184 feeBps · 192 maxProfit · 200 maxConfBps · 208 maxAgeSec
  216 vault · 224 pool · 232 shares · 240 fees · 248 collateral · 256 reserved · 264 open positions · 272 borrowBps
Position account (112 bytes): [0] initialized [1] long [8..40] market [40..72] owner
  72 size · 80 entry · 88 collateral · 96 reserve · 104 opened at (unix seconds)
LP account (80 bytes): [0] initialized [8..40] market [40..72] owner · 72 shares
-/
import LeanSVM

open LeanSVM
open LeanSVM.Math
open LeanSVM.CPI

namespace BoundPerp

private abbrev tagBprp : UInt32 := 0x70727062 -- "bprp" little-endian

private abbrev mInit      : UInt64 := 0
private abbrev mBump      : UInt64 := 1
private abbrev mDec       : UInt64 := 2
private abbrev mAuthority : UInt64 := 8
private abbrev mMint      : UInt64 := 40
private abbrev mVaultKey  : UInt64 := 72
private abbrev mFeed      : UInt64 := 104
private abbrev mPda       : UInt64 := 136
private abbrev mMaxLev    : UInt64 := 168
private abbrev mMaint     : UInt64 := 176
private abbrev mFee       : UInt64 := 184
private abbrev mMaxProfit : UInt64 := 192
private abbrev mMaxConf   : UInt64 := 200
private abbrev mMaxAge    : UInt64 := 208
private abbrev mVault     : UInt64 := 216
private abbrev mPool      : UInt64 := 224
private abbrev mShares    : UInt64 := 232
private abbrev mFees      : UInt64 := 240
private abbrev mColl      : UInt64 := 248
private abbrev mReserved  : UInt64 := 256
private abbrev mOpen      : UInt64 := 264
private abbrev mBorrow    : UInt64 := 272
private abbrev mSize      : UInt64 := 280

private abbrev pInit   : UInt64 := 0
private abbrev pLong   : UInt64 := 1
private abbrev pMarket : UInt64 := 8
private abbrev pOwner  : UInt64 := 40
private abbrev pSz     : UInt64 := 72
private abbrev pEntry  : UInt64 := 80
private abbrev pColl   : UInt64 := 88
private abbrev pRes    : UInt64 := 96
private abbrev pOpened : UInt64 := 104
private abbrev pSize   : UInt64 := 112

private abbrev lInit   : UInt64 := 0
private abbrev lMarket : UInt64 := 8
private abbrev lOwner  : UInt64 := 40
private abbrev lShares : UInt64 := 72
private abbrev lSize   : UInt64 := 80

/-- Base units in one whole token, as `Bound.Perp.unit`. -/
private abbrev unit : UInt64 := 1000000000
/-- The most a trade pays in fees, as `Bound.Perp.maxFeeBps`. -/
private abbrev maxFeeBps : UInt64 := 100
/-- The highest borrow fee, as `Bound.Perp.maxBorrowBps`, and its denominator `Bound.Perp.borrowScale`. -/
private abbrev maxBorrowBps : UInt64 := 10
private abbrev borrowScale : UInt64 := 36000000

/-- Pyth's receiver program `rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ`, as four little-endian words. -/
private abbrev recvW0 : UInt64 := 0x48a6f752bbfab70c
private abbrev recvW1 : UInt64 := 0x908b019a7d315bbb
private abbrev recvW2 : UInt64 := 0x01fefa744702cb57
private abbrev recvW3 : UInt64 := 0x815838cc98dfc4e6
/-- `sha256("account:PriceUpdateV2")[0..8]`, as `Bound.Perp.pythDiscriminator`. -/
private abbrev pythDisc : UInt64 := 0xcdf47e9d6323f122

private abbrev errMarket   : UInt64 := Err.custom 1
private abbrev errOracle   : UInt64 := Err.custom 2
private abbrev errOpen     : UInt64 := Err.custom 3
private abbrev errHealthy  : UInt64 := Err.custom 4
private abbrev errLiquidity : UInt64 := Err.custom 5
private abbrev errNoFees   : UInt64 := Err.custom 6

/-- `acc * 10^k`, failing on overflow. -/
@[noinline] private def pow10 (k acc : UInt64) : SolanaM UInt64 := do
  if h : k == 0 then return acc
  else
    let next ← checkedMul64 acc 10
    pow10 (k - 1) next
termination_by k.toNat
decreasing_by
  have hne : k.toNat ≠ 0 := by
    intro hz
    have h0 : k = 0 := UInt64.toNat_inj.mp (by rw [hz]; rfl)
    exact h (by rw [h0]; rfl)
  have h1 : (1 : UInt64).toNat = 1 := rfl
  change (k - 1).toNat < k.toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
  omega

/-- `Bound.Perp.toMicro`: Pyth's units to micro-dollars, rounding down, or up for a confidence. -/
@[noinline] private def toMicro (x : UInt64) (expo : UInt32) (up : UInt64) : SolanaM UInt64 := do
  let neg := expo >= 0x80000000
  let mag : UInt64 := if neg then 0x100000000 - expo.toUInt64 else expo.toUInt64
  if !neg then
    let m ← pow10 (mag + 6) 1
    checkedMul64 x m
  else if mag <= 6 then
    let m ← pow10 (6 - mag) 1
    checkedMul64 x m
  else
    let d ← pow10 (mag - 6) 1
    if up == 1 then
      let s ← checkedAdd64 x (d - 1)
      return s / d
    else
      return x / d

/-- Read the oracle a trade sees, as `Bound.Perp.PythPrice.oracle`, into `out`: price, confidence, age, clock. -/
@[noinline] private def readOracle (market pyth : AccountView) (out : Ptr) : SolanaM Unit := do
  let k := AccountView.ownerPtr pyth
  let w0 ← loadU64 k 0
  let w1 ← loadU64 k 8
  let w2 ← loadU64 k 16
  let w3 ← loadU64 k 24
  SolanaM.require (w0 == recvW0 && w1 == recvW1 && w2 == recvW2 && w3 == recvW3) Err.illegalOwner
  let len ← AccountView.dataLen pyth
  SolanaM.require (len >= 102) errOracle
  SolanaM.require ((← AccountView.readDataU64 pyth 0) == pythDisc) errOracle
  let tag ← AccountView.readDataU8 pyth 40
  SolanaM.require (tag <= 1) errOracle
  let o : UInt64 := if tag == 0 then 42 else 41
  SolanaM.require (len >= o + 60) errOracle
  SolanaM.require (← pubkeyEq (AccountView.dataPtr pyth + o) (AccountView.dataPtr market + mFeed)) errOracle
  let raw  ← AccountView.readDataU64 pyth (o + 32)
  let conf ← AccountView.readDataU64 pyth (o + 40)
  let expo ← AccountView.readDataU32 pyth (o + 48)
  let pub  ← AccountView.readDataU64 pyth (o + 52)
  -- Only a fully verified, positive price counts; any other becomes zero, which never trades
  let price ← if tag == 1 && raw != 0 && raw < 0x8000000000000000 then toMicro raw expo 0 else pure 0
  let confMicro ← toMicro conf expo 1
  let clock ← stackAlloc 40
  let rc ← getClock clock
  SolanaM.require (rc == 0) Err.unsupportedSysvar
  let now ← rawLoadU64 (clock + 32)
  let age : UInt64 :=
    if pub >= 0x8000000000000000 then 0xFFFFFFFFFFFFFFFF
    else if now >= pub then now - pub else 0
  storeU64 out 0 price
  storeU64 out 8 confMicro
  storeU64 out 16 age
  -- The clock as a whole number of seconds: a time before 1970 counts as zero
  storeU64 out 24 (if now >= 0x8000000000000000 then 0 else now)

/-- `Bound.Perp.Oracle.ok`: positive, within the confidence band, young enough. -/
@[noinline] private def oracleOk (market : AccountView) (out : Ptr) : SolanaM Bool := do
  let price ← loadU64 out 0
  let conf  ← loadU64 out 8
  let age   ← loadU64 out 16
  let band  ← AccountView.readDataU64 market mMaxConf
  let maxAge ← AccountView.readDataU64 market mMaxAge
  -- conf * 10000 ≤ price * band, which on whole numbers is conf ≤ ⌊price * band / 10000⌋
  let limit ← mulDiv64 price band 10000
  return (price > 0 && conf <= limit && age <= maxAge)

/-- `Bound.Perp.Position.value`: collateral, plus the win up to the cap, less the loss, never below zero. -/
@[noinline] private def valueAt (long size entry col reserve price : UInt64) : SolanaM UInt64 := do
  let nNow ← mulDiv64 size price unit
  let nEntry ← mulDiv64 size entry unit
  let gain : UInt64 := if long == 1 then (if nNow >= nEntry then nNow - nEntry else 0)
    else (if nEntry >= nNow then nEntry - nNow else 0)
  let loss : UInt64 := if long == 1 then (if nEntry >= nNow then nEntry - nNow else 0)
    else (if nNow >= nEntry then nNow - nEntry else 0)
  let capped := if gain <= reserve then gain else reserve
  let top ← checkedAdd64 col capped
  return (if top >= loss then top - loss else 0)

/-- `Bound.Perp.Position.worth`: the value less the borrow fee for the time held, never below zero. -/
@[noinline] private def worthAt (market position : AccountView) (value now : UInt64) : SolanaM UInt64 := do
  let size   ← AccountView.readDataU64 position pSz
  let entry  ← AccountView.readDataU64 position pEntry
  let opened ← AccountView.readDataU64 position pOpened
  let rate   ← AccountView.readDataU64 market mBorrow
  let nEntry ← mulDiv64 size entry unit
  let held : UInt64 := if now >= opened then now - opened else 0
  let perScale ← checkedMul64 rate held
  let borrow ← mulDiv64 nEntry perScale borrowScale
  return (if value >= borrow then value - borrow else 0)

/-- The market account is this program's, the right size and initialized. -/
@[inline] private def requireMarket (market : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable market) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr market) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen market) == mSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 market mInit) == 1) Err.uninitializedAccount

/-- The vault, PDA and mint are the market's own. -/
@[inline] private def requireVault (market vault mint : AccountView) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.dataPtr market + mVaultKey) (AccountView.keyPtr vault)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr market + mMint) (AccountView.keyPtr mint)) Err.invalidAccountData

/-- An open position of this market. -/
@[inline] private def requirePosition (market position : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable position) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr position) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen position) == pSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 position pInit) == 1) Err.uninitializedAccount
  SolanaM.require (← pubkeyEq (AccountView.dataPtr position + pMarket) (AccountView.keyPtr market)) Err.invalidAccountData

@[noinline] private def handleInit (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 90) Err.invalidInstructionData
  let authority := a0
  let market  ← AccountView.nextCursor authority
  let pdaAuth ← AccountView.nextCursor market
  let mint    ← AccountView.nextCursor pdaAuth
  let vault   ← AccountView.nextCursor mint
  let tokProg ← AccountView.nextCursor vault
  SolanaM.require (← AccountView.isSigner authority) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable market) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr market) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen market) == mSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 market mInit) == 0) Err.accountAlreadyInitialized
  checkTokenProg tokProg

  let bump    ← loadU8  ixPtr 1
  let maxLev  ← loadU64 ixPtr 34
  let maint   ← loadU64 ixPtr 42
  let fee     ← loadU64 ixPtr 50
  let profit  ← loadU64 ixPtr 58
  let band    ← loadU64 ixPtr 66
  let maxAge  ← loadU64 ixPtr 74
  let borrow  ← loadU64 ixPtr 82
  -- `Bound.Perp.Market.Valid`, condition by condition
  SolanaM.require (maxLev >= 1 && maxLev <= 100 && fee <= maxFeeBps && maint > 0 && maint <= 10000) errMarket
  SolanaM.require (maint * maxLev < 10000) errMarket
  SolanaM.require (profit >= 1 && profit <= 100 && band <= 1000 && maxAge > 0 && maxAge <= 300) errMarket
  SolanaM.require (borrow <= maxBorrowBps) errMarket

  -- The PDA is the market's: ["bprp", market, bump]
  let pdaBuf ← stackAlloc 104
  let _ ← writePdaSigner3 pdaBuf tagBprp (AccountView.keyPtr market) bump
  let derived := pdaBuf + 72
  let rc ← createProgramAddress (pdaBuf + 8) 3 progId derived
  SolanaM.require (rc == 0) Err.invalidSeeds
  SolanaM.require (← pubkeyEq derived (AccountView.keyPtr pdaAuth)) Err.invalidSeeds

  -- A plain SPL mint with 6 decimals, as the model's micro-dollars
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mint) (AccountView.keyPtr tokProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mint) == 82) errMarket
  SolanaM.require ((← AccountView.readDataU8 mint 45) == 1) errMarket
  let dec ← AccountView.readDataU8 mint 44
  SolanaM.require (dec == 6) errMarket

  -- The vault: this mint, held by the PDA, empty
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) (AccountView.keyPtr tokProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vault) == 165) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault) (AccountView.keyPtr mint)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault + 32) (AccountView.keyPtr pdaAuth)) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 vault 64) == 0) Err.invalidAccountData

  zeroWords (AccountView.dataPtr market) 0 (mSize >>> 3)
  AccountView.writeDataU8 market mInit 1
  AccountView.writeDataU8 market mBump bump
  AccountView.writeDataU8 market mDec dec
  pubkeyCopy (AccountView.dataPtr market + mAuthority) (AccountView.keyPtr authority)
  pubkeyCopy (AccountView.dataPtr market + mMint) (AccountView.keyPtr mint)
  pubkeyCopy (AccountView.dataPtr market + mVaultKey) (AccountView.keyPtr vault)
  pubkeyCopy (AccountView.dataPtr market + mFeed) (ixPtr + 2)
  pubkeyCopy (AccountView.dataPtr market + mPda) (AccountView.keyPtr pdaAuth)
  AccountView.writeDataU64 market mMaxLev maxLev
  AccountView.writeDataU64 market mMaint maint
  AccountView.writeDataU64 market mFee fee
  AccountView.writeDataU64 market mMaxProfit profit
  AccountView.writeDataU64 market mMaxConf band
  AccountView.writeDataU64 market mMaxAge maxAge
  AccountView.writeDataU64 market mBorrow borrow

@[noinline] private def handleDeposit (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 9) Err.invalidInstructionData
  let lp       := a0
  let market   ← AccountView.nextCursor lp
  let lpAcc    ← AccountView.nextCursor market
  let lpTokens ← AccountView.nextCursor lpAcc
  let vault    ← AccountView.nextCursor lpTokens
  let mint     ← AccountView.nextCursor vault
  let tokProg  ← AccountView.nextCursor mint
  SolanaM.require (← AccountView.isSigner lp) Err.missingRequiredSignature
  requireMarket market progId
  checkTokenProg tokProg
  requireVault market vault mint
  SolanaM.require (← AccountView.isWritable lpAcc) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr lpAcc) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen lpAcc) == lSize) Err.invalidAccountData
  if (← AccountView.readDataU8 lpAcc lInit) == 0 then
    zeroWords (AccountView.dataPtr lpAcc) 0 (lSize >>> 3)
    AccountView.writeDataU8 lpAcc lInit 1
    pubkeyCopy (AccountView.dataPtr lpAcc + lMarket) (AccountView.keyPtr market)
    pubkeyCopy (AccountView.dataPtr lpAcc + lOwner) (AccountView.keyPtr lp)
  SolanaM.require (← pubkeyEq (AccountView.dataPtr lpAcc + lMarket) (AccountView.keyPtr market)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr lpAcc + lOwner) (AccountView.keyPtr lp)) Err.invalidArgument

  let amount ← loadU64 ixPtr 1
  let vaultBal ← AccountView.readDataU64 market mVault
  let pool   ← AccountView.readDataU64 market mPool
  let shares ← AccountView.readDataU64 market mShares
  -- `Bound.Perp.step (.deposit amount)`
  SolanaM.require (amount > 0 && (shares == 0 || pool > 0)) errLiquidity
  let minted ← if shares == 0 then pure amount else mulDiv64 amount shares pool
  SolanaM.require (minted > 0) errLiquidity
  let newVault  ← checkedAdd64 vaultBal amount
  let newPool   ← checkedAdd64 pool amount
  let newShares ← checkedAdd64 shares minted
  let mine ← AccountView.readDataU64 lpAcc lShares
  let newMine ← checkedAdd64 mine minted

  let dec ← AccountView.readDataU8 market mDec
  tokenTransferChecked tokProg lpTokens mint vault lp amount dec
  AccountView.writeDataU64 market mVault newVault
  AccountView.writeDataU64 market mPool newPool
  AccountView.writeDataU64 market mShares newShares
  AccountView.writeDataU64 lpAcc lShares newMine

@[noinline] private def handleWithdraw (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 9) Err.invalidInstructionData
  let lp       := a0
  let market   ← AccountView.nextCursor lp
  let lpAcc    ← AccountView.nextCursor market
  let lpTokens ← AccountView.nextCursor lpAcc
  let vault    ← AccountView.nextCursor lpTokens
  let pdaAuth  ← AccountView.nextCursor vault
  let mint     ← AccountView.nextCursor pdaAuth
  let tokProg  ← AccountView.nextCursor mint
  SolanaM.require (← AccountView.isSigner lp) Err.missingRequiredSignature
  requireMarket market progId
  checkTokenProg tokProg
  requireVault market vault mint
  SolanaM.require (← pubkeyEq (AccountView.dataPtr market + mPda) (AccountView.keyPtr pdaAuth)) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable lpAcc) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr lpAcc) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen lpAcc) == lSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 lpAcc lInit) == 1) Err.uninitializedAccount
  SolanaM.require (← pubkeyEq (AccountView.dataPtr lpAcc + lMarket) (AccountView.keyPtr market)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr lpAcc + lOwner) (AccountView.keyPtr lp)) Err.invalidArgument

  let sh ← loadU64 ixPtr 1
  let mine ← AccountView.readDataU64 lpAcc lShares
  SolanaM.require (sh <= mine) Err.insufficientFunds
  let vaultBal ← AccountView.readDataU64 market mVault
  let pool     ← AccountView.readDataU64 market mPool
  let shares   ← AccountView.readDataU64 market mShares
  let reserved ← AccountView.readDataU64 market mReserved
  -- `Bound.Perp.step (.withdraw sh)`: never into liquidity reserved for open positions
  SolanaM.require (sh > 0 && sh <= shares) errLiquidity
  let amount ← mulDiv64 sh pool shares
  let need ← checkedAdd64 reserved amount
  SolanaM.require (need <= pool) errLiquidity

  if amount > 0 then
    let dec  ← AccountView.readDataU8 market mDec
    let bump ← AccountView.readDataU8 market mBump
    tokenTransferCheckedSigned tokProg vault mint lpTokens pdaAuth amount dec tagBprp (AccountView.keyPtr market) bump
  AccountView.writeDataU64 market mVault (vaultBal - amount)
  AccountView.writeDataU64 market mPool (pool - amount)
  AccountView.writeDataU64 market mShares (shares - sh)
  AccountView.writeDataU64 lpAcc lShares (mine - sh)

@[noinline] private def handleOpen (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 18) Err.invalidInstructionData
  let trader   := a0
  let market   ← AccountView.nextCursor trader
  let position ← AccountView.nextCursor market
  let tokens   ← AccountView.nextCursor position
  let vault    ← AccountView.nextCursor tokens
  let mint     ← AccountView.nextCursor vault
  let tokProg  ← AccountView.nextCursor mint
  let pyth     ← AccountView.nextCursor tokProg
  SolanaM.require (← AccountView.isSigner trader) Err.missingRequiredSignature
  requireMarket market progId
  checkTokenProg tokProg
  requireVault market vault mint
  SolanaM.require (← AccountView.isWritable position) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr position) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen position) == pSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 position pInit) == 0) Err.accountAlreadyInitialized

  let longByte ← loadU8 ixPtr 1
  let long : UInt64 := if longByte == 1 then 1 else 0
  let size ← loadU64 ixPtr 2
  let c    ← loadU64 ixPtr 10
  let orc ← stackAlloc 32
  readOracle market pyth orc
  let ok ← oracleOk market orc
  let price ← loadU64 orc 0

  let maxLev   ← AccountView.readDataU64 market mMaxLev
  let feeBps   ← AccountView.readDataU64 market mFee
  let profit   ← AccountView.readDataU64 market mMaxProfit
  let vaultBal ← AccountView.readDataU64 market mVault
  let pool     ← AccountView.readDataU64 market mPool
  let fees     ← AccountView.readDataU64 market mFees
  let coll     ← AccountView.readDataU64 market mColl
  let reserved ← AccountView.readDataU64 market mReserved
  let count    ← AccountView.readDataU64 market mOpen
  -- `Bound.Perp.openChecks`, all five
  SolanaM.require ok errOracle
  let notional ← mulDiv64 size price unit
  let fee ← mulDiv64 notional feeBps 10000
  SolanaM.require (notional > 0 && fee < c) errOpen
  let col := c - fee
  let cap ← checkedMul64 maxLev col
  SolanaM.require (notional <= cap) errOpen
  let reserve ← checkedMul64 profit col
  let need ← checkedAdd64 reserved reserve
  SolanaM.require (need <= pool) errLiquidity

  let dec ← AccountView.readDataU8 market mDec
  tokenTransferChecked tokProg tokens mint vault trader c dec
  AccountView.writeDataU64 market mVault (← checkedAdd64 vaultBal c)
  AccountView.writeDataU64 market mFees (← checkedAdd64 fees fee)
  AccountView.writeDataU64 market mColl (← checkedAdd64 coll col)
  AccountView.writeDataU64 market mReserved need
  AccountView.writeDataU64 market mOpen (count + 1)
  zeroWords (AccountView.dataPtr position) 0 (pSize >>> 3)
  AccountView.writeDataU8 position pInit 1
  AccountView.writeDataU8 position pLong long.toUInt8
  pubkeyCopy (AccountView.dataPtr position + pMarket) (AccountView.keyPtr market)
  pubkeyCopy (AccountView.dataPtr position + pOwner) (AccountView.keyPtr trader)
  AccountView.writeDataU64 position pSz size
  AccountView.writeDataU64 position pEntry price
  AccountView.writeDataU64 position pColl col
  AccountView.writeDataU64 position pRes reserve
  AccountView.writeDataU64 position pOpened (← loadU64 orc 24)

/-- `Bound.Perp.settle`: the pool takes the collateral and pays what the position is worth less the close fee to `dest`.
    The position account is closed and its rent goes to `closer`. -/
@[noinline] private def settle (market position closer dest vault pdaAuth mint tokProg : AccountView) (price value : UInt64) :
    SolanaM Unit := do
  let size  ← AccountView.readDataU64 position pSz
  let col   ← AccountView.readDataU64 position pColl
  let res   ← AccountView.readDataU64 position pRes
  let feeBps ← AccountView.readDataU64 market mFee
  let nNow ← mulDiv64 size price unit
  let fee ← mulDiv64 nNow feeBps 10000
  let taken := if fee <= value then fee else value
  let payout := value - taken
  let vaultBal ← AccountView.readDataU64 market mVault
  let pool     ← AccountView.readDataU64 market mPool
  let fees     ← AccountView.readDataU64 market mFees
  let coll     ← AccountView.readDataU64 market mColl
  let reserved ← AccountView.readDataU64 market mReserved
  let count    ← AccountView.readDataU64 market mOpen
  let grown ← checkedAdd64 pool col
  let newPool ← checkedSub64 grown value
  let newVault ← checkedSub64 vaultBal payout
  if payout > 0 then
    let dec  ← AccountView.readDataU8 market mDec
    let bump ← AccountView.readDataU8 market mBump
    tokenTransferCheckedSigned tokProg vault mint dest pdaAuth payout dec tagBprp (AccountView.keyPtr market) bump
  AccountView.writeDataU64 market mVault newVault
  AccountView.writeDataU64 market mPool newPool
  AccountView.writeDataU64 market mFees (← checkedAdd64 fees taken)
  AccountView.writeDataU64 market mColl (← checkedSub64 coll col)
  AccountView.writeDataU64 market mReserved (← checkedSub64 reserved res)
  AccountView.writeDataU64 market mOpen (← checkedSub64 count 1)
  zeroWords (AccountView.dataPtr position) 0 (pSize >>> 3)
  let rent ← AccountView.lamports position
  let closerLam ← AccountView.lamports closer
  AccountView.setLamports closer (← checkedAdd64 closerLam rent)
  AccountView.setLamports position 0

/-- The position's value at the oracle price, after checking the oracle and the accounts both settlements share. -/
@[noinline] private def prepareSettle (market position pyth vault pdaAuth mint tokProg : AccountView) (progId out : Ptr) :
    SolanaM Bool := do
  requireMarket market progId
  checkTokenProg tokProg
  requireVault market vault mint
  SolanaM.require (← pubkeyEq (AccountView.dataPtr market + mPda) (AccountView.keyPtr pdaAuth)) Err.invalidAccountData
  requirePosition market position progId
  readOracle market pyth out
  oracleOk market out

@[noinline] private def handleClose (a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let trader   := a0
  let market   ← AccountView.nextCursor trader
  let position ← AccountView.nextCursor market
  let tokens   ← AccountView.nextCursor position
  let vault    ← AccountView.nextCursor tokens
  let pdaAuth  ← AccountView.nextCursor vault
  let mint     ← AccountView.nextCursor pdaAuth
  let tokProg  ← AccountView.nextCursor mint
  let pyth     ← AccountView.nextCursor tokProg
  SolanaM.require (← AccountView.isSigner trader) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable trader) Err.invalidAccountData
  let orc ← stackAlloc 32
  let ok ← prepareSettle market position pyth vault pdaAuth mint tokProg progId orc
  SolanaM.require (← pubkeyEq (AccountView.dataPtr position + pOwner) (AccountView.keyPtr trader)) Err.invalidArgument
  -- `Bound.Perp.step (.close i o)`: any good oracle price
  SolanaM.require ok errOracle
  let price ← loadU64 orc 0
  let long  ← AccountView.readDataU8 position pLong
  let value ← valueAt long.toUInt64 (← AccountView.readDataU64 position pSz) (← AccountView.readDataU64 position pEntry)
    (← AccountView.readDataU64 position pColl) (← AccountView.readDataU64 position pRes) price
  let worth ← worthAt market position value (← loadU64 orc 24)
  settle market position trader tokens vault pdaAuth mint tokProg price worth

@[noinline] private def handleLiquidate (a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let liquidator := a0
  let market   ← AccountView.nextCursor liquidator
  let position ← AccountView.nextCursor market
  let ownerTok ← AccountView.nextCursor position
  let vault    ← AccountView.nextCursor ownerTok
  let pdaAuth  ← AccountView.nextCursor vault
  let mint     ← AccountView.nextCursor pdaAuth
  let tokProg  ← AccountView.nextCursor mint
  let pyth     ← AccountView.nextCursor tokProg
  SolanaM.require (← AccountView.isSigner liquidator) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable liquidator) Err.invalidAccountData
  let orc ← stackAlloc 32
  let ok ← prepareSettle market position pyth vault pdaAuth mint tokProg progId orc
  -- What the position is worth goes to its owner's token account, as a close would pay
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ownerTok) (AccountView.keyPtr tokProg)) Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.dataPtr ownerTok) (AccountView.keyPtr mint)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr ownerTok + 32) (AccountView.dataPtr position + pOwner)) Err.invalidAccountData
  SolanaM.require ok errOracle
  let price ← loadU64 orc 0
  let long  ← AccountView.readDataU8 position pLong
  let size  ← AccountView.readDataU64 position pSz
  let value ← valueAt long.toUInt64 size (← AccountView.readDataU64 position pEntry)
    (← AccountView.readDataU64 position pColl) (← AccountView.readDataU64 position pRes) price
  let worth ← worthAt market position value (← loadU64 orc 24)
  -- `Bound.Perp.Position.liquidatable`: worth * 10000 < notional * maintenanceBps,
  -- which on whole numbers is worth < ⌈notional * maintenanceBps / 10000⌉
  let nNow ← mulDiv64 size price unit
  let maint ← AccountView.readDataU64 market mMaint
  let margin ← mulDiv64Ceil nNow maint 10000
  SolanaM.require (worth < margin) errHealthy
  settle market position liquidator ownerTok vault pdaAuth mint tokProg price worth

@[noinline] private def handleClaim (a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let authority := a0
  let market  ← AccountView.nextCursor authority
  let dest    ← AccountView.nextCursor market
  let vault   ← AccountView.nextCursor dest
  let pdaAuth ← AccountView.nextCursor vault
  let mint    ← AccountView.nextCursor pdaAuth
  let tokProg ← AccountView.nextCursor mint
  SolanaM.require (← AccountView.isSigner authority) Err.missingRequiredSignature
  requireMarket market progId
  checkTokenProg tokProg
  requireVault market vault mint
  SolanaM.require (← pubkeyEq (AccountView.dataPtr market + mPda) (AccountView.keyPtr pdaAuth)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr market + mAuthority) (AccountView.keyPtr authority)) Err.invalidArgument
  -- `Bound.Perp.step .claim`: only the fees move
  let fees ← AccountView.readDataU64 market mFees
  SolanaM.require (fees > 0) errNoFees
  let vaultBal ← AccountView.readDataU64 market mVault
  let newVault ← checkedSub64 vaultBal fees
  let dec  ← AccountView.readDataU8 market mDec
  let bump ← AccountView.readDataU8 market mBump
  tokenTransferCheckedSigned tokProg vault mint dest pdaAuth fees dec tagBprp (AccountView.keyPtr market) bump
  AccountView.writeDataU64 market mVault newVault
  AccountView.writeDataU64 market mFees 0

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    SolanaM.require (n >= 6) Err.notEnoughAccountKeys
    handleInit a0 progId ix.ptr ix.len
  else if op == 1 then
    SolanaM.require (n >= 7) Err.notEnoughAccountKeys
    handleDeposit a0 progId ix.ptr ix.len
  else if op == 2 then
    SolanaM.require (n >= 8) Err.notEnoughAccountKeys
    handleWithdraw a0 progId ix.ptr ix.len
  else if op == 3 then
    SolanaM.require (n >= 8) Err.notEnoughAccountKeys
    handleOpen a0 progId ix.ptr ix.len
  else if op == 4 then
    SolanaM.require (n >= 9) Err.notEnoughAccountKeys
    handleClose a0 progId
  else if op == 5 then
    SolanaM.require (n >= 9) Err.notEnoughAccountKeys
    handleLiquidate a0 progId
  else if op == 6 then
    SolanaM.require (n >= 7) Err.notEnoughAccountKeys
    handleClaim a0 progId
  else
    SolanaM.fail Err.invalidInstructionData

end BoundPerp
