/-
BoundLaunch · a token launchpad for Solana, written in Lean 4 and compiled to sBPF by lean-svm.

The numbers follow `Bound.Launch` (lean/Bound/Launch.lean), where every promise about them is a theorem.
This file is the program; LiteSVM tests that it behaves like the model.

Two phases. On the curve, trades use virtual reserves until the real SOL reaches the graduation target.
Then the curve locks until anyone sends `Migrate`: the real SOL becomes the pool's SOL reserve, the pool
keeps the tokens that price it at the curve's last price, and every other token the program holds is burned.
The pool is a constant-product pool with no withdraw instruction, so its liquidity is locked for good.

A launch mints the whole supply (curve supply and pool reserve) once and then revokes the mint authority.
The mint must have no freeze authority and no extensions. So every coin launched here passes LeanPad's own
strictest authority rules, by construction.

Instructions (tag = ix[0]):
  0 Launch    [creator S, curve W, pda, mint W, curveAta W, tokenProgram]
              bump u8 · virtualSol u64 · virtualTokens u64 · curveSupply u64 · feeBps u64 · graduationSol u64
              · poolReserve u64
  1 Buy       [buyer S W, curve W, pda, mint, curveAta W, buyerAta W, tokenProgram, systemProgram]
              lamportsIn u64 · minTokensOut u64
  2 Sell      [seller S W, curve W, mint, sellerAta W, curveAta W, tokenProgram]
              tokensIn u64 · minLamportsOut u64
  3 Claim     [creator S W, curve W]
  4 Migrate   [curve W, pda, mint W, curveAta W, tokenProgram]   (anyone may send it)

Curve account (224 bytes, owned by this program):
  [0] initialized  [1] bump  [2] decimals  [3] complete  [4] migrated
  [8..40] mint  [40..72] creator
  72 vSol · 80 vTok · 88 realSol · 96 sold · 104 curveSupply · 112 feeBps · 120 graduationSol · 128 fees · 136 trades
  [144..176] curve token account  [176..208] pda (seeds: "bndl", curve, bump)
  208 poolReserve · 216 burned
After migration vSol and vTok are the pool's real reserves, and vSol = realSol.
-/
import LeanSVM

open LeanSVM
open LeanSVM.Math
open LeanSVM.CPI

namespace BoundLaunch

private abbrev tagBndl : UInt32 := 0x6c646e62 -- "bndl" little-endian

private abbrev cInit     : UInt64 := 0
private abbrev cBump     : UInt64 := 1
private abbrev cDec      : UInt64 := 2
private abbrev cComplete : UInt64 := 3
private abbrev cMigrated : UInt64 := 4
private abbrev cMint     : UInt64 := 8
private abbrev cCreator  : UInt64 := 40
private abbrev cVSol     : UInt64 := 72
private abbrev cVTok     : UInt64 := 80
private abbrev cRSol     : UInt64 := 88
private abbrev cSold     : UInt64 := 96
private abbrev cSupply   : UInt64 := 104
private abbrev cFeeBps   : UInt64 := 112
private abbrev cGradSol  : UInt64 := 120
private abbrev cFees     : UInt64 := 128
private abbrev cTrades   : UInt64 := 136
private abbrev cAta      : UInt64 := 144
private abbrev cPda      : UInt64 := 176
private abbrev cPool     : UInt64 := 208
private abbrev cBurned   : UInt64 := 216
private abbrev cSize     : UInt64 := 224

/-- The most a trade pays in fees, as in `Bound.Launch.maxFeeBps`. -/
private abbrev maxFeeBps : UInt64 := 100

/-- Errors of this program, as custom codes. -/
private abbrev errGraduated : UInt64 := Err.custom 1
private abbrev errSlippage  : UInt64 := Err.custom 2
private abbrev errSoldOut   : UInt64 := Err.custom 3
private abbrev errMint      : UInt64 := Err.custom 4
private abbrev errLaunch    : UInt64 := Err.custom 5
private abbrev errMigrate   : UInt64 := Err.custom 6

/-- SPL Token `SetAuthority(MintTokens, None)` on `mint`, signed by the curve's PDA. -/
@[noinline] private def revokeMintAuthority (tokProg mint pdaAuth : AccountView) (curveKey : Ptr) (bump : UInt8) :
    SolanaM Unit := do
  let buf ← stackAlloc 264
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 184
  let sbuf  := buf + 192
  storeU8 data 0 6 -- SetAuthority
  storeU8 data 1 0 -- AuthorityType::MintTokens
  storeU8 data 2 0 -- None
  writeMeta metas        mint    1 0
  writeMeta (metas + 16) pdaAuth 0 1
  writeAccountInfo infos        mint
  writeAccountInfo (infos + 56) pdaAuth
  writeInstruction buf (AccountView.keyPtr tokProg) metas 2 data 3
  let signers ← writePdaSigner3 sbuf tagBndl curveKey bump
  let rc ← sysInvokeSignedC buf infos 2 signers 1
  SolanaM.require (rc == 0) rc

/-- SPL Token `Burn(amount)` from the curve's token account, signed by the curve's PDA. -/
@[noinline] private def burnSigned (tokProg curveAta mint pdaAuth : AccountView) (amount : UInt64) (curveKey : Ptr)
    (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  let sbuf  := buf + 272
  storeU8  data 0 8 -- Burn
  storeU64 data 1 amount
  writeMeta metas        curveAta 1 0
  writeMeta (metas + 16) mint     1 0
  writeMeta (metas + 32) pdaAuth  0 1
  writeAccountInfo infos         curveAta
  writeAccountInfo (infos + 56)  mint
  writeAccountInfo (infos + 112) pdaAuth
  writeInstruction buf (AccountView.keyPtr tokProg) metas 3 data 9
  let signers ← writePdaSigner3 sbuf tagBndl curveKey bump
  let rc ← sysInvokeSignedC buf infos 3 signers 1
  SolanaM.require (rc == 0) rc

/-- Trading is open: on the curve before graduation, or in the pool after migration. -/
@[inline] private def requireOpen (curve : AccountView) : SolanaM Unit := do
  let complete ← AccountView.readDataU8 curve cComplete
  let migrated ← AccountView.readDataU8 curve cMigrated
  SolanaM.require (complete == 0 || migrated == 1) errGraduated

/-- The curve account is this program's, the right size and launched. -/
@[inline] private def requireCurve (curve : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable curve) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr curve) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen curve) == cSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 curve cInit) == 1) Err.uninitializedAccount

@[noinline] private def handleLaunch (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 50) Err.invalidInstructionData
  let creator  := a0
  let curve    ← AccountView.nextCursor creator
  let pdaAuth  ← AccountView.nextCursor curve
  let mint     ← AccountView.nextCursor pdaAuth
  let curveAta ← AccountView.nextCursor mint
  let tokProg  ← AccountView.nextCursor curveAta

  SolanaM.require (← AccountView.isSigner creator) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable curve) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr curve) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen curve) == cSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 curve cInit) == 0) Err.accountAlreadyInitialized
  checkTokenProg tokProg

  let bump   ← loadU8  ixPtr 1
  let vSol   ← loadU64 ixPtr 2
  let vTok   ← loadU64 ixPtr 10
  let supply ← loadU64 ixPtr 18
  let feeBps ← loadU64 ixPtr 26
  let grad   ← loadU64 ixPtr 34
  let pool   ← loadU64 ixPtr 42
  -- `Bound.Launch.Launch.Valid`, condition by condition, on u64 (decimals are checked with the mint below)
  SolanaM.require (vSol > 0 && supply > 0 && supply < vTok && feeBps <= maxFeeBps && grad > 0) errLaunch
  let _ ← checkedAdd64 vSol grad
  -- the curve can reach its target: grad * (vTok - supply) ≤ vSol * supply
  let need ← mulDiv64Ceil grad (vTok - supply) supply
  SolanaM.require (need <= vSol) errLaunch
  -- the pool can open: vTok ≤ supply + pool, and vSol ≤ grad * (vTok - supply - 1)
  let total ← checkedAdd64 supply pool
  SolanaM.require (vTok <= total && vTok - supply > 1) errLaunch
  let least ← mulDiv64Ceil vSol 1 (vTok - supply - 1)
  SolanaM.require (least <= grad) errLaunch

  -- The PDA is the curve's: ["bndl", curve, bump]
  let pdaBuf ← stackAlloc 104
  let _ ← writePdaSigner3 pdaBuf tagBndl (AccountView.keyPtr curve) bump
  let derived := pdaBuf + 72
  let rc ← createProgramAddress (pdaBuf + 8) 3 progId derived
  SolanaM.require (rc == 0) Err.invalidSeeds
  SolanaM.require (← pubkeyEq derived (AccountView.keyPtr pdaAuth)) Err.invalidSeeds

  -- A plain SPL mint: no extensions, minted by the PDA, never minted before, nobody can freeze
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mint) (AccountView.keyPtr tokProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mint) == 82) errMint
  SolanaM.require ((← AccountView.readDataU32 mint 0) == 1) errMint
  SolanaM.require (← pubkeyEq (AccountView.dataPtr mint + 4) (AccountView.keyPtr pdaAuth)) errMint
  SolanaM.require ((← AccountView.readDataU64 mint 36) == 0) errMint
  SolanaM.require ((← AccountView.readDataU32 mint 46) == 0) errMint
  let dec ← AccountView.readDataU8 mint 44
  SolanaM.require (dec <= 9) errLaunch

  -- The curve's token account: this mint, held by the PDA
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr curveAta) (AccountView.keyPtr tokProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen curveAta) == 165) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr curveAta) (AccountView.keyPtr mint)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr curveAta + 32) (AccountView.keyPtr pdaAuth)) Err.invalidAccountData

  zeroWords (AccountView.dataPtr curve) 0 (cSize >>> 3)
  AccountView.writeDataU8  curve cInit 1
  AccountView.writeDataU8  curve cBump bump
  AccountView.writeDataU8  curve cDec dec
  pubkeyCopy (AccountView.dataPtr curve + cMint) (AccountView.keyPtr mint)
  pubkeyCopy (AccountView.dataPtr curve + cCreator) (AccountView.keyPtr creator)
  pubkeyCopy (AccountView.dataPtr curve + cAta) (AccountView.keyPtr curveAta)
  pubkeyCopy (AccountView.dataPtr curve + cPda) (AccountView.keyPtr pdaAuth)
  AccountView.writeDataU64 curve cVSol vSol
  AccountView.writeDataU64 curve cVTok vTok
  AccountView.writeDataU64 curve cSupply supply
  AccountView.writeDataU64 curve cFeeBps feeBps
  AccountView.writeDataU64 curve cGradSol grad
  AccountView.writeDataU64 curve cPool pool

  -- Mint the whole supply once, then nobody can mint again
  tokenMintToSigned tokProg mint curveAta pdaAuth total tagBndl (AccountView.keyPtr curve) bump
  revokeMintAuthority tokProg mint pdaAuth (AccountView.keyPtr curve) bump

@[noinline] private def handleBuy (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 17) Err.invalidInstructionData
  let buyer    := a0
  let curve    ← AccountView.nextCursor buyer
  let pdaAuth  ← AccountView.nextCursor curve
  let mint     ← AccountView.nextCursor pdaAuth
  let curveAta ← AccountView.nextCursor mint
  let buyerAta ← AccountView.nextCursor curveAta
  let tokProg  ← AccountView.nextCursor buyerAta
  let sysProg  ← AccountView.nextCursor tokProg

  SolanaM.require (← AccountView.isSigner buyer) Err.missingRequiredSignature
  requireCurve curve progId
  checkTokenProg tokProg
  checkSystemProg sysProg
  SolanaM.require (← pubkeyEq (AccountView.dataPtr curve + cMint) (AccountView.keyPtr mint)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr curve + cAta) (AccountView.keyPtr curveAta)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr curve + cPda) (AccountView.keyPtr pdaAuth)) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr buyer) (AccountView.keyPtr curve))) Err.invalidArgument
  requireOpen curve

  let lamportsIn ← loadU64 ixPtr 1
  let minOut     ← loadU64 ixPtr 9
  SolanaM.require (lamportsIn > 0) Err.invalidArgument

  let vSol   ← AccountView.readDataU64 curve cVSol
  let vTok   ← AccountView.readDataU64 curve cVTok
  let rSol   ← AccountView.readDataU64 curve cRSol
  let sold   ← AccountView.readDataU64 curve cSold
  let supply ← AccountView.readDataU64 curve cSupply
  let feeBps ← AccountView.readDataU64 curve cFeeBps
  let grad   ← AccountView.readDataU64 curve cGradSol
  let fees   ← AccountView.readDataU64 curve cFees
  let trades ← AccountView.readDataU64 curve cTrades

  -- `Bound.Launch.step (.buy lamportsIn minOut)`
  let fee ← mulDiv64 lamportsIn feeBps 10000
  let net := lamportsIn - fee
  let newVSol ← checkedAdd64 vSol net
  let out ← mulDiv64 net vTok newVSol
  SolanaM.require (out > 0 && out >= minOut) errSlippage
  SolanaM.require (out < vTok) errSoldOut
  let newSold ← checkedAdd64 sold out
  let migrated ← AccountView.readDataU8 curve cMigrated
  SolanaM.require (migrated == 1 || newSold <= supply) errSoldOut
  let newRSol ← checkedAdd64 rSol net
  let newFees ← checkedAdd64 fees fee

  systemTransfer sysProg buyer curve lamportsIn
  let bump ← AccountView.readDataU8 curve cBump
  let dec  ← AccountView.readDataU8 curve cDec
  tokenTransferCheckedSigned tokProg curveAta mint buyerAta pdaAuth out dec tagBndl (AccountView.keyPtr curve) bump

  AccountView.writeDataU64 curve cVSol newVSol
  AccountView.writeDataU64 curve cVTok (vTok - out)
  AccountView.writeDataU64 curve cRSol newRSol
  AccountView.writeDataU64 curve cSold newSold
  AccountView.writeDataU64 curve cFees newFees
  AccountView.writeDataU64 curve cTrades (trades + 1)
  if newRSol >= grad then
    AccountView.writeDataU8 curve cComplete 1

@[noinline] private def handleSell (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 17) Err.invalidInstructionData
  let seller    := a0
  let curve     ← AccountView.nextCursor seller
  let mint      ← AccountView.nextCursor curve
  let sellerAta ← AccountView.nextCursor mint
  let curveAta  ← AccountView.nextCursor sellerAta
  let tokProg   ← AccountView.nextCursor curveAta

  SolanaM.require (← AccountView.isSigner seller) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable seller) Err.invalidAccountData
  requireCurve curve progId
  checkTokenProg tokProg
  SolanaM.require (← pubkeyEq (AccountView.dataPtr curve + cMint) (AccountView.keyPtr mint)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr curve + cAta) (AccountView.keyPtr curveAta)) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr seller) (AccountView.keyPtr curve))) Err.invalidArgument
  requireOpen curve

  let tokensIn ← loadU64 ixPtr 1
  let minOut   ← loadU64 ixPtr 9
  SolanaM.require (tokensIn > 0) Err.invalidArgument

  let vSol   ← AccountView.readDataU64 curve cVSol
  let vTok   ← AccountView.readDataU64 curve cVTok
  let rSol   ← AccountView.readDataU64 curve cRSol
  let sold   ← AccountView.readDataU64 curve cSold
  let feeBps ← AccountView.readDataU64 curve cFeeBps
  let fees   ← AccountView.readDataU64 curve cFees
  let trades ← AccountView.readDataU64 curve cTrades

  -- `Bound.Launch.step (.sell tokensIn minOut)`
  SolanaM.require (tokensIn <= sold) Err.insufficientFunds
  let newVTok ← checkedAdd64 vTok tokensIn
  let gross ← mulDiv64 tokensIn vSol newVTok
  SolanaM.require (gross <= rSol && gross < vSol) Err.insufficientFunds
  let fee ← mulDiv64 gross feeBps 10000
  let net := gross - fee
  SolanaM.require (net > 0 && net >= minOut) errSlippage
  let newFees ← checkedAdd64 fees fee

  let dec ← AccountView.readDataU8 curve cDec
  tokenTransferChecked tokProg sellerAta mint curveAta seller tokensIn dec

  let curveLam ← AccountView.lamports curve
  let newCurveLam ← checkedSub64 curveLam net Err.insufficientFunds
  let sellerLam ← AccountView.lamports seller
  let newSellerLam ← checkedAdd64 sellerLam net
  AccountView.setLamports curve newCurveLam
  AccountView.setLamports seller newSellerLam

  AccountView.writeDataU64 curve cVSol (vSol - gross)
  AccountView.writeDataU64 curve cVTok newVTok
  AccountView.writeDataU64 curve cRSol (rSol - gross)
  AccountView.writeDataU64 curve cSold (sold - tokensIn)
  AccountView.writeDataU64 curve cFees newFees
  AccountView.writeDataU64 curve cTrades (trades + 1)

@[noinline] private def handleClaim (a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let creator := a0
  let curve ← AccountView.nextCursor creator
  SolanaM.require (← AccountView.isSigner creator) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable creator) Err.invalidAccountData
  requireCurve curve progId
  SolanaM.require (← pubkeyEq (AccountView.dataPtr curve + cCreator) (AccountView.keyPtr creator)) Err.invalidArgument

  -- `Bound.Launch.step .claim`: only the fees move; the reserve stays
  let fees ← AccountView.readDataU64 curve cFees
  let curveLam ← AccountView.lamports curve
  let newCurveLam ← checkedSub64 curveLam fees Err.insufficientFunds
  let creatorLam ← AccountView.lamports creator
  let newCreatorLam ← checkedAdd64 creatorLam fees
  AccountView.setLamports curve newCurveLam
  AccountView.setLamports creator newCreatorLam
  AccountView.writeDataU64 curve cFees 0

@[noinline] private def handleMigrate (a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let curve    := a0
  let pdaAuth  ← AccountView.nextCursor curve
  let mint     ← AccountView.nextCursor pdaAuth
  let curveAta ← AccountView.nextCursor mint
  let tokProg  ← AccountView.nextCursor curveAta
  requireCurve curve progId
  checkTokenProg tokProg
  SolanaM.require (← pubkeyEq (AccountView.dataPtr curve + cMint) (AccountView.keyPtr mint)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr curve + cAta) (AccountView.keyPtr curveAta)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr curve + cPda) (AccountView.keyPtr pdaAuth)) Err.invalidAccountData

  let vSol   ← AccountView.readDataU64 curve cVSol
  let vTok   ← AccountView.readDataU64 curve cVTok
  let rSol   ← AccountView.readDataU64 curve cRSol
  let sold   ← AccountView.readDataU64 curve cSold
  let supply ← AccountView.readDataU64 curve cSupply
  let pool   ← AccountView.readDataU64 curve cPool
  let burned ← AccountView.readDataU64 curve cBurned

  -- `Bound.Launch.step .migrate`: held is what the curve's state says it holds, so donated tokens change nothing
  SolanaM.require ((← AccountView.readDataU8 curve cComplete) == 1) errMigrate
  SolanaM.require ((← AccountView.readDataU8 curve cMigrated) == 0) errMigrate
  let held := supply + pool - sold - burned
  let tokens ← mulDiv64 rSol vTok vSol
  SolanaM.require (tokens > 0 && tokens <= held && rSol > 0) errMigrate

  let extra := held - tokens
  if extra > 0 then
    let bump ← AccountView.readDataU8 curve cBump
    burnSigned tokProg curveAta mint pdaAuth extra (AccountView.keyPtr curve) bump

  AccountView.writeDataU64 curve cVSol rSol
  AccountView.writeDataU64 curve cVTok tokens
  AccountView.writeDataU64 curve cBurned (burned + extra)
  AccountView.writeDataU8  curve cMigrated 1

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    SolanaM.require (n >= 6) Err.notEnoughAccountKeys
    handleLaunch a0 progId ix.ptr ix.len
  else if op == 1 then
    SolanaM.require (n >= 8) Err.notEnoughAccountKeys
    handleBuy a0 progId ix.ptr ix.len
  else if op == 2 then
    SolanaM.require (n >= 6) Err.notEnoughAccountKeys
    handleSell a0 progId ix.ptr ix.len
  else if op == 3 then
    SolanaM.require (n >= 2) Err.notEnoughAccountKeys
    handleClaim a0 progId
  else if op == 4 then
    SolanaM.require (n >= 5) Err.notEnoughAccountKeys
    handleMigrate a0 progId
  else
    SolanaM.fail Err.invalidInstructionData

end BoundLaunch
