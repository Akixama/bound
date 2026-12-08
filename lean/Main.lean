import Bound.Trade
import Bound.Mint
import Bound.TxCheck
import Bound.Curve
import Bound.Launch

def flag (s : String) : Bool := s == "1"

def natural (s : String) : IO Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw <| IO.userError "Expected a natural number"

def decision (args : List String) : IO String := do
  match args with
  | ["mint", token2022, hex] =>
    match Bound.decodeMintHex (flag token2022) hex with
    | none => pure "invalid"
    | some decoded =>
      pure s!"{decoded.facts.mintAuthorityActive},{decoded.facts.freezeAuthorityActive},{decoded.facts.extensionsAssessed},{decoded.supply},{decoded.decimals},{String.intercalate ";" (decoded.extensionTypes.map toString)}"
  | [mode, blockMint, blockFreeze, blockUnassessed,
      mintActive, freezeActive, assessed,
      maxSpend, maxSlippage, maxFee, minLiquidity,
      spend, expectedOutput, guaranteedOutput, quotedFee, requestedSlippage,
      reportedLiquidity, mintMatches, takerMatches, transactionPresent] =>
    if mode != "trade" && mode != "quote" then
      throw <| IO.userError "Unknown decision mode"
    let ap : Bound.AuthorityPolicy := {
      blockMintAuthority := flag blockMint
      blockFreezeAuthority := flag blockFreeze
      blockUnassessedExtensions := flag blockUnassessed
    }
    let facts : Bound.MintFacts := {
      mintAuthorityActive := flag mintActive
      freezeAuthorityActive := flag freezeActive
      extensionsAssessed := flag assessed
    }
    let limits : Bound.TradeLimits := {
      maxSpend := ← natural maxSpend
      maxSlippageBps := ← natural maxSlippage
      maxFeeBps := ← natural maxFee
      minLiquidityUsd := ← natural minLiquidity
    }
    let quote : Bound.TradeQuote := {
      spend := ← natural spend
      expectedOutput := ← natural expectedOutput
      guaranteedOutput := ← natural guaranteedOutput
      quotedFeeBps := ← natural quotedFee
      requestedSlippageBps := ← natural requestedSlippage
      reportedLiquidityUsd := ← natural reportedLiquidity
      mintMatches := flag mintMatches
      takerMatches := flag takerMatches
      transactionPresent := flag transactionPresent
    }
    let approved := if mode == "trade" then
      Bound.tradeAllowed ap facts limits quote
    else Bound.quoteWithinLimits ap facts limits quote
    pure s!"{approved},{Bound.authorityGate ap facts},{Bound.spendAllowed limits quote},{Bound.slippageAllowed limits quote},{Bound.feeAllowed limits quote},{Bound.liquidityAllowed limits quote},{quote.mintMatches},{quote.takerMatches},{quote.transactionPresent},{Bound.minimumOutput quote}"
  | ["gate", blockMint, blockFreeze, blockUnassessed, mintActive, freezeActive, assessed,
      liquidityUsd, minLiquidityUsd] =>
    let p : Bound.AuthorityPolicy := {
      blockMintAuthority := flag blockMint
      blockFreezeAuthority := flag blockFreeze
      blockUnassessedExtensions := flag blockUnassessed
    }
    let f : Bound.MintFacts := {
      mintAuthorityActive := flag mintActive
      freezeAuthorityActive := flag freezeActive
      extensionsAssessed := flag assessed
    }
    let liquidity ← natural liquidityUsd
    let minimum ← natural minLiquidityUsd
    pure s!"{Bound.mintAllowed p f},{Bound.freezeAllowed p f},{Bound.extensionsAllowed p f},{Bound.authorityGate p f},{Bound.marketAllowed minimum liquidity},{Bound.inspectionPass p f minimum liquidity}"
  | ["tx", messageHex, taker, spend, quotedOut, maxSlippage, maxFee, maxPriority] =>
    match Bound.base58Decode32 taker with
    | none => pure "invalid"
    | some takerKey =>
      let policy : Bound.TxPolicy := {
        taker := takerKey
        spend := ← natural spend
        quotedOut := ← natural quotedOut
        maxSlippageBps := ← natural maxSlippage
        maxPlatformFeeBps := ← natural maxFee
        maxPriorityLamports := ← natural maxPriority
      }
      match Bound.checkTransaction policy messageHex with
      | none => pure "invalid"
      | some (f, ok) =>
        pure s!"{ok},{f.payerIsTaker},{f.onlyTakerSigns},{f.allProgramsKnown},{f.systemOnlyWraps},{f.tokenOnlySyncOrClose},{f.ataOnlyCreates},{f.jupiterCount},{f.wrapLamports},{f.inAmount},{f.quotedOut},{f.slippageBps},{f.platformFeeBps},{f.computeUnitLimit},{f.priorityLamports}"
  | ["curve", accountHex, spend, solPriceMicroUsd, minLiquidityUsd, quotedOut] =>
    match Bound.ofHex accountHex >>= Bound.decodePumpCurve with
    | none => pure "invalid"
    | some c =>
      let v := Bound.curveVerdict c (← natural spend) (← natural solPriceMicroUsd)
        (← natural minLiquidityUsd) (← natural quotedOut)
      pure s!"{Bound.curveAllowed v},{c.complete},{c.virtualSol},{c.virtualTokens},{c.realSol},{c.realTokens},{Bound.curveProgressBps c},{v.liquidityUsd},{v.liquidityPass},{v.tradable},{v.maxOut},{v.quoteWithinCurve}"
  | ["launch", vSol, vTok, supply, pool, fee, grad, buyLamports] =>
    let l : Bound.Launch.Launch := {
      virtualSol := ← natural vSol, virtualTokens := ← natural vTok, curveSupply := ← natural supply,
      poolReserve := ← natural pool, feeBps := ← natural fee, graduationSol := ← natural grad }
    let checks := Bound.Launch.validChecks l
    let valid := decide l.Valid
    let lamports ← natural buyLamports
    let s0 := Bound.Launch.start l
    let (_, firstOut) := Bound.Launch.quoteBuy l s0 lamports
    let (s, buys) := if valid then Bound.Launch.fillToGraduation l lamports 100000 s0 0 else (s0, 0)
    let p := if valid then (Bound.Launch.fillAndMigrate l lamports).1 else s0
    pure s!"{String.intercalate "," (checks.map toString)},{valid},{Bound.Launch.openPricePerMillion l},{firstOut},{buys},{s.sold},{s.vSol},{s.vTok},{s.realSol},{s.fees},{s.complete},{p.migrated},{p.vSol},{p.vTok},{p.burned},{Bound.Launch.pricePerMillion s},{Bound.Launch.pricePerMillion p}"
  | [blockMint, blockFreeze, blockUnassessed, mintActive, freezeActive, assessed] =>
    let p : Bound.AuthorityPolicy := {
      blockMintAuthority := flag blockMint
      blockFreezeAuthority := flag blockFreeze
      blockUnassessedExtensions := flag blockUnassessed
    }
    let f : Bound.MintFacts := {
      mintAuthorityActive := flag mintActive
      freezeAuthorityActive := flag freezeActive
      extensionsAssessed := flag assessed
    }
    pure s!"{Bound.mintAllowed p f},{Bound.freezeAllowed p f},{Bound.extensionsAllowed p f},{Bound.authorityGate p f}"
  | _ => throw <| IO.userError "Expected six boolean arguments"

partial def serve : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let line ← input.getLine
  if line.isEmpty then return
  let answer ← decision ((line.trimAscii.toString).splitOn ",")
  output.putStrLn answer
  output.flush
  serve

def main (args : List String) : IO Unit := do
  if args == ["--serve"] then
    IO.println "READY"
    (← IO.getStdout).flush
    serve
  else
    IO.println (← decision args)
