import Bound.Trade
import Bound.Mint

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
