import Lean.Data.Json
import Std.Time
import Bound.Bytes
import Bound.Crypto

/-!
# The network edge

LeanPad talks to three services: a Solana RPC node, DEX Screener and Jupiter. Lean starts `curl` for
each request and reads the reply as JSON. Replies are cached for a few seconds so a page that asks
for the same account twice reads it once.
-/

namespace Bound.Web
open Lean

def solanaRpc : IO String := return (← IO.getEnv "BOUND_RPC").getD "https://api.mainnet-beta.solana.com"
def dexScreener : String := "https://api.dexscreener.com"
def jupiter : String := "https://api.jup.ag/swap/v2"

/-- Milliseconds since the Unix epoch, for "how long ago". -/
def wallMs : IO Nat := do
  let t ← Std.Time.Timestamp.now
  return t.toMillisecondsSinceUnixEpoch.toInt.toNat

structure Reply where
  status : Nat
  body : String

/-- One HTTPS request through curl. A body makes it a JSON POST, sent on curl's stdin. -/
def fetch (url : String) (body : Option String := none) (headers : List (String × String) := []) :
    IO Reply := do
  let base := #["-sS", "--max-time", "15", "-A", "LeanPad/0.3", "-w", "\n%{http_code}"]
  let hdrs := headers.foldl (fun acc (k, v) => acc ++ #["-H", s!"{k}: {v}"]) #[]
  let post := if body.isSome then #["-X", "POST", "-H", "content-type: application/json", "--data-binary", "@-"] else #[]
  let args := base ++ hdrs ++ post ++ #[url]
  let child ← IO.Process.spawn { cmd := "curl", args := args, stdin := .piped, stdout := .piped, stderr := .piped }
  let (stdin, child) ← child.takeStdin
  if let some b := body then stdin.putStr b
  stdin.flush
  let out ← child.stdout.readToEnd
  let err ← child.stderr.readToEnd
  let code ← child.wait
  if code != 0 then throw <| IO.userError s!"Could not reach {(url.splitOn "?").headD url}: {err.trimAscii}"
  let lines := out.splitOn "\n"
  let status := (lines.getLast?.getD "0").trimAscii.toString.toNat?.getD 0
  return { status, body := "\n".intercalate lines.dropLast }

/-- The host of a URL, without its path or query, so a key in the query never shows. -/
def hostOf (url : String) : String :=
  ((((url.splitOn "://").getLast?.getD url).splitOn "/").headD "").splitOn "?" |>.headD ""

/-- Fetch and parse JSON; anything but a 2xx reply is an error. -/
def fetchJson (url : String) (body : Option String := none) (headers : List (String × String) := []) :
    IO Json := do
  let r ← fetch url body headers
  let parsed := Json.parse r.body
  if r.status < 200 || r.status ≥ 300 then
    let detail := match parsed with
      | .ok j => (j.getObjValAs? String "error").toOption.orElse fun _ =>
          (j.getObjValAs? String "errorMessage").toOption
      | .error _ => none
    throw <| IO.userError (detail.getD s!"{hostOf url} returned {r.status}")
  match parsed with
  | .ok j => pure j
  | .error _ => throw <| IO.userError "Upstream returned something that is not JSON"

/-! ## Cache -/

initialize replyCache : IO.Ref (Std.HashMap String (Nat × Json)) ← IO.mkRef {}

/-- `work`'s answer, reused for `ttl` milliseconds. Returns the answer and its age. With `stale`,
    a failed refresh returns the last answer instead, at its real age: only for market figures,
    never for an account a check depends on. -/
def cachedAge (key : String) (ttl : Nat) (work : IO Json) (stale := false) : IO (Json × Nat) := do
  let now ← IO.monoMsNow
  let last := (← replyCache.get)[key]?
  if let some (at_, v) := last then
    if now - at_ < ttl then return (v, now - at_)
  try
    let v ← work
    replyCache.modify (·.insert key (now, v))
    return (v, 0)
  catch e =>
    match last with
    | some (at_, v) => if stale then return (v, now - at_) else throw e
    | none => throw e

def cached (key : String) (ttl : Nat) (work : IO Json) : IO Json := return (← cachedAge key ttl work).1

/-- Market data from DEX Screener: when it refuses, the last answer stands. -/
def getJson (url : String) (ttl : Nat) : IO Json := return (← cachedAge url ttl (fetchJson url) (stale := true)).1

/-! ## JSON readers -/

def str (j : Json) (key : String) : String := (j.getObjValAs? String key).toOption.getD ""

/-- A number DEX Screener and Jupiter may send as a number or as a string. -/
def numOf (j : Json) : Option Float :=
  match j with
  | .num n => some n.toFloat
  | .str s => match Json.parse s with
    | .ok (.num n) => some n.toFloat
    | _ => none
  | _ => none

def num (j : Json) (key : String) : Option Float := numOf (j.getObjValD key)

/-- A whole number sent as a decimal string or a JSON integer, read exactly. -/
def natOf (j : Json) : Option Nat :=
  match j with
  | .num n => if n.exponent == 0 && n.mantissa ≥ 0 then some n.mantissa.toNat else none
  | .str s => if s.all Char.isDigit && !s.isEmpty then s.toNat? else none
  | _ => none

def arr (j : Json) : Array Json := (j.getArr?).toOption.getD #[]

/-! ## Solana RPC -/

/-- One JSON-RPC call to the node at `url`. -/
def rpcAt (url method : String) (params : Json) (ttl : Nat := 0) : IO Json := do
  let body := (Json.mkObj [("jsonrpc", "2.0"), ("id", (1 : Nat)), ("method", method), ("params", params)]).compress
  let call : IO Json := do
    let j ← fetchJson url (some body)
    match j.getObjVal? "error" with
    | .ok e => throw <| IO.userError ((e.getObjValAs? String "message").toOption.getD "Solana RPC error")
    | .error _ => match j.getObjVal? "result" with
      | .ok r => pure r
      | .error _ => throw <| IO.userError "Solana RPC returned no result"
  if ttl == 0 then call else cached (url ++ body) ttl call

def rpc (method : String) (params : Json) (ttl : Nat := 0) : IO Json := do
  rpcAt (← solanaRpc) method params ttl

structure Account where
  owner : String
  data : Array UInt8

def accountOf (j : Json) : Option Account := do
  let owner ← (j.getObjValAs? String "owner").toOption
  let encoded ← ((j.getObjValD "data").getArrVal? 0 >>= Json.getStr?).toOption
  let data ← base64Decode encoded
  pure { owner, data }

/-- One account at a confirmed slot: the slot, and the account if it exists. -/
def getAccount (key : String) (ttl : Nat := 10000) : IO (Nat × Option Account) := do
  let r ← rpc "getAccountInfo" (Json.arr #[key, Json.mkObj [("encoding", "base64"), ("commitment", "confirmed")]]) ttl
  let slot := ((r.getObjValD "context").getObjValAs? Nat "slot").toOption.getD 0
  return (slot, accountOf (r.getObjValD "value"))

/-- Many accounts, a hundred per request, in the order asked. -/
def getAccounts (keys : Array String) (ttl : Nat := 10000) : IO (Array (Option Account)) := do
  let mut out := #[]
  for chunk in (List.range ((keys.size + 99) / 100)).map (fun i => keys.extract (100 * i) (100 * i + 100)) do
    let r ← rpc "getMultipleAccounts" (Json.arr #[Json.arr (chunk.map Json.str),
      Json.mkObj [("encoding", "base64"), ("commitment", "confirmed")]]) ttl
    let values := arr (r.getObjValD "value")
    for i in [0:chunk.size] do
      out := out.push (values[i]? >>= accountOf)
  return out

/-! ## Subprocesses: Lean checking Lean -/

def leanBinary : IO String := return (← IO.getEnv "BOUND_LEAN").getD "lean"

/-- Run `lean` on `args` from the `lean/` folder, with the built LeanPad modules on its path. -/
def runLean (args : Array String) : IO (UInt32 × String) := do
  let cmd ← leanBinary
  let env : Array (String × Option String) := #[("LEAN_PATH", some ".lake/build/lib/lean")]
  let out ← IO.Process.output { cmd := cmd, args := args, cwd := some "lean", env := env }
  return (out.exitCode, out.stdout ++ out.stderr)

def randomHex (bytes : Nat) : IO String := do
  let b ← IO.getRandomBytes bytes.toUSize
  return toHex b.data

end Bound.Web
