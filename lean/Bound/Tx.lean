import Bound.Bytes

namespace Bound

/-! A Solana transaction message parser (legacy and v0). The host passes the exact message
    bytes that the wallet will sign; Lean reads every field and rejects trailing bytes. -/

structure CompiledIx where
  programIndex : Nat
  accounts : List Nat
  data : Array UInt8
  deriving Repr, Inhabited

structure LookupRef where
  table : Pubkey
  writable : List Nat
  readonly : List Nat
  deriving Repr

structure TxMessage where
  versioned : Bool
  numSigners : Nat
  numReadonlySigned : Nat
  numReadonlyUnsigned : Nat
  keys : Array Pubkey
  blockhash : Array UInt8
  instructions : List CompiledIx
  lookups : List LookupRef
  deriving Repr

/-- A reader over the message bytes: the cursor is the state, failure is `none`. -/
abbrev Reader := ReaderT (Array UInt8) (StateT Nat Option)

def fail {α : Type} : Reader α := fun _ _ => none

def u8 : Reader Nat := fun data pos =>
  if pos < data.size then some (byteAt data pos, pos + 1) else none

def compact : Reader Nat := fun data pos =>
  match readCompactU16 data pos with
  | some (value, width) => some (value, pos + width)
  | none => none

def take (n : Nat) : Reader (Array UInt8) := fun data pos =>
  if pos + n <= data.size then some (slice data pos n, pos + n) else none

def times {α : Type} (r : Reader α) : Nat → Reader (List α)
  | 0 => pure []
  | n + 1 => do
    let x ← r
    let rest ← times r n
    pure (x :: rest)

def atEnd : Reader Bool := fun data pos => some (pos == data.size, pos)

def readIx : Reader CompiledIx := do
  let programIndex ← u8
  let count ← compact
  let accounts ← times u8 count
  let len ← compact
  let data ← take len
  pure { programIndex, accounts, data }

def readLookup : Reader LookupRef := do
  let table ← take 32
  let w ← compact
  let writable ← times u8 w
  let r ← compact
  let readonly ← times u8 r
  pure { table, writable, readonly }

def readMessage : Reader TxMessage := do
  let first ← u8
  -- v0 messages set the top bit of the first byte; legacy messages start with the header.
  let versioned := first >= 128
  if versioned && first != 128 then fail else
  let numSigners ← if versioned then u8 else pure first
  let numReadonlySigned ← u8
  let numReadonlyUnsigned ← u8
  let keyCount ← compact
  let keys ← times (take 32) keyCount
  let blockhash ← take 32
  let ixCount ← compact
  let instructions ← times readIx ixCount
  let lookups ← if versioned then do
      let n ← compact
      times readLookup n
    else pure []
  if !(← atEnd) then fail else
  pure { versioned, numSigners, numReadonlySigned, numReadonlyUnsigned,
         keys := keys.toArray, blockhash, instructions, lookups }

def parseMessage (data : Array UInt8) : Option TxMessage :=
  (readMessage.run data).run' 0

def parseMessageHex (hex : String) : Option TxMessage := do
  parseMessage (← ofHex hex)

/-- The number of account addresses the message can reference, static plus looked up. -/
def TxMessage.addressCount (m : TxMessage) : Nat :=
  m.keys.size + (m.lookups.map (fun l => l.writable.length + l.readonly.length)).sum

/-- A static key by index. Program ids must be static, so this is how programs are named. -/
def TxMessage.key? (m : TxMessage) (i : Nat) : Option Pubkey := m.keys[i]?

/-- The `times` combinator returns exactly as many items as it was asked for. -/
theorem times_length {α : Type} (r : Reader α) (n : Nat) (data : Array UInt8) (pos : Nat)
    (xs : List α) (pos' : Nat) (h : (times r n).run data pos = some (xs, pos')) :
    xs.length = n := by
  induction n generalizing pos xs with
  | zero =>
    simp [times, ReaderT.run, pure, ReaderT.pure, StateT.pure] at h
    obtain ⟨rfl, -⟩ := h; rfl
  | succ n ih =>
    simp only [times, ReaderT.run, bind, ReaderT.bind, StateT.bind, pure, ReaderT.pure,
      StateT.pure] at h
    cases hx : r data pos with
    | none => simp [hx] at h
    | some p =>
      obtain ⟨x, q⟩ := p
      simp only [hx] at h
      cases hrest : times r n data q with
      | none => simp [hrest] at h
      | some p2 =>
        obtain ⟨rest, q2⟩ := p2
        simp only [hrest, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [List.length_cons]
        rw [ih q rest]
        simpa [ReaderT.run] using hrest

end Bound
