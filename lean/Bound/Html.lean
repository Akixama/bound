/-!
# HTML and number formatting

Every page LeanPad serves is a string Lean builds. Text that came from outside (a token's name, a
mint, an error) goes through `esc`, and `esc_safe` proves the result can never open or close a tag
or an attribute.
-/

namespace Bound.Html

def escChar : Char → List Char
  | '<' => ['&', 'l', 't', ';']
  | '>' => ['&', 'g', 't', ';']
  | '&' => ['&', 'a', 'm', 'p', ';']
  | '"' => ['&', 'q', 'u', 'o', 't', ';']
  | '\'' => ['&', '#', '3', '9', ';']
  | c => [c]

/-- Escape text for HTML content and quoted attributes. -/
def esc (s : String) : String := String.ofList (s.toList.flatMap escChar)

theorem escChar_safe (a c : Char) (h : c ∈ escChar a) : c ≠ '<' ∧ c ≠ '>' ∧ c ≠ '"' ∧ c ≠ '\'' := by
  unfold escChar at h
  split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · rcases h with h | h | h | h <;> subst h <;> decide
  · rcases h with h | h | h | h <;> subst h <;> decide
  · rcases h with h | h | h | h | h <;> subst h <;> decide
  · rcases h with h | h | h | h | h | h <;> subst h <;> decide
  · rcases h with h | h | h | h | h <;> subst h <;> decide
  · subst h; exact ⟨by assumption, by assumption, by assumption, by assumption⟩

/-- Escaped text contains no character that could start a tag or end an attribute. -/
theorem esc_safe (s : String) : ∀ c ∈ (esc s).toList, c ≠ '<' ∧ c ≠ '>' ∧ c ≠ '"' ∧ c ≠ '\'' := by
  intro c hc
  simp only [esc, String.toList_ofList, List.mem_flatMap] at hc
  obtain ⟨a, -, ha⟩ := hc
  exact escChar_safe a c ha

#guard esc "<b a=\"x\">Tom & 'Jerry'</b>" == "&lt;b a=&quot;x&quot;&gt;Tom &amp; &#39;Jerry&#39;&lt;/b&gt;"

/-- Percent-encode a query value. -/
def urlEncode (s : String) : String :=
  let hex := "0123456789ABCDEF".toList
  s.toUTF8.foldl (fun acc b =>
    let c := Char.ofNat b.toNat
    if c.isAlphanum || c == '-' || c == '_' || c == '.' || c == '~' then acc.push c
    else (acc.push '%').push (hex.getD (b.toNat / 16) '0') |>.push (hex.getD (b.toNat % 16) '0')) ""

/-- Decode a percent-encoded query or form value, with `+` as a space. -/
def urlDecode (s : String) : String :=
  let digit (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - 48)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
    else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55) else none
  let rec go : List Char → Array UInt8 → Array UInt8
    | '%' :: a :: b :: rest, out => match digit a, digit b with
      | some x, some y => go rest (out.push (UInt8.ofNat (16 * x + y)))
      | _, _ => go (a :: b :: rest) (out.push 37)
    | '+' :: rest, out => go rest (out.push 32)
    | c :: rest, out => go rest (out ++ c.toString.toUTF8.data)
    | [], out => out
  String.fromUTF8? (ByteArray.mk (go s.toList #[])) |>.getD ""

#guard urlDecode (urlEncode "a b&c=é/") == "a b&c=é/"

/-- `key=value&...` pairs, decoded. -/
def parseQuery (s : String) : List (String × String) :=
  (s.splitOn "&").filterMap fun part =>
    match part.splitOn "=" with
    | [k] => if k.isEmpty then none else some (urlDecode k, "")
    | k :: rest => some (urlDecode k, urlDecode ("=".intercalate rest))
    | [] => none

def lookup (q : List (String × String)) (key : String) : Option String := (q.find? (·.1 == key)).map (·.2)

/-! ## Numbers -/

/-- `1234567` as `1,234,567`. -/
def commas (n : Nat) : String :=
  let digits := (toString n).toList
  let rec go : List Char → Nat → List Char → List Char
    | [], _, acc => acc
    | c :: rest, i, acc => go rest (i + 1) (if i > 0 && i % 3 == 0 then c :: ',' :: acc else c :: acc)
  String.ofList (go digits.reverse 0 [])

#guard commas 1234567 == "1,234,567" && commas 12 == "12" && commas 1000 == "1,000"

/-- `n / 10^scale`, with at most `digits` decimals, rounded down and without trailing zeros. -/
def decimal (n scale digits : Nat) : String :=
  let width := min digits scale
  let whole := n / 10 ^ scale
  let frac := n % 10 ^ scale / 10 ^ (scale - width)
  let digitsStr := toString frac
  let padded := String.ofList (List.replicate (width - digitsStr.length) '0') ++ digitsStr
  let trimmed := String.ofList (padded.toList.reverse.dropWhile (· == '0')).reverse
  if frac == 0 then commas whole else commas whole ++ "." ++ trimmed

#guard decimal 80190000000 9 2 == "80.19" && decimal 5 9 9 == "0.000000005" && decimal 1000000000 9 2 == "1"

/-- Lamports as SOL with at most `digits` decimals. -/
def sol (lamports : Nat) (digits : Nat := 2) : String := decimal lamports 9 digits

/-- Raw 6-decimal token units in millions. -/
def millions (raw : Nat) : String := decimal (raw / 10000) 8 2

def floatNat (x : Float) : Nat := if x.isNaN || x ≤ 0 then 0 else x.round.toUInt64.toNat

/-- US dollars, compact from a million up. -/
def usd (x : Float) : String :=
  if x.isNaN || x ≤ 0 then "—"
  else if x ≥ 1e9 then "$" ++ decimal (floatNat (x / 1e7)) 2 1 ++ "B"
  else if x ≥ 1e6 then "$" ++ decimal (floatNat (x / 1e4)) 2 1 ++ "M"
  else "$" ++ commas (floatNat x)

def usdNat (n : Nat) : String := if n == 0 then "—" else usd n.toFloat

/-- A signed percentage with one decimal. -/
def pct (x : Float) : String :=
  if x.isNaN then "—" else
  let tenths := floatNat (x.abs * 10)
  (if x > 0 then "+" else if x < 0 && tenths > 0 then "-" else "") ++ toString (tenths / 10) ++ "." ++ toString (tenths % 10) ++ "%"

/-- How long ago, from two millisecond timestamps. -/
def ago (nowMs thenMs : Nat) : String :=
  if thenMs == 0 then "—" else
  let mins := (nowMs - thenMs) / 60000
  if mins < 60 then s!"{mins}m" else if mins < 1440 then s!"{mins / 60}h" else s!"{mins / 1440}d"

def shortKey (s : String) : String := if s.length < 10 then s else (s.take 4).toString ++ "…" ++ (s.takeEnd 4).toString

end Bound.Html
