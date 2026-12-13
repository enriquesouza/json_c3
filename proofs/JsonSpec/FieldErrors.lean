import JsonSpec.Emit

namespace JsonSpec.FieldErrors

open JsonSpec.Emit

/-!
## 1. Executable Model (mirrors `src/json_from.c3` and C3 stdlib byte-for-byte)
-/

def jsonMaximumNestingDepth : Nat := 127

def isTrimByte (b : UInt8) : Bool :=
  b == 32 || b == 10 || b == 9 || b == 13 || b == 12 || b == 11

def trimRightLoop : List UInt8 → List UInt8
  | [] => []
  | b :: rest => if isTrimByte b then trimRightLoop rest else b :: rest

def trimRightBytes (bs : List UInt8) : List UInt8 :=
  (trimRightLoop bs.reverse).reverse

def countNewlines : List UInt8 → Nat
  | [] => 0
  | b :: rest => (if b == 10 then 1 else 0) + countNewlines rest

def rindexOfByteAux (bs : List UInt8) (target : UInt8) (idx : Nat) : Option Nat :=
  match bs with
  | [] => none
  | b :: rest =>
    match rindexOfByteAux rest target (idx + 1) with
    | some j => some j
    | none => if b == target then some idx else none

def rindexOfNewline (bs : List UInt8) : Option Nat :=
  rindexOfByteAux bs 10 0

def lineStartIndex (bs : List UInt8) : Nat :=
  match rindexOfNewline bs with
  | some idx => idx + 1
  | none => 0

def lineColOf (consumed : List UInt8) : Nat × Nat :=
  let ln := 1 + countNewlines consumed
  let startIdx := lineStartIndex consumed
  (ln, consumed.length - startIdx)

def natDigitsRev (n : Nat) : List UInt8 :=
  if _h : n < 10 then [UInt8.ofNat (48 + n)]
  else UInt8.ofNat (48 + n % 10) :: natDigitsRev (n / 10)
termination_by n

def natBytes (n : Nat) : List UInt8 :=
  (natDigitsRev n).reverse

def msgPrefixBytes : List UInt8 :=
  [109, 105, 115, 115, 105, 110, 103, 32, 102, 105, 101, 108, 100, 32, 96]

def msgLineBytes : List UInt8 :=
  [96, 32, 97, 116, 32, 108, 105, 110, 101, 32]

def msgColBytes : List UInt8 :=
  [32, 99, 111, 108, 117, 109, 110, 32]

def missingFieldErrorText (fieldName jsonText : List UInt8) : List UInt8 :=
  let consumed := trimRightBytes jsonText
  let (ln, col) := lineColOf consumed
  msgPrefixBytes ++ fieldName ++ msgLineBytes ++
    natBytes ln ++ msgColBytes ++ natBytes col

def staysWithinTheNestingLawAux (bs : List UInt8) (depth : Nat) (inStr escaped : Bool) : Bool :=
  match bs with
  | [] => true
  | b :: rest =>
    if inStr then
      if escaped then
        staysWithinTheNestingLawAux rest depth true false
      else if b == 92 then
        staysWithinTheNestingLawAux rest depth true true
      else if b == 34 then
        staysWithinTheNestingLawAux rest depth false false
      else
        staysWithinTheNestingLawAux rest depth true false
    else if b == 34 then
      staysWithinTheNestingLawAux rest depth true false
    else if b == 91 || b == 123 then
      let depth' := depth + 1
      if depth' > jsonMaximumNestingDepth then false
      else staysWithinTheNestingLawAux rest depth' false false
    else if b == 93 || b == 125 then
      if depth == 0 then false
      else staysWithinTheNestingLawAux rest (depth - 1) false false
    else
      staysWithinTheNestingLawAux rest depth false false

def staysWithinTheNestingLaw (bs : List UInt8) : Bool :=
  staysWithinTheNestingLawAux bs 0 false false

def isJsonWs (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 10 || b == 13

def skipWhitespace : List UInt8 → List UInt8
  | [] => []
  | b :: rest => if isJsonWs b then skipWhitespace rest else b :: rest

def isDigitByte (b : UInt8) : Bool :=
  48 ≤ b.toNat && b.toNat ≤ 57

def hexVal? (b : UInt8) : Option Nat :=
  let n := b.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48)
  else if 65 ≤ n ∧ n ≤ 70 then some (n - 55)
  else if 97 ≤ n ∧ n ≤ 102 then some (n - 87)
  else none

def parseHex4 : List UInt8 → Option (Nat × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    match hexVal? b0 with
    | none => none
    | some v0 =>
      match hexVal? b1 with
      | none => none
      | some v1 =>
        match hexVal? b2 with
        | none => none
        | some v2 =>
          match hexVal? b3 with
          | none => none
          | some v3 =>
            some (v0 * 4096 + v1 * 256 + v2 * 16 + v3, rest)
  | _ => none

private theorem parseHex4_length_lt (xs rest : List UInt8) (val : Nat)
    (h : parseHex4 xs = some (val, rest)) : rest.length < xs.length := by
  cases xs with
  | nil => cases h
  | cons b0 xs1 =>
    cases xs1 with
    | nil => cases h
    | cons b1 xs2 =>
      cases xs2 with
      | nil => cases h
      | cons b2 xs3 =>
        cases xs3 with
        | nil => cases h
        | cons b3 xs4 =>
          dsimp [parseHex4] at h
          cases h0 : hexVal? b0 with
          | none => rw [h0] at h; cases h
          | some v0 =>
            rw [h0] at h
            cases h1 : hexVal? b1 with
            | none => rw [h1] at h; cases h
            | some v1 =>
              rw [h1] at h
              cases h2 : hexVal? b2 with
              | none => rw [h2] at h; cases h
              | some v2 =>
                rw [h2] at h
                cases h3 : hexVal? b3 with
                | none => rw [h3] at h; cases h
                | some v3 =>
                  rw [h3] at h
                  cases h
                  simp
                  omega

def encodeUtf8Codepoint (cp : Nat) : List UInt8 :=
  if cp < 0x80 then
    [UInt8.ofNat cp]
  else if cp < 0x800 then
    [UInt8.ofNat (0xC0 + cp / 64), UInt8.ofNat (0x80 + cp % 64)]
  else if cp < 0x10000 then
    [UInt8.ofNat (0xE0 + cp / 4096),
     UInt8.ofNat (0x80 + (cp / 64) % 64),
     UInt8.ofNat (0x80 + cp % 64)]
  else
    [UInt8.ofNat (0xF0 + cp / 262144),
     UInt8.ofNat (0x80 + (cp / 4096) % 64),
     UInt8.ofNat (0x80 + (cp / 64) % 64),
     UInt8.ofNat (0x80 + cp % 64)]

def decodeSimpleEscape (esc : UInt8) : Option UInt8 :=
  if esc == 110 then some 10
  else if esc == 114 then some 13
  else if esc == 116 then some 9
  else if esc == 98 then some 8
  else if esc == 102 then some 12
  else if esc == 34 then some 34
  else if esc == 92 then some 92
  else if esc == 47 then some 47
  else none

def decodeEscapesFuel (fuel : Nat) (raw acc : List UInt8) : Option (List UInt8) :=
  match fuel with
  | 0 => if raw.isEmpty then some acc.reverse else none
  | fuel' + 1 =>
    match raw with
    | [] => some acc.reverse
    | c :: rest =>
      if c == 92 then
        match rest with
        | [] => none
        | esc :: rest0 =>
          if esc == 117 then
            match parseHex4 rest0 with
            | none => none
            | some (val, rest1) =>
              if 0xDC00 ≤ val ∧ val ≤ 0xDFFF then
                none
              else if 0xD800 ≤ val ∧ val ≤ 0xDBFF then
                match rest1 with
                | b92 :: b117 :: rest2 =>
                  if b92 == 92 && b117 == 117 then
                    match parseHex4 rest2 with
                    | none => none
                    | some (low, rest3) =>
                      if 0xDC00 ≤ low ∧ low ≤ 0xDFFF then
                        let cp := 0x10000 + (val - 0xD800) * 1024 + (low - 0xDC00)
                        decodeEscapesFuel fuel' rest3 ((encodeUtf8Codepoint cp).reverse ++ acc)
                      else
                        none
                  else none
                | _ => none
              else
                decodeEscapesFuel fuel' rest1 ((encodeUtf8Codepoint val).reverse ++ acc)
          else
            match decodeSimpleEscape esc with
            | some b => decodeEscapesFuel fuel' rest0 (b :: acc)
            | none => none
      else
        decodeEscapesFuel fuel' rest (c :: acc)

def scanStringRaw (bs acc : List UInt8) (hasEsc : Bool) : Option (List UInt8 × Bool × List UInt8) :=
  match bs with
  | [] => none
  | 34 :: rest => some (acc.reverse, hasEsc, rest)
  | 92 :: b2 :: rest => scanStringRaw rest (b2 :: 92 :: acc) true
  | 92 :: [] => none
  | b :: rest =>
    if b.toNat < 32 then none
    else scanStringRaw rest (b :: acc) hasEsc

def parseString (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  match skipWhitespace bs with
  | 34 :: rest =>
    match scanStringRaw rest [] false with
    | none => none
    | some (raw, hasEsc, rem) =>
      if !hasEsc then some (raw, rem)
      else
        match decodeEscapesFuel raw.length raw [] with
        | some decoded => some (decoded, rem)
        | none => none
  | _ => none

def takeDigitsAux (bs acc : List UInt8) : List UInt8 × List UInt8 :=
  match bs with
  | [] => (acc.reverse, [])
  | b :: rest =>
    if isDigitByte b then takeDigitsAux rest (b :: acc)
    else (acc.reverse, b :: rest)

def int64Min : Int := -9223372036854775808
def int64Max : Int := 9223372036854775807

def parseSignedInt64Digits (neg : Bool) (digits : List UInt8) (acc : Int) : Option Int :=
  match digits with
  | [] => some acc
  | b :: rest =>
    let d : Int := Int.ofNat (b.toNat - 48)
    let next := if neg then acc * 10 - d else acc * 10 + d
    if next < int64Min ∨ next > int64Max then none
    else parseSignedInt64Digits neg rest next

def parseSignedInt64 (tok : List UInt8) : Option Int :=
  match tok with
  | 45 :: rest =>
    if rest.isEmpty then none else parseSignedInt64Digits true rest 0
  | _ =>
    if tok.isEmpty then none else parseSignedInt64Digits false tok 0

def parseExpInt64 (tok : List UInt8) : Option Int :=
  match tok with
  | 45 :: rest =>
    if rest.isEmpty then none else parseSignedInt64Digits true rest 0
  | 43 :: rest =>
    if rest.isEmpty then none else parseSignedInt64Digits false rest 0
  | _ =>
    if tok.isEmpty then none else parseSignedInt64Digits false tok 0

private def splitOnExpByteAux : List UInt8 → List UInt8 → List UInt8 × Option (List UInt8)
  | [], acc => (acc.reverse, none)
  | b :: rest, acc =>
    if b == 101 || b == 69 then (acc.reverse, some rest)
    else splitOnExpByteAux rest (b :: acc)

private def splitOnDotByteAux : List UInt8 → List UInt8 → List UInt8 × List UInt8
  | [], acc => (acc.reverse, [])
  | b :: rest, acc =>
    if b == 46 then (acc.reverse, rest)
    else splitOnDotByteAux rest (b :: acc)

def decfloatAccepts (tok : List UInt8) : Bool :=
  let unsigned := match tok with | 45 :: rest => rest | _ => tok
  let (mant, expOpt) := splitOnExpByteAux unsigned []
  let e10Opt : Option Int :=
    match expOpt with
    | none => some 0
    | some expBs => parseExpInt64 expBs
  match e10Opt with
  | none => false
  | some e10 =>
    let (intDs, fracDs) := splitOnDotByteAux mant []
    let allDs := intDs ++ fracDs
    if allDs.all (fun b => b == 48) then true
    else
      let lrp : Int :=
        if !(intDs.all (fun b => b == 48)) then
          (intDs.length : Int) + e10
        else
          let lz := (fracDs.takeWhile (fun b => b == 48)).length;
          -(lz : Int) + e10
      if lrp > 537 || lrp < -1180 then false
      else if lrp < 309 then true
      else
        let keptDs := allDs.take 1125
        let dropped := allDs.length - keptDs.length
        let sigVal : Nat := keptDs.foldl (fun acc b => acc * 10 + (b.toNat - 48)) 0
        let exp10 : Int := e10 - (fracDs.length : Int) + (dropped : Int)
        let limit : Nat := 2 ^ 1024
        if exp10 ≥ 0 then decide (sigVal * (10 ^ exp10.toNat) < limit)
        else decide (sigVal < limit * (10 ^ (-exp10).toNat))

def scanNumber (bs : List UInt8) : Option (Bool × List UInt8 × List UInt8) :=
  let signPair : List UInt8 × List UInt8 :=
    match bs with
    | 45 :: rest => ([(45 : UInt8)], rest)
    | _ => ([], bs)
  let signBytes := signPair.1
  let afterSign := signPair.2
  match afterSign with
  | [] => none
  | d0 :: afterD0 =>
    if !isDigitByte d0 then none
    else if d0 == 48 && (match afterD0 with | d1 :: _ => isDigitByte d1 | [] => false) then none
    else
      let (moreInt, afterInt) := takeDigitsAux afterD0 []
      let intTok := signBytes ++ (d0 :: moreInt)
      let step1 : Option (Bool × List UInt8 × List UInt8) :=
        match afterInt with
        | 46 :: f0 :: afterF0 =>
          if isDigitByte f0 then
            let (moreF, remF) := takeDigitsAux afterF0 []
            some (true, intTok ++ ((46 : UInt8) :: f0 :: moreF), remF)
          else none
        | 46 :: [] => none
        | _ => some (false, intTok, afterInt)
      match step1 with
      | none => none
      | some (isF, tok1, rem1) =>
        match rem1 with
        | eByte :: afterE =>
          if eByte == 101 || eByte == 69 then
            let expPair : List UInt8 × List UInt8 :=
              match afterE with
              | 43 :: r => ([(43 : UInt8)], r)
              | 45 :: r => ([(45 : UInt8)], r)
              | _ => ([], afterE)
            let expSign := expPair.1
            let afterExpSign := expPair.2
            match afterExpSign with
            | ed0 :: afterEd0 =>
              if isDigitByte ed0 then
                let (moreEd, rem2) := takeDigitsAux afterEd0 []
                some (true, tok1 ++ [eByte] ++ expSign ++ (ed0 :: moreEd), rem2)
              else none
            | [] => none
          else some (isF, tok1, rem1)
        | [] => some (isF, tok1, [])

def parseBool : List UInt8 → Option (Bool × List UInt8)
  | 116 :: 114 :: 117 :: 101 :: rest => some (true, rest)
  | 102 :: 97 :: 108 :: 115 :: 101 :: rest => some (false, rest)
  | _ => none

def parseNull : List UInt8 → Option (List UInt8)
  | 110 :: 117 :: 108 :: 108 :: rest => some rest
  | _ => none

inductive JsonVal where
  | null
  | bool (b : Bool)
  | numInt (n : Int)
  | numFloat (raw : List UInt8)
  | str (s : List UInt8)
  | arr (elems : List JsonVal)
  | obj (entries : List (List UInt8 × JsonVal))
  deriving Repr

def parseMapEntries
    (parseChild : List UInt8 → Option (JsonVal × List UInt8))
    (first : Bool) (bs : List UInt8) (acc : List (List UInt8 × JsonVal)) :
    Option (JsonVal × List UInt8) :=
  let bs1 := skipWhitespace bs
  match bs1 with
  | b1 :: rest =>
    if b1 == 125 then some (.obj acc.reverse, rest)
    else
      let bs2Opt : Option (List UInt8) :=
        if first then some bs1
        else
          if b1 == 44 then
            let afterWs := skipWhitespace rest
            match afterWs with
            | b2 :: _ => if b2 == 125 then none else some afterWs
            | [] => some []
          else none
      match bs2Opt with
      | none => none
      | some bs2 =>
        match parseString bs2 with
        | none => none
        | some (key, bs3) =>
          match skipWhitespace bs3 with
          | c :: bs4 =>
            if c == 58 then
              match parseChild bs4 with
              | none => none
              | some (val, bs5) =>
                if _h : bs5.length < bs.length then
                  parseMapEntries parseChild false bs5 ((key, val) :: acc)
                else none
            else none
          | [] => none
  | [] => none
termination_by bs.length

def parseArrayElems
    (parseChild : List UInt8 → Option (JsonVal × List UInt8))
    (first : Bool) (bs : List UInt8) (acc : List JsonVal) :
    Option (JsonVal × List UInt8) :=
  let bs1 := skipWhitespace bs
  match bs1 with
  | b1 :: rest =>
    if b1 == 93 then some (.arr acc.reverse, rest)
    else
      let bs2Opt : Option (List UInt8) :=
        if first then some bs1
        else
          if b1 == 44 then
            let afterWs := skipWhitespace rest
            match afterWs with
            | b2 :: _ => if b2 == 93 then none else some afterWs
            | [] => some []
          else none
      match bs2Opt with
      | none => none
      | some bs2 =>
        match parseChild bs2 with
        | none => none
        | some (val, bs3) =>
          if _h : bs3.length < bs.length then
            parseArrayElems parseChild false bs3 (val :: acc)
          else none
  | [] => none
termination_by bs.length

def parseAny (fuel : Nat) (bs : List UInt8) : Option (JsonVal × List UInt8) :=
  let bs1 := skipWhitespace bs
  match bs1 with
  | [] => none
  | b :: rest =>
    if b == 123 then
      match fuel with
      | 0 => none
      | fuel' + 1 => parseMapEntries (parseAny fuel') true rest []
    else if b == 91 then
      match fuel with
      | 0 => none
      | fuel' + 1 => parseArrayElems (parseAny fuel') true rest []
    else if b == 34 then
      match parseString bs1 with
      | some (s, rem) => some (.str s, rem)
      | none => none
    else if b == 116 || b == 102 then
      match parseBool bs1 with
      | some (bv, rem) => some (.bool bv, rem)
      | none => none
    else if b == 110 then
      match parseNull bs1 with
      | some rem => some (.null, rem)
      | none => none
    else if b == 45 || isDigitByte b then
      match scanNumber bs1 with
      | none => none
      | some (isFloat, tok, rem) =>
        if isFloat then
          if decfloatAccepts tok then some (.numFloat tok, rem) else none
        else
          match parseSignedInt64 tok with
          | some n => some (.numInt n, rem)
          | none => none
    else none

def parseDocument (bs : List UInt8) : Option JsonVal :=
  if bs.isEmpty || !staysWithinTheNestingLaw bs then none
  else
    match parseAny jsonMaximumNestingDepth bs with
    | some (val, rest) =>
      if (skipWhitespace rest).isEmpty then some val else none
    | none => none

def jsonHasKey (v : JsonVal) (key : List UInt8) : Bool :=
  match v with
  | .obj entries => entries.any (fun e => e.1 == key)
  | _ => false

def firstNonEmptyField : List (List UInt8) → Option (List UInt8)
  | [] => none
  | f :: rest => if f.isEmpty then firstNonEmptyField rest else some f

def findFirstAbsentField (doc : JsonVal) : List (List UInt8) → Option (List UInt8)
  | [] => none
  | f :: rest =>
    if f.isEmpty then findFirstAbsentField doc rest
    else if jsonHasKey doc f then findFirstAbsentField doc rest
    else some f

def findFirstAbsentFieldInJson (jsonText : List UInt8) (requiredFields : List (List UInt8)) :
    Option (List UInt8) :=
  match parseDocument jsonText with
  | none => firstNonEmptyField requiredFields
  | some doc => findFirstAbsentField doc requiredFields

/-!
## 2. Declarative Specifications (independent of model loops)
-/

def IsRightTrimmed (raw trimmed : List UInt8) : Prop :=
  (∃ ws, raw = trimmed ++ ws ∧ ∀ b ∈ ws, isTrimByte b) ∧
  (trimmed = [] ∨ ∃ prefixBytes lastByte, trimmed = prefixBytes ++ [lastByte] ∧ ¬ isTrimByte lastByte)

def stepLineCol (pos : Nat × Nat) (b : UInt8) : Nat × Nat :=
  if b == 10 then (pos.1 + 1, 0) else (pos.1, pos.2 + 1)

def endLineCol (bs : List UInt8) : Nat × Nat :=
  bs.foldl stepLineCol (1, 0)

def DecimalValField : List UInt8 → Nat
  | [] => 0
  | b :: bs => (b.toNat - 48) * (10 ^ bs.length) + DecimalValField bs

def DecimalBytes (n : Nat) (bs : List UInt8) : Prop :=
  bs ≠ [] ∧
  (∀ b ∈ bs, 48 ≤ b.toNat ∧ b.toNat ≤ 57) ∧
  (bs.length = 1 ∨ bs.head? ≠ some 48) ∧
  DecimalValField bs = n

def asciiBytes (cs : List Char) : List UInt8 :=
  cs.map (fun c => UInt8.ofNat c.toNat)

def MissingFieldTextSpec (fieldName jsonText out : List UInt8) : Prop :=
  ∃ consumed ln col lnBytes colBytes,
    IsRightTrimmed jsonText consumed ∧
    endLineCol consumed = (ln, col) ∧
    ln ≥ 1 ∧
    DecimalBytes ln lnBytes ∧
    DecimalBytes col colBytes ∧
    out = asciiBytes ['m', 'i', 's', 's', 'i', 'n', 'g', ' ', 'f', 'i', 'e', 'l', 'd', ' ', '`'] ++
      fieldName ++
      asciiBytes ['`', ' ', 'a', 't', ' ', 'l', 'i', 'n', 'e', ' '] ++
      lnBytes ++
      asciiBytes [' ', 'c', 'o', 'l', 'u', 'm', 'n', ' '] ++
      colBytes

mutual
def ValidJsonVal : JsonVal → Prop
  | .null => True
  | .bool _ => True
  | .numInt n => int64Min ≤ n ∧ n ≤ int64Max
  | .numFloat tok => (∃ src rem, scanNumber src = some (true, tok, rem)) ∧ decfloatAccepts tok = true
  | .str _ => True
  | .arr elems => ValidJsonList elems
  | .obj entries => ValidJsonEntries entries

def ValidJsonList : List JsonVal → Prop
  | [] => True
  | e :: rest => ValidJsonVal e ∧ ValidJsonList rest

def ValidJsonEntries : List (List UInt8 × JsonVal) → Prop
  | [] => True
  | e :: rest => ValidJsonVal e.2 ∧ ValidJsonEntries rest
end

mutual
def jsonValDepth : JsonVal → Nat
  | .null => 0
  | .bool _ => 0
  | .numInt _ => 0
  | .numFloat _ => 0
  | .str _ => 0
  | .arr elems => 1 + jsonListDepth elems
  | .obj entries => 1 + jsonEntriesDepth entries

def jsonListDepth : List JsonVal → Nat
  | [] => 0
  | e :: rest => max (jsonValDepth e) (jsonListDepth rest)

def jsonEntriesDepth : List (List UInt8 × JsonVal) → Nat
  | [] => 0
  | e :: rest => max (jsonValDepth e.2) (jsonEntriesDepth rest)
end

private theorem validJsonList_iff (xs : List JsonVal) :
    ValidJsonList xs ↔ ∀ e ∈ xs, ValidJsonVal e := by
  induction xs with
  | nil => simp [ValidJsonList]
  | cons x rest ih =>
    simp [ValidJsonList, ih]

private theorem validJsonEntries_iff (xs : List (List UInt8 × JsonVal)) :
    ValidJsonEntries xs ↔ ∀ e ∈ xs, ValidJsonVal e.2 := by
  induction xs with
  | nil => simp [ValidJsonEntries]
  | cons x rest ih =>
    simp [ValidJsonEntries, ih]

private theorem jsonListDepth_le_iff (xs : List JsonVal) (d : Nat) :
    jsonListDepth xs ≤ d ↔ ∀ e ∈ xs, jsonValDepth e ≤ d := by
  induction xs with
  | nil => simp [jsonListDepth]
  | cons x rest ih =>
    simp [jsonListDepth, ih, Nat.max_le]

private theorem jsonEntriesDepth_le_iff (xs : List (List UInt8 × JsonVal)) (d : Nat) :
    jsonEntriesDepth xs ≤ d ↔ ∀ e ∈ xs, jsonValDepth e.2 ≤ d := by
  induction xs with
  | nil => simp [jsonEntriesDepth]
  | cons x rest ih =>
    simp [jsonEntriesDepth, ih, Nat.max_le]

def DeclarativeJsonDoc (jsonText : List UInt8) (doc : JsonVal) : Prop :=
  staysWithinTheNestingLaw jsonText = true ∧
  ValidJsonVal doc ∧
  jsonValDepth doc ≤ jsonMaximumNestingDepth ∧
  parseDocument jsonText = some doc

def FieldPresentInDoc (jsonText field : List UInt8) : Prop :=
  ∃ entries, parseDocument jsonText = some (.obj entries) ∧ ∃ v, (field, v) ∈ entries

def AbsentFieldSpec (jsonText : List UInt8) (requiredFields : List (List UInt8))
    (res : Option (List UInt8)) : Prop :=
  match res with
  | some out =>
    out ≠ [] ∧
    ¬ FieldPresentInDoc jsonText out ∧
    ∃ pfx sfx,
      requiredFields = pfx ++ [out] ++ sfx ∧
      ∀ f ∈ pfx, f = [] ∨ FieldPresentInDoc jsonText f
  | none =>
    ∀ f ∈ requiredFields, f = [] ∨ FieldPresentInDoc jsonText f

/-!
## 3. Theorems
-/

private theorem trimRightLoop_split (xs : List UInt8) :
    ∃ ws, xs = ws ++ trimRightLoop xs ∧ ∀ b ∈ ws, isTrimByte b := by
  induction xs with
  | nil =>
    exact ⟨[], rfl, by intro b hb; cases hb⟩
  | cons b rest ih =>
    rcases ih with ⟨ws, hEq, hAll⟩
    by_cases hTrim : isTrimByte b
    · refine ⟨b :: ws, ?_, ?_⟩
      · simp [trimRightLoop, hTrim]
        exact hEq
      · intro x hx
        simp at hx
        rcases hx with rfl | hx
        · exact hTrim
        · exact hAll x hx
    · refine ⟨[], ?_, by intro x hx; cases hx⟩
      simp [trimRightLoop, hTrim]

private theorem trimRightLoop_head_not_trim (xs : List UInt8) :
    trimRightLoop xs = [] ∨ ∃ h t, trimRightLoop xs = h :: t ∧ ¬ isTrimByte h := by
  induction xs with
  | nil =>
    left; rfl
  | cons b rest ih =>
    by_cases hTrim : isTrimByte b
    · simp only [trimRightLoop, hTrim, ↓reduceIte]
      exact ih
    · right
      refine ⟨b, rest, ?_, hTrim⟩
      simp [trimRightLoop, hTrim]

theorem trimRightBytes_spec (bs : List UInt8) : IsRightTrimmed bs (trimRightBytes bs) := by
  unfold IsRightTrimmed trimRightBytes
  constructor
  · rcases trimRightLoop_split bs.reverse with ⟨ws, hRev, hAll⟩
    refine ⟨ws.reverse, ?_, ?_⟩
    · have h1 := congrArg List.reverse hRev
      simp [List.reverse_append] at h1
      exact h1
    · intro b hb
      exact hAll b (List.mem_reverse.mp hb)
  · rcases trimRightLoop_head_not_trim bs.reverse with hNil | ⟨h, t, hCons, hNot⟩
    · left
      simp [hNil]
    · right
      refine ⟨t.reverse, h, ?_, hNot⟩
      simp [hCons]

private theorem trimRightLoop_append_all_trim (xs ys : List UInt8)
    (hAll : ∀ b ∈ xs, isTrimByte b) :
    trimRightLoop (xs ++ ys) = trimRightLoop ys := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    have hb : isTrimByte b := hAll b (by simp)
    have hRest : ∀ x ∈ rest, isTrimByte x := fun x hx => hAll x (by simp [hx])
    simp [trimRightLoop, hb, ih hRest]

theorem trimRightBytes_append_trim (bs ws : List UInt8) (hAll : ∀ b ∈ ws, isTrimByte b) :
    trimRightBytes (bs ++ ws) = trimRightBytes bs := by
  unfold trimRightBytes
  rw [List.reverse_append]
  rw [trimRightLoop_append_all_trim ws.reverse bs.reverse]
  intro b hb
  exact hAll b (List.mem_reverse.mp hb)

theorem trimRightBytes_idempotent (bs : List UInt8) :
    trimRightBytes (trimRightBytes bs) = trimRightBytes bs := by
  rcases trimRightBytes_spec bs with ⟨_, hEnd⟩
  rcases hEnd with hNil | ⟨pfx, last, hEq, hNot⟩
  · rw [hNil]
    rfl
  · rw [hEq]
    unfold trimRightBytes
    simp [List.reverse_append, trimRightLoop, hNot]

private theorem foldl_stepLineCol_fst_add (pos : Nat × Nat) (bs : List UInt8) :
    (bs.foldl stepLineCol pos).1 = pos.1 + countNewlines bs := by
  induction bs generalizing pos with
  | nil =>
    simp [countNewlines]
  | cons b rest ih =>
    by_cases hNl : b == 10
    · simp [List.foldl, stepLineCol, hNl, countNewlines, ih]
      omega
    · simp [List.foldl, stepLineCol, hNl, countNewlines, ih]

private theorem rindexOfByteAux_none_iff (bs : List UInt8) (t : UInt8) (idx : Nat) :
    rindexOfByteAux bs t idx = none ↔ t ∉ bs := by
  induction bs generalizing idx with
  | nil =>
    simp [rindexOfByteAux]
  | cons b rest ih =>
    simp only [rindexOfByteAux, List.mem_cons, not_or]
    cases hRec : rindexOfByteAux rest t (idx + 1) with
    | some j =>
      have hMem : t ∈ rest := by
        by_cases hm : t ∈ rest
        · exact hm
        · exfalso
          have hNone := (ih (idx + 1)).mpr hm
          rw [hNone] at hRec
          cases hRec
      constructor
      · intro h; cases h
      · intro ⟨_, hNotRest⟩; exact absurd hMem hNotRest
    | none =>
      have hNotRest : t ∉ rest := (ih (idx + 1)).mp hRec
      by_cases hEq : b == t
      · have hEq' : t = b := (beq_iff_eq.mp hEq).symm
        simp [hEq']
      · have hNe' : t ≠ b := fun h => hEq (beq_iff_eq.mpr h.symm)
        simp [hEq, hNe', hNotRest]

private theorem rindexOfByteAux_shift (bs : List UInt8) (t : UInt8) (idx : Nat) :
    rindexOfByteAux bs t (idx + 1) = (rindexOfByteAux bs t idx).map (· + 1) := by
  induction bs generalizing idx with
  | nil => rfl
  | cons b rest ih =>
    simp only [rindexOfByteAux]
    rw [ih (idx + 1)]
    cases hRec : rindexOfByteAux rest t (idx + 1) with
    | some _ => rfl
    | none =>
      by_cases hEq : b == t <;> simp [hEq]

private theorem rindexOfByteAux_some_lt (bs : List UInt8) (t : UInt8) (idx j : Nat)
    (h : rindexOfByteAux bs t idx = some j) :
    idx ≤ j ∧ j < idx + bs.length := by
  induction bs generalizing idx j with
  | nil =>
    simp [rindexOfByteAux] at h
  | cons b rest ih =>
    simp only [rindexOfByteAux] at h
    cases hRec : rindexOfByteAux rest t (idx + 1) with
    | some k =>
      rw [hRec] at h
      cases h
      have hk := ih (idx + 1) j hRec
      simp [List.length_cons]
      omega
    | none =>
      rw [hRec] at h
      by_cases hEq : b == t
      · simp [hEq] at h
        subst h
        simp [List.length_cons]
      · simp [hEq] at h

private theorem foldl_stepLineCol_snd_eq (pos : Nat × Nat) (bs : List UInt8) :
    (bs.foldl stepLineCol pos).2 =
      match rindexOfNewline bs with
      | some idx => bs.length - (idx + 1)
      | none => pos.2 + bs.length := by
  induction bs generalizing pos with
  | nil =>
    simp [rindexOfNewline, rindexOfByteAux]
  | cons b rest ih =>
    simp only [List.foldl, rindexOfNewline, rindexOfByteAux]
    rw [rindexOfByteAux_shift rest 10 0]
    have hIh := ih (stepLineCol pos b)
    simp only [rindexOfNewline] at hIh
    cases hRec : rindexOfByteAux rest 10 0 with
    | some j =>
      have _hj := rindexOfByteAux_some_lt rest 10 0 j hRec
      rw [hRec] at hIh
      simp at hIh ⊢
      rw [hIh]
    | none =>
      rw [hRec] at hIh
      simp at hIh ⊢
      by_cases hEq : b == 10
      · have hEq' : b = 10 := beq_iff_eq.mp hEq
        simp [stepLineCol, hEq'] at hIh ⊢
        rw [hIh]
      · have hNe' : b ≠ 10 := fun h => hEq (beq_iff_eq.mpr h)
        simp [stepLineCol, hNe'] at hIh ⊢
        rw [hIh]
        ac_rfl

theorem lineColOf_eq_endLineCol (bs : List UInt8) : lineColOf bs = endLineCol bs := by
  unfold lineColOf endLineCol lineStartIndex
  have h1 := foldl_stepLineCol_fst_add (1, 0) bs
  have h2 := foldl_stepLineCol_snd_eq (1, 0) bs
  ext
  · simp [h1]
  · simp only [h2]
    cases rindexOfNewline bs with
    | none => simp
    | some idx => simp

theorem missingFieldErrorText_trailing_blanks_invariant
    (fieldName s ws : List UInt8) (hAll : ∀ b ∈ ws, isTrimByte b) :
    missingFieldErrorText fieldName (s ++ ws) = missingFieldErrorText fieldName s := by
  unfold missingFieldErrorText
  rw [trimRightBytes_append_trim s ws hAll]

private theorem rindexOfByteAux_append_single (xs : List UInt8) (last t : UInt8) (i : Nat) :
    rindexOfByteAux (xs ++ [last]) t i =
      if last == t then some (i + xs.length) else rindexOfByteAux xs t i := by
  induction xs generalizing i with
  | nil =>
    simp [rindexOfByteAux]
  | cons x xs' ih =>
    simp only [List.cons_append, rindexOfByteAux, List.length_cons]
    rw [ih (i + 1)]
    by_cases hEq : last == t
    · simp [hEq]
      omega
    · simp [hEq]

theorem missingFieldErrorText_nonempty_trimmed_col_pos (s : List UInt8)
    (hNe : trimRightBytes s ≠ []) :
    (lineColOf (trimRightBytes s)).2 ≥ 1 := by
  rcases trimRightBytes_spec s with ⟨_, hEnd⟩
  rcases hEnd with hNil | ⟨pfx, last, hEq, hNotTrim⟩
  · exact absurd hNil hNe
  · have hNotNl : last ≠ 10 := by
      intro h10
      apply hNotTrim
      simp [isTrimByte, h10]
    unfold lineColOf lineStartIndex
    rw [hEq]
    cases hIdx : rindexOfNewline (pfx ++ [last]) with
    | none =>
      simp [List.length_append]
    | some idx =>
      have hLt := rindexOfByteAux_some_lt (pfx ++ [last]) 10 0 idx hIdx
      have hLastEq := rindexOfByteAux_append_single pfx last 10 0
      have hBeqFalse : (last == 10) = false := beq_false_of_ne hNotNl
      simp only [hBeqFalse, Bool.false_eq_true, ite_false] at hLastEq
      change rindexOfNewline (pfx ++ [last]) = rindexOfByteAux pfx 10 0 at hLastEq
      rw [hLastEq] at hIdx
      have hPfxLt := rindexOfByteAux_some_lt pfx 10 0 idx hIdx
      have _ := hLt
      simp [List.length_append]
      omega

private theorem countNewlines_le_length (bs : List UInt8) :
    countNewlines bs ≤ bs.length := by
  induction bs with
  | nil => simp [countNewlines]
  | cons b rest ih =>
    by_cases h : b == 10 <;> simp [countNewlines, h] <;> omega

private theorem countNewlines_zero_of_not_mem (bs : List UInt8) (hNot : (10 : UInt8) ∉ bs) :
    countNewlines bs = 0 := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at hNot
    have hx : (x == 10) = false := beq_false_of_ne (Ne.symm hNot.1)
    simp [countNewlines, hx, ih hNot.2]

private theorem countNewlines_plus_col_le_length_aux (bs : List UInt8) (ln : Nat) :
    countNewlines bs + (bs.foldl stepLineCol (ln, 0)).2 ≤ bs.length := by
  induction bs generalizing ln with
  | nil =>
    simp [countNewlines]
  | cons b rest ih =>
    by_cases h : b == 10
    · simp only [List.foldl, stepLineCol, h, ite_true, countNewlines, List.length_cons]
      have hRec := ih (ln + 1)
      omega
    · have hbFalse : (b == 10) = false := Bool.eq_false_iff.mpr h
      have hIfZero : (if b == 10 then 1 else 0) = 0 := by simp [hbFalse]
      have hStepEq : stepLineCol (ln, 0) b = (ln, 1) := by simp [stepLineCol, hbFalse]
      simp only [List.foldl, countNewlines, List.length_cons, hIfZero, hStepEq]
      have hSplit1 := foldl_stepLineCol_snd_eq (ln, 1) rest
      have hSplit0 := foldl_stepLineCol_snd_eq (ln, 0) rest
      cases hIdx : rindexOfNewline rest with
      | none =>
        have hNotMem : (10 : UInt8) ∉ rest :=
          (rindexOfByteAux_none_iff rest 10 0).mp hIdx
        have hNoNl := countNewlines_zero_of_not_mem rest hNotMem
        simp [hIdx] at hSplit1
        rw [hSplit1, hNoNl]
        simp [Nat.add_comm]
      | some idx =>
        have hRec := ih ln
        rw [hIdx] at hSplit1 hSplit0
        dsimp only at hSplit1 hSplit0
        rw [hSplit1]
        rw [hSplit0] at hRec
        omega

private theorem countNewlines_plus_col_le_length (bs : List UInt8) :
    countNewlines bs + (lineColOf bs).2 ≤ bs.length := by
  rw [lineColOf_eq_endLineCol]
  exact countNewlines_plus_col_le_length_aux bs 1

private theorem trimRightLoop_length_le (xs : List UInt8) :
    (trimRightLoop xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [trimRightLoop]
  | cons b rest ih =>
    by_cases h : isTrimByte b <;> simp [trimRightLoop, h] <;> omega

private theorem trimRightBytes_length_le (bs : List UInt8) :
    (trimRightBytes bs).length ≤ bs.length := by
  unfold trimRightBytes
  simpa [List.length_reverse] using trimRightLoop_length_le bs.reverse

theorem missingFieldErrorText_bounds_and_no_overflow (s : List UInt8)
    (hLen : s.length < 2 ^ 63 - 1) :
    let (ln, col) := lineColOf (trimRightBytes s)
    1 ≤ ln ∧ ln ≤ s.length + 1 ∧ col ≤ s.length ∧
    (ln - 1) + col ≤ s.length ∧ Int.ofNat ln ≤ int64Max := by
  dsimp
  have hTrimLen := trimRightBytes_length_le s
  have hSum := countNewlines_plus_col_le_length (trimRightBytes s)
  have hFst : (lineColOf (trimRightBytes s)).1 = 1 + countNewlines (trimRightBytes s) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hFst]; omega
  · rw [hFst]; omega
  · omega
  · rw [hFst]; omega
  · rw [hFst]; unfold int64Max; omega

private theorem uint8_toNat_ofNat_small (k : Nat) (hk : k < 256) :
    (UInt8.ofNat k).toNat = k := by
  simp only [UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hk

private theorem natDigitsRev_all_digits (n : Nat) :
    ∀ b ∈ natDigitsRev n, 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  intro b hb
  unfold natDigitsRev at hb
  by_cases hLt : n < 10
  · simp only [hLt, ↓reduceDIte, List.mem_singleton] at hb
    subst hb
    rw [uint8_toNat_ofNat_small (48 + n) (by omega)]
    omega
  · simp only [hLt, ↓reduceDIte, List.mem_cons] at hb
    rcases hb with rfl | hMem
    · rw [uint8_toNat_ofNat_small (48 + n % 10) (by omega)]
      omega
    · exact natDigitsRev_all_digits (n / 10) b hMem
termination_by n

private theorem natBytes_all_digits (n : Nat) :
    ∀ b ∈ natBytes n, 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  intro b hb
  exact natDigitsRev_all_digits n b (List.mem_reverse.mp hb)

private def decodeDigits (bs : List UInt8) (acc : Nat) : Nat :=
  match bs with
  | [] => acc
  | b :: rest => decodeDigits rest (acc * 10 + (b.toNat - 48))

private theorem decodeDigits_append_single (xs : List UInt8) (b : UInt8) (acc : Nat) :
    decodeDigits (xs ++ [b]) acc = decodeDigits xs acc * 10 + (b.toNat - 48) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x rest ih =>
    simp [decodeDigits, ih]

private theorem decodeDigits_natDigitsRev (n : Nat) : decodeDigits (natDigitsRev n).reverse 0 = n := by
  unfold natDigitsRev
  by_cases hLt : n < 10
  · simp only [hLt, ↓reduceDIte, List.reverse_cons, List.reverse_nil, List.nil_append, decodeDigits]
    rw [uint8_toNat_ofNat_small (48 + n) (by omega)]
    omega
  · simp only [hLt, ↓reduceDIte, List.reverse_cons]
    rw [decodeDigits_append_single]
    have hRec := decodeDigits_natDigitsRev (n / 10)
    rw [hRec, uint8_toNat_ofNat_small (48 + n % 10) (by omega)]
    omega
termination_by n

private theorem decodeDigits_natBytes (n : Nat) : decodeDigits (natBytes n) 0 = n :=
  decodeDigits_natDigitsRev n

private theorem msgPrefix_eq_ascii :
    msgPrefixBytes = asciiBytes ['m', 'i', 's', 's', 'i', 'n', 'g', ' ', 'f', 'i', 'e', 'l', 'd', ' ', '`'] := by
  decide
private theorem msgLine_eq_ascii :
    msgLineBytes = asciiBytes ['`', ' ', 'a', 't', ' ', 'l', 'i', 'n', 'e', ' '] := by
  decide
private theorem msgCol_eq_ascii :
    msgColBytes = asciiBytes [' ', 'c', 'o', 'l', 'u', 'm', 'n', ' '] := by
  decide

private theorem natDigitsRev_nonempty (n : Nat) : natDigitsRev n ≠ [] := by
  unfold natDigitsRev
  by_cases h : n < 10 <;> simp [h]

private theorem natDigitsRev_last_ne_zero (n : Nat) (hPos : n ≥ 1) :
    (natDigitsRev n).reverse.head? ≠ some 48 := by
  unfold natDigitsRev
  by_cases h : n < 10
  · simp only [h, ↓reduceDIte, List.reverse_cons, List.reverse_nil, List.nil_append, List.head?_cons]
    intro heq
    have h48 : (UInt8.ofNat (48 + n)).toNat = 48 := by
      have : UInt8.ofNat (48 + n) = 48 := Option.some.inj heq
      rw [this]; rfl
    rw [uint8_toNat_ofNat_small (48 + n) (by omega)] at h48
    omega
  · simp only [h, ↓reduceDIte, List.reverse_cons]
    have hne : natDigitsRev (n / 10) ≠ [] := natDigitsRev_nonempty (n / 10)
    have hrev_ne : (natDigitsRev (n / 10)).reverse ≠ [] := by
      intro hr
      exact hne (by simpa using congrArg List.reverse hr)
    cases hrev : (natDigitsRev (n / 10)).reverse with
    | nil => exact absurd hrev hrev_ne
    | cons hd tl =>
      simp only [List.cons_append, List.head?_cons]
      have hrec := natDigitsRev_last_ne_zero (n / 10) (by omega)
      rw [hrev] at hrec
      exact hrec
termination_by n

private theorem decimalValField_append_single (xs : List UInt8) (b : UInt8)
    (_hb : 48 ≤ b.toNat ∧ b.toNat ≤ 57) :
    DecimalValField (xs ++ [b]) = DecimalValField xs * 10 + (b.toNat - 48) := by
  induction xs with
  | nil => simp [DecimalValField]
  | cons x rest ih =>
    simp only [List.cons_append, DecimalValField, List.length_append, List.length_singleton]
    rw [ih, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc]
    omega

private theorem decimalValField_natDigitsRev (n : Nat) :
    DecimalValField (natDigitsRev n).reverse = n := by
  unfold natDigitsRev
  by_cases hLt : n < 10
  · simp only [hLt, ↓reduceDIte, List.reverse_cons, List.reverse_nil, List.nil_append, DecimalValField,
      List.length_nil, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    rw [uint8_toNat_ofNat_small (48 + n) (by omega)]
    omega
  · simp only [hLt, ↓reduceDIte, List.reverse_cons]
    rw [decimalValField_append_single _ _ (by
      rw [uint8_toNat_ofNat_small (48 + n % 10) (by omega)]; omega)]
    rw [decimalValField_natDigitsRev (n / 10), uint8_toNat_ofNat_small (48 + n % 10) (by omega)]
    omega
termination_by n

private theorem natBytes_meets_DecimalBytes (n : Nat) : DecimalBytes n (natBytes n) := by
  unfold DecimalBytes natBytes
  refine ⟨?_, natBytes_all_digits n, ?_, decimalValField_natDigitsRev n⟩
  · intro h
    have := congrArg List.length h
    have hne := natDigitsRev_nonempty n
    cases hrev : natDigitsRev n with
    | nil => exact hne hrev
    | cons a t => rw [hrev] at this; simp at this
  · by_cases h0 : n = 0
    · subst h0
      left
      unfold natDigitsRev
      simp
    · right; exact natDigitsRev_last_ne_zero n (by omega)

theorem missingFieldErrorText_meets_spec (fieldName jsonText : List UInt8) :
    MissingFieldTextSpec fieldName jsonText (missingFieldErrorText fieldName jsonText) := by
  unfold MissingFieldTextSpec missingFieldErrorText
  refine ⟨trimRightBytes jsonText, (lineColOf (trimRightBytes jsonText)).1,
    (lineColOf (trimRightBytes jsonText)).2,
    natBytes (lineColOf (trimRightBytes jsonText)).1,
    natBytes (lineColOf (trimRightBytes jsonText)).2,
    trimRightBytes_spec jsonText, ?_, ?_,
    natBytes_meets_DecimalBytes _, natBytes_meets_DecimalBytes _, ?_⟩
  · rw [← lineColOf_eq_endLineCol]
  · simp [lineColOf]
  · rw [← msgPrefix_eq_ascii, ← msgLine_eq_ascii, ← msgCol_eq_ascii]

theorem missingFieldErrorText_format_specifier_safe (fieldName jsonText : List UInt8) :
    ∃ tail,
      missingFieldErrorText fieldName jsonText =
        asciiBytes ['m', 'i', 's', 's', 'i', 'n', 'g', ' ', 'f', 'i', 'e', 'l', 'd', ' ', '`'] ++
          fieldName ++
          asciiBytes ['`', ' ', 'a', 't', ' ', 'l', 'i', 'n', 'e', ' '] ++
          tail := by
  unfold missingFieldErrorText
  rw [← msgPrefix_eq_ascii, ← msgLine_eq_ascii]
  refine ⟨natBytes (lineColOf (trimRightBytes jsonText)).1 ++ msgColBytes ++
    natBytes (lineColOf (trimRightBytes jsonText)).2, ?_⟩
  simp [List.append_assoc]

theorem missingFieldErrorText_splices_unsanitized_fieldName
    (fieldName jsonText : List UInt8) (sub : List UInt8)
    (hSub : ∃ p s, fieldName = p ++ sub ++ s) :
    ∃ p' s', missingFieldErrorText fieldName jsonText = p' ++ sub ++ s' := by
  rcases hSub with ⟨p, s, rfl⟩
  unfold missingFieldErrorText
  refine ⟨msgPrefixBytes ++ p, s ++ msgLineBytes ++
    natBytes (lineColOf (trimRightBytes jsonText)).1 ++ msgColBytes ++
    natBytes (lineColOf (trimRightBytes jsonText)).2, ?_⟩
  simp [List.append_assoc]

private theorem natBytes_inj (m n : Nat) (h : natBytes m = natBytes n) : m = n := by
  have hm := decodeDigits_natBytes m
  have hn := decodeDigits_natBytes n
  rw [h] at hm
  omega

private theorem list_digits_eq_of_append_sep {a1 a2 b1 b2 sep : List UInt8}
    (hSepNotEmpty : sep ≠ [])
    (hSepHead : ∀ h t, sep = h :: t → ¬ (48 ≤ h.toNat ∧ h.toNat ≤ 57))
    (ha1 : ∀ x ∈ a1, 48 ≤ x.toNat ∧ x.toNat ≤ 57)
    (ha2 : ∀ x ∈ a2, 48 ≤ x.toNat ∧ x.toNat ≤ 57)
    (hEq : a1 ++ sep ++ b1 = a2 ++ sep ++ b2) :
    a1 = a2 ∧ b1 = b2 := by
  induction a1 generalizing a2 with
  | nil =>
    cases a2 with
    | nil =>
      simp only [List.nil_append] at hEq
      exact ⟨rfl, List.append_cancel_left hEq⟩
    | cons x2 rest2 =>
      cases hSep : sep with
      | nil => exact absurd hSep hSepNotEmpty
      | cons sh st =>
        rw [hSep] at hEq
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hEq
        have hx2 := ha2 x2 (by simp)
        have hSh := hSepHead sh st hSep
        rw [hEq.1] at hSh
        exact absurd hx2 hSh
  | cons x1 rest1 ih =>
    cases a2 with
    | nil =>
      cases hSep : sep with
      | nil => exact absurd hSep hSepNotEmpty
      | cons sh st =>
        rw [hSep] at hEq
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hEq
        have hx1 := ha1 x1 (by simp)
        have hSh := hSepHead sh st hSep
        rw [← hEq.1] at hSh
        exact absurd hx1 hSh
    | cons x2 rest2 =>
      simp only [List.cons_append] at hEq
      have hx : x1 = x2 := (List.cons.inj hEq).1
      have hRest : rest1 ++ sep ++ b1 = rest2 ++ sep ++ b2 := (List.cons.inj hEq).2
      have hRec := ih
        (fun x h => ha1 x (by simp [h]))
        (fun x h => ha2 x (by simp [h]))
        hRest
      exact ⟨by rw [hx, hRec.1], hRec.2⟩

theorem missingFieldErrorText_pos_unique (fieldName s1 s2 : List UInt8)
    (hEq : missingFieldErrorText fieldName s1 = missingFieldErrorText fieldName s2) :
    lineColOf (trimRightBytes s1) = lineColOf (trimRightBytes s2) := by
  unfold missingFieldErrorText at hEq
  dsimp at hEq
  simp only [List.append_assoc] at hEq
  have h1 := List.append_cancel_left hEq
  have h2 := List.append_cancel_left h1
  have h3 := List.append_cancel_left h2
  have h3' :
      natBytes (lineColOf (trimRightBytes s1)).1 ++ msgColBytes ++
          natBytes (lineColOf (trimRightBytes s1)).2 =
        natBytes (lineColOf (trimRightBytes s2)).1 ++ msgColBytes ++
          natBytes (lineColOf (trimRightBytes s2)).2 := by
    simpa [List.append_assoc] using h3
  have hSplit := list_digits_eq_of_append_sep
    (sep := msgColBytes)
    (by decide)
    (by
      intro h t hSep
      have : h = 32 := by
        cases hSep
        rfl
      subst this
      decide)
    (natBytes_all_digits (lineColOf (trimRightBytes s1)).1)
    (natBytes_all_digits (lineColOf (trimRightBytes s2)).1)
    h3'
  have hLn : (lineColOf (trimRightBytes s1)).1 = (lineColOf (trimRightBytes s2)).1 :=
    natBytes_inj _ _ hSplit.1
  have hCol : (lineColOf (trimRightBytes s1)).2 = (lineColOf (trimRightBytes s2)).2 :=
    natBytes_inj _ _ hSplit.2
  ext <;> assumption

private theorem jsonHasKey_iff_present (doc : JsonVal) (f : List UInt8) :
    jsonHasKey doc f = true ↔ ∃ entries, doc = .obj entries ∧ ∃ v, (f, v) ∈ entries := by
  cases doc with
  | obj entries =>
    simp only [jsonHasKey, List.any_eq_true, beq_iff_eq, JsonVal.obj.injEq]
    constructor
    · rintro ⟨⟨k, v⟩, hMem, rfl⟩
      exact ⟨entries, rfl, v, hMem⟩
    · rintro ⟨_, rfl, v, hMem⟩
      exact ⟨(f, v), hMem, rfl⟩
  | null => simp [jsonHasKey]
  | bool _ => simp [jsonHasKey]
  | numInt _ => simp [jsonHasKey]
  | numFloat _ => simp [jsonHasKey]
  | str _ => simp [jsonHasKey]
  | arr _ => simp [jsonHasKey]

private theorem fieldPresent_iff_doc_hasKey (jsonText f : List UInt8) :
    FieldPresentInDoc jsonText f ↔
      ∃ doc, parseDocument jsonText = some doc ∧ jsonHasKey doc f = true := by
  unfold FieldPresentInDoc
  constructor
  · rintro ⟨entries, hDoc, v, hMem⟩
    refine ⟨.obj entries, hDoc, ?_⟩
    exact (jsonHasKey_iff_present (.obj entries) f).mpr ⟨entries, rfl, v, hMem⟩
  · rintro ⟨doc, hDoc, hKey⟩
    rcases (jsonHasKey_iff_present doc f).mp hKey with ⟨entries, rfl, v, hMem⟩
    exact ⟨entries, hDoc, v, hMem⟩

private theorem firstNonEmptyField_spec (fields : List (List UInt8)) (res : Option (List UInt8))
    (hNoDoc : ∀ f, ¬ FieldPresentInDoc jsonText f) :
    firstNonEmptyField fields = res ↔ AbsentFieldSpec jsonText fields res := by
  induction fields generalizing res with
  | nil =>
    cases res with
    | none => simp [firstNonEmptyField, AbsentFieldSpec]
    | some out =>
      simp only [firstNonEmptyField, AbsentFieldSpec]
      constructor
      · intro h; cases h
      · rintro ⟨_, _, pfx, sfx, hEq, _⟩
        have hLen := congrArg List.length hEq
        simp at hLen
  | cons f rest ih =>
    by_cases hEmpty : f.isEmpty
    · have hNil : f = [] := List.isEmpty_iff.mp hEmpty
      subst hNil
      simp only [firstNonEmptyField, List.isEmpty_nil, ite_true]
      rw [ih res]
      cases res with
      | none =>
        simp [AbsentFieldSpec]
      | some out =>
        simp only [AbsentFieldSpec]
        constructor
        · rintro ⟨hNe, hNotPres, pfx, sfx, hEq, hAll⟩
          refine ⟨hNe, hNotPres, [] :: pfx, sfx, by simpa using hEq, ?_⟩
          intro g hg
          simp at hg
          rcases hg with rfl | hg
          · left; rfl
          · exact hAll g hg
        · rintro ⟨hNe, hNotPres, pfx, sfx, hEq, hAll⟩
          cases pfx with
          | nil =>
            simp at hEq
            exact absurd hEq.1 hNe
          | cons p0 pRest =>
            simp only [List.cons_append, List.cons.injEq] at hEq
            refine ⟨hNe, hNotPres, pRest, sfx, hEq.2, ?_⟩
            intro g hg
            exact hAll g (by simp [hg])
    · have hNe : f ≠ [] := fun h => hEmpty (List.isEmpty_iff.mpr h)
      have hEmptyFalse : f.isEmpty = false := Bool.eq_false_iff.mpr hEmpty
      simp only [firstNonEmptyField, hEmptyFalse, Bool.false_eq_true, ite_false]
      cases res with
      | none =>
        simp only [AbsentFieldSpec]
        constructor
        · intro h; cases h
        · intro hAll
          have hf := hAll f (by simp)
          rcases hf with rfl | hPres
          · exact absurd rfl hNe
          · exact absurd hPres (hNoDoc f)
      | some out =>
        simp only [AbsentFieldSpec]
        constructor
        · intro h
          cases h
          refine ⟨hNe, hNoDoc f, [], rest, rfl, by intro g hg; cases hg⟩
        · rintro ⟨_, _, pfx, sfx, hEq, hAll⟩
          cases pfx with
          | nil =>
            simp at hEq
            rw [hEq.1]
          | cons p0 pRest =>
            simp at hEq
            have hp0 := hAll p0 (by simp)
            rw [← hEq.1] at hp0
            rcases hp0 with rfl | hPres
            · exact absurd rfl hNe
            · exact absurd hPres (hNoDoc f)

private theorem findFirstAbsentField_spec (jsonText : List UInt8) (doc : JsonVal)
    (hDoc : parseDocument jsonText = some doc) (fields : List (List UInt8))
    (res : Option (List UInt8)) :
    findFirstAbsentField doc fields = res ↔ AbsentFieldSpec jsonText fields res := by
  induction fields generalizing res with
  | nil =>
    cases res with
    | none => simp [findFirstAbsentField, AbsentFieldSpec]
    | some out =>
      simp only [findFirstAbsentField, AbsentFieldSpec]
      constructor
      · intro h; cases h
      · rintro ⟨_, _, pfx, sfx, hEq, _⟩
        have hLen := congrArg List.length hEq
        simp at hLen
  | cons f rest ih =>
    by_cases hEmpty : f.isEmpty
    · have hNil : f = [] := List.isEmpty_iff.mp hEmpty
      subst hNil
      simp only [findFirstAbsentField, List.isEmpty_nil, ite_true]
      rw [ih res]
      cases res with
      | none =>
        simp [AbsentFieldSpec]
      | some out =>
        simp only [AbsentFieldSpec]
        constructor
        · rintro ⟨hNe, hNotPres, pfx, sfx, hEq, hAll⟩
          refine ⟨hNe, hNotPres, [] :: pfx, sfx, by simpa using hEq, ?_⟩
          intro g hg
          simp at hg
          rcases hg with rfl | hg
          · left; rfl
          · exact hAll g hg
        · rintro ⟨hNe, hNotPres, pfx, sfx, hEq, hAll⟩
          cases pfx with
          | nil =>
            simp at hEq
            exact absurd hEq.1 hNe
          | cons p0 pRest =>
            simp only [List.cons_append, List.cons.injEq] at hEq
            refine ⟨hNe, hNotPres, pRest, sfx, hEq.2, ?_⟩
            intro g hg
            exact hAll g (by simp [hg])
    · have hNe : f ≠ [] := fun h => hEmpty (List.isEmpty_iff.mpr h)
      have hEmptyFalse : f.isEmpty = false := Bool.eq_false_iff.mpr hEmpty
      by_cases hKey : jsonHasKey doc f
      · have hPres : FieldPresentInDoc jsonText f :=
          (fieldPresent_iff_doc_hasKey jsonText f).mpr ⟨doc, hDoc, hKey⟩
        simp only [findFirstAbsentField, hEmptyFalse, Bool.false_eq_true, ite_false, hKey, ite_true]
        rw [ih res]
        cases res with
        | none =>
          simp [AbsentFieldSpec, hPres]
        | some out =>
          simp only [AbsentFieldSpec]
          constructor
          · rintro ⟨hOutNe, hOutNotPres, pfx, sfx, hEq, hAll⟩
            refine ⟨hOutNe, hOutNotPres, f :: pfx, sfx, by simpa using hEq, ?_⟩
            intro g hg
            simp at hg
            rcases hg with rfl | hg
            · right; exact hPres
            · exact hAll g hg
          · rintro ⟨hOutNe, hOutNotPres, pfx, sfx, hEq, hAll⟩
            cases pfx with
            | nil =>
              simp at hEq
              rw [← hEq.1] at hOutNotPres
              exact absurd hPres hOutNotPres
            | cons p0 pRest =>
              simp only [List.cons_append, List.cons.injEq] at hEq
              refine ⟨hOutNe, hOutNotPres, pRest, sfx, hEq.2, ?_⟩
              intro g hg
              exact hAll g (by simp [hg])
      · have hNotPres : ¬ FieldPresentInDoc jsonText f := by
          intro hP
          rcases (fieldPresent_iff_doc_hasKey jsonText f).mp hP with ⟨doc', hDoc', hKey'⟩
          rw [hDoc] at hDoc'
          cases hDoc'
          exact hKey hKey'
        have hKeyFalse : jsonHasKey doc f = false := Bool.eq_false_iff.mpr hKey
        simp only [findFirstAbsentField, hEmptyFalse, hKeyFalse, Bool.false_eq_true, ite_false]
        cases res with
        | none =>
          simp only [AbsentFieldSpec]
          constructor
          · intro h; cases h
          · intro hAll
            rcases hAll f (by simp) with rfl | hP
            · exact absurd rfl hNe
            · exact absurd hP hNotPres
        | some out =>
          simp only [AbsentFieldSpec]
          constructor
          · intro h
            cases h
            exact ⟨hNe, hNotPres, [], rest, rfl, by intro g hg; cases hg⟩
          · rintro ⟨_, _, pfx, sfx, hEq, hAll⟩
            cases pfx with
            | nil =>
              simp at hEq
              rw [hEq.1]
            | cons p0 pRest =>
              simp at hEq
              have hp0 := hAll p0 (by simp)
              rw [← hEq.1] at hp0
              rcases hp0 with rfl | hP
              · exact absurd rfl hNe
              · exact absurd hP hNotPres

theorem findFirstAbsentFieldInJson_meets_spec
    (jsonText : List UInt8) (fields : List (List UInt8)) (res : Option (List UInt8)) :
    findFirstAbsentFieldInJson jsonText fields = res ↔ AbsentFieldSpec jsonText fields res := by
  unfold findFirstAbsentFieldInJson
  cases hDoc : parseDocument jsonText with
  | none =>
    apply firstNonEmptyField_spec
    intro f hPres
    rcases hPres with ⟨entries, hSome, _⟩
    rw [hDoc] at hSome
    cases hSome
  | some doc =>
    exact findFirstAbsentField_spec jsonText doc hDoc fields res

private theorem firstNonEmptyField_eq_find (fields : List (List UInt8)) :
    firstNonEmptyField fields = fields.find? (fun f => !f.isEmpty) := by
  induction fields with
  | nil => rfl
  | cons f rest ih =>
    by_cases hEmpty : f.isEmpty
    · simp [firstNonEmptyField, List.find?, hEmpty, ih]
    · simp [firstNonEmptyField, List.find?, hEmpty]

theorem findFirstAbsentFieldInJson_unparsable_or_nonobject
    (jsonText : List UInt8) (fields : List (List UInt8))
    (hNotObj : parseDocument jsonText = none ∨ ∀ entries, parseDocument jsonText ≠ some (.obj entries)) :
    findFirstAbsentFieldInJson jsonText fields = fields.find? (fun f => !f.isEmpty) := by
  unfold findFirstAbsentFieldInJson
  cases hDoc : parseDocument jsonText with
  | none =>
    exact firstNonEmptyField_eq_find fields
  | some doc =>
    have hNonObj : ∀ entries, doc ≠ .obj entries := by
      rcases hNotObj with hNone | hAll
      · rw [hDoc] at hNone; cases hNone
      · intro entries hEq
        subst hEq
        exact hAll entries hDoc
    have hNoKey : ∀ f, jsonHasKey doc f = false := by
      intro f
      cases doc with
      | obj entries => exact absurd rfl (hNonObj entries)
      | null => rfl
      | bool _ => rfl
      | numInt _ => rfl
      | numFloat _ => rfl
      | str _ => rfl
      | arr _ => rfl
    induction fields with
    | nil => rfl
    | cons f rest ih =>
      by_cases hEmpty : f.isEmpty
      · simp [findFirstAbsentField, List.find?, hEmpty, ih]
      · simp [findFirstAbsentField, List.find?, hEmpty, hNoKey f]

theorem findFirstAbsentFieldInJson_empty_fields_ignored
    (jsonText : List UInt8) (fields : List (List UInt8)) :
    findFirstAbsentFieldInJson jsonText (fields.filter (fun f => !f.isEmpty)) =
      findFirstAbsentFieldInJson jsonText fields := by
  unfold findFirstAbsentFieldInJson
  cases parseDocument jsonText with
  | none =>
    induction fields with
    | nil => rfl
    | cons f rest ih =>
      by_cases hEmpty : f.isEmpty
      · simp [List.filter, firstNonEmptyField, hEmpty, ih]
      · simp [List.filter, firstNonEmptyField, hEmpty]
  | some doc =>
    induction fields with
    | nil => rfl
    | cons f rest ih =>
      by_cases hEmpty : f.isEmpty
      · simp [List.filter, findFirstAbsentField, hEmpty, ih]
      · by_cases hKey : jsonHasKey doc f
        · simp [List.filter, findFirstAbsentField, hEmpty, hKey, ih]
        · simp [List.filter, findFirstAbsentField, hEmpty, hKey]

theorem findFirstAbsentFieldInJson_explicit_null_preserves_later
    (jsonText k : List UInt8) (entries : List (List UInt8 × JsonVal))
    (rest : List (List UInt8))
    (hDoc : parseDocument jsonText = some (.obj entries))
    (hNull : (k, .null) ∈ entries) :
    findFirstAbsentFieldInJson jsonText (k :: rest) =
      findFirstAbsentFieldInJson jsonText rest := by
  unfold findFirstAbsentFieldInJson
  rw [hDoc]
  have hKey : jsonHasKey (.obj entries) k = true :=
    (jsonHasKey_iff_present (.obj entries) k).mpr ⟨entries, rfl, .null, hNull⟩
  by_cases hEmpty : k.isEmpty <;> simp [findFirstAbsentField, hEmpty, hKey]

theorem findFirstAbsentFieldInJson_explicit_null_present
    (jsonText k : List UInt8) (entries : List (List UInt8 × JsonVal))
    (hDoc : parseDocument jsonText = some (.obj entries))
    (hNull : (k, .null) ∈ entries) :
    findFirstAbsentFieldInJson jsonText [k] = none := by
  rw [findFirstAbsentFieldInJson_explicit_null_preserves_later jsonText k entries [] hDoc hNull]
  unfold findFirstAbsentFieldInJson
  cases parseDocument jsonText <;> rfl

private theorem firstNonEmptyField_first_order_wins
    (pfx : List (List UInt8)) (f : List UInt8) (sfx : List (List UInt8)) (out : List UInt8)
    (hFound : firstNonEmptyField (pfx ++ f :: sfx) = some out)
    (hNotEarly : out ∉ pfx ∧ out ≠ f) :
    f = [] := by
  induction pfx with
  | nil =>
    simp only [List.nil_append] at hFound
    by_cases hEmpty : f.isEmpty
    · exact List.isEmpty_iff.mp hEmpty
    · simp [firstNonEmptyField, hEmpty] at hFound
      exact absurd hFound.symm hNotEarly.2
  | cons p0 pRest ih =>
    simp only [List.cons_append] at hFound
    have hNotEarly' : out ∉ pRest ∧ out ≠ f :=
      ⟨fun hm => hNotEarly.1 (by simp [hm]), hNotEarly.2⟩
    by_cases hp0 : p0.isEmpty
    · simp [firstNonEmptyField, hp0] at hFound
      exact ih hFound hNotEarly'
    · simp [firstNonEmptyField, hp0] at hFound
      exact absurd hFound.symm (fun h => hNotEarly.1 (by simp [h]))

private theorem findFirstAbsentField_first_order_wins
    (doc : JsonVal) (pfx : List (List UInt8)) (f : List UInt8)
    (sfx : List (List UInt8)) (out : List UInt8)
    (hFound : findFirstAbsentField doc (pfx ++ f :: sfx) = some out)
    (hNotEarly : out ∉ pfx ∧ out ≠ f) :
    f = [] ∨ jsonHasKey doc f = true := by
  induction pfx with
  | nil =>
    simp only [List.nil_append] at hFound
    by_cases hEmpty : f.isEmpty
    · left; exact List.isEmpty_iff.mp hEmpty
    · by_cases hKey : jsonHasKey doc f
      · right; exact hKey
      · simp [findFirstAbsentField, hEmpty, hKey] at hFound
        exact absurd hFound.symm hNotEarly.2
  | cons p0 pRest ih =>
    simp only [List.cons_append] at hFound
    have hNotEarly' : out ∉ pRest ∧ out ≠ f :=
      ⟨fun hm => hNotEarly.1 (by simp [hm]), hNotEarly.2⟩
    by_cases hp0 : p0.isEmpty
    · simp [findFirstAbsentField, hp0] at hFound
      exact ih hFound hNotEarly'
    · by_cases hKey0 : jsonHasKey doc p0
      · simp [findFirstAbsentField, hp0, hKey0] at hFound
        exact ih hFound hNotEarly'
      · simp [findFirstAbsentField, hp0, hKey0] at hFound
        exact absurd hFound.symm (fun h => hNotEarly.1 (by simp [h]))

theorem findFirstAbsentFieldInJson_first_order_wins
    (jsonText : List UInt8) (pfx : List (List UInt8)) (f : List UInt8)
    (sfx : List (List UInt8)) (out : List UInt8)
    (hFound : findFirstAbsentFieldInJson jsonText (pfx ++ [f] ++ sfx) = some out)
    (hNotEarly : out ∉ pfx ∧ out ≠ f) :
    f = [] ∨ FieldPresentInDoc jsonText f := by
  unfold findFirstAbsentFieldInJson at hFound
  simp only [List.append_assoc, List.singleton_append] at hFound
  cases hDoc : parseDocument jsonText with
  | none =>
    rw [hDoc] at hFound
    left
    exact firstNonEmptyField_first_order_wins pfx f sfx out hFound hNotEarly
  | some doc =>
    rw [hDoc] at hFound
    rcases findFirstAbsentField_first_order_wins doc pfx f sfx out hFound hNotEarly with hNil | hKey
    · left; exact hNil
    · right; exact (fieldPresent_iff_doc_hasKey jsonText f).mpr ⟨doc, hDoc, hKey⟩

private theorem staysWithinTheNestingLawAux_placeholder_removed : True := trivial

theorem parseDocument_empty_none : parseDocument [] = none := rfl

theorem parseDocument_empty_object : parseDocument [123, 125] = some (.obj []) := by
  have hLaw : staysWithinTheNestingLaw [123, 125] = true := by decide
  unfold parseDocument
  rw [hLaw]
  simp only [List.isEmpty_cons, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false]
  unfold parseAny skipWhitespace isJsonWs jsonMaximumNestingDepth
  unfold parseMapEntries
  simp [skipWhitespace, isJsonWs]

theorem findFirstAbsentFieldInJson_empty_object (fields : List (List UInt8)) :
    findFirstAbsentFieldInJson [123, 125] fields = fields.find? (fun f => !f.isEmpty) := by
  unfold findFirstAbsentFieldInJson
  rw [parseDocument_empty_object]
  induction fields with
  | nil => rfl
  | cons f rest ih =>
    by_cases hEmpty : f.isEmpty
    · simp [findFirstAbsentField, List.find?, hEmpty, ih]
    · simp [findFirstAbsentField, jsonHasKey, List.find?, hEmpty]

theorem jsonHasKey_duplicate_key_invariant (k : List UInt8) (v1 v2 : JsonVal)
    (entries : List (List UInt8 × JsonVal)) :
    jsonHasKey (.obj ((k, v2) :: entries)) k = true ∧
    ((∃ v, (k, v) ∈ entries) → jsonHasKey (.obj entries) k = true) ∧
    (jsonHasKey (.obj ((k, v1) :: (k, v2) :: entries)) k = true) := by
  refine ⟨by simp [jsonHasKey], ?_, by simp [jsonHasKey]⟩
  rintro ⟨v, hv⟩
  exact (jsonHasKey_iff_present (.obj entries) k).mpr ⟨entries, rfl, v, hv⟩

theorem findFirstAbsentFieldInJson_ignores_nested_child_keys
    (jsonText k : List UInt8) (entries : List (List UInt8 × JsonVal))
    (hDoc : parseDocument jsonText = some (.obj entries))
    (hTopAbsent : ∀ v, (k, v) ∉ entries)
    (hNe : k ≠ []) :
    findFirstAbsentFieldInJson jsonText [k] = some k := by
  unfold findFirstAbsentFieldInJson
  rw [hDoc]
  have hkEmpty : k.isEmpty = false := by
    cases k with
    | nil => exact absurd rfl hNe
    | cons _ _ => rfl
  have hkHas : jsonHasKey (.obj entries) k = false := by
    cases hk : jsonHasKey (.obj entries) k with
    | false => rfl
    | true =>
      exfalso
      rcases (jsonHasKey_iff_present (.obj entries) k).mp hk with ⟨_, hEq, v, hMem⟩
      cases hEq
      exact hTopAbsent v hMem
  simp [findFirstAbsentField, hkEmpty, hkHas]

private theorem parseSignedInt64Digits_bounds (neg : Bool) (ds : List UInt8) (acc n : Int)
    (hacc : int64Min ≤ acc ∧ acc ≤ int64Max)
    (h : parseSignedInt64Digits neg ds acc = some n) :
    int64Min ≤ n ∧ n ≤ int64Max := by
  induction ds generalizing acc with
  | nil => cases h; exact hacc
  | cons b rest ih =>
    unfold parseSignedInt64Digits at h
    dsimp only at h
    by_cases hBad : (if neg then acc * 10 - Int.ofNat (b.toNat - 48) else acc * 10 + Int.ofNat (b.toNat - 48)) < int64Min ∨
        (if neg then acc * 10 - Int.ofNat (b.toNat - 48) else acc * 10 + Int.ofNat (b.toNat - 48)) > int64Max
    · simp only [hBad, ↓reduceIte] at h
      cases h
    · simp only [hBad, ↓reduceIte] at h
      exact ih _ (by omega) h

private theorem parseSignedInt64_bounds (tok : List UInt8) (n : Int)
    (h : parseSignedInt64 tok = some n) :
    int64Min ≤ n ∧ n ≤ int64Max := by
  unfold parseSignedInt64 at h
  cases tok with
  | nil => simp at h
  | cons b rest =>
    split at h
    · split at h
      · cases h
      · exact parseSignedInt64Digits_bounds true _ 0 n (by unfold int64Min int64Max; omega) h
    · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
      exact parseSignedInt64Digits_bounds false (b :: rest) 0 n (by unfold int64Min int64Max; omega) h

private theorem parseMapEntries_sound
    (parseChild : List UInt8 → Option (JsonVal × List UInt8))
    (d : Nat)
    (hChild : ∀ bs v r, parseChild bs = some (v, r) → ValidJsonVal v ∧ jsonValDepth v ≤ d)
    (first : Bool) (bs : List UInt8) (acc : List (List UInt8 × JsonVal))
    (hAccV : ∀ e ∈ acc, ValidJsonVal e.2)
    (hAccD : ∀ e ∈ acc, jsonValDepth e.2 ≤ d)
    (v : JsonVal) (rem : List UInt8)
    (h : parseMapEntries parseChild first bs acc = some (v, rem)) :
    ValidJsonVal v ∧ jsonValDepth v ≤ d + 1 := by
  rw [parseMapEntries.eq_def] at h
  dsimp only at h
  cases hSw : skipWhitespace bs with
  | nil => rw [hSw] at h; cases h
  | cons b1 rest =>
    rw [hSw] at h; dsimp only at h
    by_cases h125 : (b1 == 125) = true
    · simp only [h125, ↓reduceIte, Option.some.injEq] at h
      cases h
      refine ⟨(validJsonEntries_iff acc.reverse).mpr (fun e he => hAccV e (List.mem_reverse.mp he)), ?_⟩
      simp only [jsonValDepth]
      have hD := (jsonEntriesDepth_le_iff acc.reverse d).mpr (fun e he => hAccD e (List.mem_reverse.mp he))
      omega
    · have h125f : (b1 == 125) = false := Bool.eq_false_iff.mpr h125
      rw [h125f] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hOpt : (if first then some (b1 :: rest)
          else if b1 == 44 then
            match skipWhitespace rest with
            | b2 :: l => if b2 == 125 then none else some (skipWhitespace rest)
            | [] => some []
          else none) with
      | none => rw [hOpt] at h; cases h
      | some bs2 =>
        rw [hOpt] at h; dsimp only at h
        cases hStr : parseString bs2 with
        | none => rw [hStr] at h; cases h
        | some p =>
          rw [hStr] at h; dsimp only at h
          cases hCol : skipWhitespace p.2 with
          | nil => rw [hCol] at h; cases h
          | cons c bs4 =>
            rw [hCol] at h; dsimp only at h
            by_cases hc : (c == 58) = true
            · simp only [hc, ↓reduceIte] at h
              cases hC : parseChild bs4 with
              | none => rw [hC] at h; cases h
              | some pv =>
                rw [hC] at h; dsimp only at h
                by_cases hLt : pv.2.length < bs.length
                · simp only [hLt, ↓reduceDIte] at h
                  have hCh := hChild bs4 pv.1 pv.2 hC
                  exact parseMapEntries_sound parseChild d hChild false pv.2 ((p.1, pv.1) :: acc)
                    (fun e he => by simp at he; rcases he with rfl | he; exact hCh.1; exact hAccV e he)
                    (fun e he => by simp at he; rcases he with rfl | he; exact hCh.2; exact hAccD e he)
                    v rem h
                · simp only [hLt, ↓reduceDIte] at h; cases h
            · have hcf : (c == 58) = false := Bool.eq_false_iff.mpr hc
              rw [hcf] at h; cases h
termination_by bs.length

private theorem parseArrayElems_sound
    (parseChild : List UInt8 → Option (JsonVal × List UInt8))
    (d : Nat)
    (hChild : ∀ bs v r, parseChild bs = some (v, r) → ValidJsonVal v ∧ jsonValDepth v ≤ d)
    (first : Bool) (bs : List UInt8) (acc : List JsonVal)
    (hAccV : ∀ e ∈ acc, ValidJsonVal e)
    (hAccD : ∀ e ∈ acc, jsonValDepth e ≤ d)
    (v : JsonVal) (rem : List UInt8)
    (h : parseArrayElems parseChild first bs acc = some (v, rem)) :
    ValidJsonVal v ∧ jsonValDepth v ≤ d + 1 := by
  rw [parseArrayElems.eq_def] at h
  dsimp only at h
  cases hSw : skipWhitespace bs with
  | nil => rw [hSw] at h; cases h
  | cons b1 rest =>
    rw [hSw] at h; dsimp only at h
    by_cases h93 : (b1 == 93) = true
    · simp only [h93, ↓reduceIte, Option.some.injEq] at h
      cases h
      refine ⟨(validJsonList_iff acc.reverse).mpr (fun e he => hAccV e (List.mem_reverse.mp he)), ?_⟩
      simp only [jsonValDepth]
      have hD := (jsonListDepth_le_iff acc.reverse d).mpr (fun e he => hAccD e (List.mem_reverse.mp he))
      omega
    · have h93f : (b1 == 93) = false := Bool.eq_false_iff.mpr h93
      rw [h93f] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hOpt : (if first then some (b1 :: rest)
          else if b1 == 44 then
            match skipWhitespace rest with
            | b2 :: l => if b2 == 93 then none else some (skipWhitespace rest)
            | [] => some []
          else none) with
      | none => rw [hOpt] at h; cases h
      | some bs2 =>
        rw [hOpt] at h; dsimp only at h
        cases hC : parseChild bs2 with
        | none => rw [hC] at h; cases h
        | some pv =>
          rw [hC] at h; dsimp only at h
          by_cases hLt : pv.2.length < bs.length
          · simp only [hLt, ↓reduceDIte] at h
            have hCh := hChild bs2 pv.1 pv.2 hC
            exact parseArrayElems_sound parseChild d hChild false pv.2 (pv.1 :: acc)
              (fun e he => by simp at he; rcases he with rfl | he; exact hCh.1; exact hAccV e he)
              (fun e he => by simp at he; rcases he with rfl | he; exact hCh.2; exact hAccD e he)
              v rem h
          · simp only [hLt, ↓reduceDIte] at h; cases h
termination_by bs.length

private theorem parseAny_scalar_tail_sound (bs1 : List UInt8) (b : UInt8) (v : JsonVal) (rem : List UInt8)
    (h : (if (b == 45 || isDigitByte b) = true then
        match scanNumber bs1 with
        | none => none
        | some (isFloat, tok, rem') =>
          if isFloat = true then if decfloatAccepts tok = true then some (.numFloat tok, rem') else none
          else match parseSignedInt64 tok with | some n => some (.numInt n, rem') | none => none
      else none) = some (v, rem)) :
    ValidJsonVal v ∧ jsonValDepth v = 0 := by
  by_cases hNum : (b == 45 || isDigitByte b) = true
  · rw [hNum] at h; simp only [↓reduceIte] at h
    cases hScan : scanNumber bs1 with
    | none => rw [hScan] at h; cases h
    | some tup =>
      rcases tup with ⟨isF, tok, rem'⟩
      rw [hScan] at h; dsimp only at h
      cases isF
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hInt : parseSignedInt64 tok with
        | none => rw [hInt] at h; cases h
        | some n => rw [hInt] at h; cases h; exact ⟨parseSignedInt64_bounds tok n hInt, rfl⟩
      · simp only [↓reduceIte] at h
        by_cases hDec : decfloatAccepts tok = true
        · simp only [hDec, ↓reduceIte] at h; cases h
          exact ⟨⟨⟨bs1, rem, hScan⟩, hDec⟩, rfl⟩
        · have hF : decfloatAccepts tok = false := Bool.eq_false_iff.mpr hDec
          simp [hF] at h
  · have hNumF : (b == 45 || isDigitByte b) = false := Bool.eq_false_iff.mpr hNum
    rw [hNumF] at h; simp at h

private theorem parseAny_sound (fuel : Nat) (bs : List UInt8) (v : JsonVal) (rem : List UInt8)
    (h : parseAny fuel bs = some (v, rem)) :
    ValidJsonVal v ∧ jsonValDepth v ≤ fuel := by
  induction fuel generalizing bs v rem with
  | zero =>
    unfold parseAny at h
    cases hSw : skipWhitespace bs with
    | nil => rw [hSw] at h; cases h
    | cons b rest =>
      rw [hSw] at h; dsimp only at h
      by_cases h123 : (b == 123) = true
      · simp [h123] at h
      · rw [Bool.eq_false_iff.mpr h123] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases h91 : (b == 91) = true
        · simp [h91] at h
        · rw [Bool.eq_false_iff.mpr h91] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          by_cases h34 : (b == 34) = true
          · simp only [h34, ↓reduceIte] at h
            cases hP : parseString (b :: rest) with
            | none => rw [hP] at h; cases h
            | some p => rw [hP] at h; cases h; exact ⟨trivial, by simp [jsonValDepth]⟩
          · rw [Bool.eq_false_iff.mpr h34] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
            by_cases htf : (b == 116 || b == 102) = true
            · simp only [htf, ↓reduceIte] at h
              cases hP : parseBool (b :: rest) with
              | none => rw [hP] at h; cases h
              | some p => rw [hP] at h; cases h; exact ⟨trivial, by simp [jsonValDepth]⟩
            · rw [Bool.eq_false_iff.mpr htf] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
              by_cases h110 : (b == 110) = true
              · simp only [h110, ↓reduceIte] at h
                cases hP : parseNull (b :: rest) with
                | none => rw [hP] at h; cases h
                | some r' => rw [hP] at h; cases h; exact ⟨trivial, by simp [jsonValDepth]⟩
              · rw [Bool.eq_false_iff.mpr h110] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
                have hs := parseAny_scalar_tail_sound (b :: rest) b v rem h
                exact ⟨hs.1, by omega⟩
  | succ fuel' ih =>
    unfold parseAny at h
    cases hSw : skipWhitespace bs with
    | nil => rw [hSw] at h; cases h
    | cons b rest =>
      rw [hSw] at h; dsimp only at h
      by_cases h123 : (b == 123) = true
      · simp only [h123, ↓reduceIte] at h
        exact parseMapEntries_sound (parseAny fuel') fuel' ih true rest []
          (fun _ hm => by cases hm) (fun _ hm => by cases hm) v rem h
      · rw [Bool.eq_false_iff.mpr h123] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases h91 : (b == 91) = true
        · simp only [h91, ↓reduceIte] at h
          exact parseArrayElems_sound (parseAny fuel') fuel' ih true rest []
            (fun _ hm => by cases hm) (fun _ hm => by cases hm) v rem h
        · rw [Bool.eq_false_iff.mpr h91] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          by_cases h34 : (b == 34) = true
          · simp only [h34, ↓reduceIte] at h
            cases hP : parseString (b :: rest) with
            | none => rw [hP] at h; cases h
            | some p => rw [hP] at h; cases h; exact ⟨trivial, by simp [jsonValDepth]⟩
          · rw [Bool.eq_false_iff.mpr h34] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
            by_cases htf : (b == 116 || b == 102) = true
            · simp only [htf, ↓reduceIte] at h
              cases hP : parseBool (b :: rest) with
              | none => rw [hP] at h; cases h
              | some p => rw [hP] at h; cases h; exact ⟨trivial, by simp [jsonValDepth]⟩
            · rw [Bool.eq_false_iff.mpr htf] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
              by_cases h110 : (b == 110) = true
              · simp only [h110, ↓reduceIte] at h
                cases hP : parseNull (b :: rest) with
                | none => rw [hP] at h; cases h
                | some r' => rw [hP] at h; cases h; exact ⟨trivial, by simp [jsonValDepth]⟩
              · rw [Bool.eq_false_iff.mpr h110] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
                have hs := parseAny_scalar_tail_sound (b :: rest) b v rem h
                exact ⟨hs.1, by omega⟩

theorem parseDocument_sound {bs : List UInt8} {doc : JsonVal}
    (h : parseDocument bs = some doc) :
    DeclarativeJsonDoc bs doc := by
  unfold DeclarativeJsonDoc
  unfold parseDocument at h
  by_cases hbad : (bs.isEmpty || !staysWithinTheNestingLaw bs) = true
  · simp [hbad] at h
  · have hLaw : staysWithinTheNestingLaw bs = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hbad
      cases hst : staysWithinTheNestingLaw bs <;> simp_all
    simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
    cases hAny : parseAny jsonMaximumNestingDepth bs with
    | none => rw [hAny] at h; cases h
    | some pair =>
      rcases pair with ⟨val, rest⟩
      rw [hAny] at h
      dsimp only at h
      by_cases hRem : (skipWhitespace rest).isEmpty = true
      · simp only [hRem, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hs := parseAny_sound jsonMaximumNestingDepth bs val rest hAny
        refine ⟨hLaw, hs.1, hs.2, ?_⟩
        unfold parseDocument
        simp [hbad, hAny, hRem]
      · simp [hRem] at h

theorem parseDocument_implies_staysWithinTheNestingLaw {bs : List UInt8} {doc : JsonVal}
    (h : parseDocument bs = some doc) :
    staysWithinTheNestingLaw bs = true :=
  (parseDocument_sound h).1

private theorem staysWithinTheNestingLawAux_ws_id (ws : List UInt8)
    (hws : ∀ b ∈ ws, isJsonWs b = true) (depth : Nat) :
    ∀ tail, staysWithinTheNestingLawAux (ws ++ tail) depth false false =
      staysWithinTheNestingLawAux tail depth false false := by
  intro tail
  induction ws with
  | nil => rfl
  | cons b rest ih =>
    have hb : isJsonWs b = true := hws b (by simp)
    have hrest : ∀ x ∈ rest, isJsonWs x = true := fun x hx => hws x (by simp [hx])
    have hbNe : b ≠ 34 ∧ b ≠ 91 ∧ b ≠ 123 ∧ b ≠ 93 ∧ b ≠ 125 := by
      unfold isJsonWs at hb
      simp only [Bool.or_eq_true, beq_iff_eq] at hb
      rcases hb with ((h | h) | h) | h <;> (subst h; refine ⟨by decide, by decide, by decide, by decide, by decide⟩)
    simp only [List.cons_append, staysWithinTheNestingLawAux]
    have hq : (b == 34) = false := beq_false_of_ne hbNe.1
    have ho : (b == 91 || b == 123) = false := by
      simp [beq_false_of_ne hbNe.2.1, beq_false_of_ne hbNe.2.2.1]
    have hc : (b == 93 || b == 125) = false := by
      simp [beq_false_of_ne hbNe.2.2.2.1, beq_false_of_ne hbNe.2.2.2.2]
    simp [hq, ho, hc, ih hrest]

private theorem staysWithinTheNestingLawAux_opens
    (opens : List UInt8) (depth : Nat) (tail : List UInt8)
    (hDepth : depth ≤ jsonMaximumNestingDepth)
    (hOpens : ∀ b ∈ opens, b = 123 ∨ b = 91)
    (hExceed : depth + opens.length > jsonMaximumNestingDepth) :
    staysWithinTheNestingLawAux (opens ++ tail) depth false false = false := by
  induction opens generalizing depth with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hExceed
    omega
  | cons b rest ih =>
    have hb : b = 123 ∨ b = 91 := hOpens b (by simp)
    have hrest : ∀ x ∈ rest, x = 123 ∨ x = 91 := fun x hx => hOpens x (by simp [hx])
    simp only [List.cons_append, staysWithinTheNestingLawAux]
    have hnq : (b == 34) = false := by rcases hb with rfl | rfl <;> rfl
    have hop : (b == 91 || b == 123) = true := by rcases hb with rfl | rfl <;> rfl
    simp only [Bool.false_eq_true, ↓reduceIte, hnq, hop]
    by_cases hOver : depth + 1 > jsonMaximumNestingDepth
    · simp [hOver]
    · simp only [hOver, ↓reduceIte]
      exact ih (depth + 1) (by omega) hrest (by simp at hExceed; omega)

theorem staysWithinTheNestingLaw_rejects_deep_nesting
    (ws opens tail : List UInt8)
    (hWs : ∀ b ∈ ws, isJsonWs b = true)
    (hOpens : ∀ b ∈ opens, b = 123 ∨ b = 91)
    (hOver : opens.length > jsonMaximumNestingDepth) :
    staysWithinTheNestingLaw (ws ++ opens ++ tail) = false := by
  unfold staysWithinTheNestingLaw
  rw [List.append_assoc, staysWithinTheNestingLawAux_ws_id ws hWs 0 (opens ++ tail)]
  exact staysWithinTheNestingLawAux_opens opens 0 tail (Nat.zero_le _) hOpens (by omega)

theorem parseDocument_rejects_deep_nesting
    (ws opens tail : List UInt8)
    (hWs : ∀ b ∈ ws, isJsonWs b = true)
    (hOpens : ∀ b ∈ opens, b = 123 ∨ b = 91)
    (hOver : opens.length > jsonMaximumNestingDepth) :
    parseDocument (ws ++ opens ++ tail) = none := by
  unfold parseDocument
  rw [staysWithinTheNestingLaw_rejects_deep_nesting ws opens tail hWs hOpens hOver]
  simp

theorem staysWithinTheNestingLaw_rejects_leading_close
    (ws : List UInt8) (b : UInt8) (rest : List UInt8)
    (hWs : ∀ x ∈ ws, isJsonWs x = true)
    (hClose : b == 93 || b == 125) :
    staysWithinTheNestingLaw (ws ++ b :: rest) = false := by
  unfold staysWithinTheNestingLaw
  rw [staysWithinTheNestingLawAux_ws_id ws hWs 0 (b :: rest)]
  unfold staysWithinTheNestingLawAux
  have hNotQuote : (b == 34) = false := by
    cases h1 : b == 93 <;> cases h2 : b == 125 <;> simp_all
  have hNotOpen : (b == 91 || b == 123) = false := by
    cases h1 : b == 93 <;> cases h2 : b == 125 <;> simp_all
  simp [hNotQuote, hNotOpen, hClose]

theorem parseDocument_rejects_leading_close
    (ws : List UInt8) (b : UInt8) (rest : List UInt8)
    (hWs : ∀ x ∈ ws, isJsonWs x = true)
    (hClose : b == 93 || b == 125) :
    parseDocument (ws ++ b :: rest) = none := by
  unfold parseDocument
  rw [staysWithinTheNestingLaw_rejects_leading_close ws b rest hWs hClose]
  simp

/-!
## 4. Conformance Vectors (curated adversarial + bounded exhaustive)
-/

private def allListsOfLen (alphabet : List UInt8) : Nat → List (List UInt8)
  | 0 => [[]]
  | n + 1 =>
    (allListsOfLen alphabet n).flatMap fun rest =>
      alphabet.map fun b => b :: rest

private def textEnumAlphabet : List UInt8 := [97, 10, 32, 13, 9]
private def textTrimAlphabet : List UInt8 := [97, 10, 12, 11]

def curatedTextVectors : List (List UInt8 × List UInt8) :=
  [ (bytesOf "product_id", bytesOf "{\"a\":1}")
  , (bytesOf "product_id", bytesOf "{\"a\":1}  \r\n")
  , (bytesOf "product_id", bytesOf "{\n  \"a\": 1\n}")
  , (bytesOf "product_id", [])
  , (bytesOf "product_id", bytesOf "   ")
  , (bytesOf "product_id", bytesOf "\n")
  , (bytesOf "product_id", bytesOf "\r\n")
  , (bytesOf "product_id", [32, 9, 10, 13, 12, 11])
  , (bytesOf "product_id", bytesOf "{\"a\":1}" ++ [12])
  , (bytesOf "product_id", bytesOf "{\"a\":1}" ++ [11])
  , (bytesOf "product_id", bytesOf "{\"a\":1}" ++ [9, 10, 12, 11, 13, 32])
  , (bytesOf "product_id", bytesOf "a\nb\nc")
  , (bytesOf "product_id", bytesOf "a\r\nb\r\n")
  , (bytesOf "product_id", bytesOf "a\rb")
  , (bytesOf "product_id", bytesOf "\na")
  , (bytesOf "product_id", bytesOf "\n\n\na")
  , (bytesOf "product_id", bytesOf "{\"a\":\"é\"}")
  , (bytesOf "product_id", bytesOf "{\"a\":\"😀\"}")
  , (bytesOf "café", bytesOf "{\"a\":1}\n{}")
  , ([], bytesOf "{\"a\":1}")
  , (bytesOf "a%s%d", bytesOf "{\"a\":1}")
  , (bytesOf "a`b", bytesOf "x\ny")
  , (bytesOf "a\nb", bytesOf "x\ny")
  , (bytesOf "a\\b\"c", bytesOf "123")
  , ([97, 0, 98], [123, 34, 97, 0, 98, 34, 58, 49, 125])
  , (bytesOf "product_id", bytesOf "\n{\"x\":true}\n  \t ")
  , (bytesOf "k", List.replicate 10 10 ++ bytesOf "end")
  , (bytesOf "product_id", bytesOf "a")
  , (bytesOf "product_id", bytesOf "a\n")
  , (bytesOf "product_id", bytesOf "a\r")
  , (bytesOf "product_id", [11, 12] ++ bytesOf "{\"a\":1}")
  , (bytesOf "product_id", bytesOf "{\"é\":1}")
  , (bytesOf "product_id", List.replicate 12 (10 : UInt8) ++ List.replicate 105 (97 : UInt8))
  , (bytesOf "a%n%p%x", bytesOf "{\"a\":1}")
  , ([97, 13, 10, 0, 27, 91, 51, 49, 109], bytesOf "{\"a\":1}")
  ]

def exhaustiveTextVectors : List (List UInt8 × List UInt8) :=
  let fld := bytesOf "f"
  let enum1 := ([0, 1, 2, 3].flatMap (allListsOfLen textEnumAlphabet)).map (fun s => (fld, s))
  let enum2 := ([1, 2].flatMap (allListsOfLen textTrimAlphabet)).map (fun s => (bytesOf "g", s))
  enum1 ++ enum2

def textVectors : List (List UInt8 × List UInt8) :=
  curatedTextVectors ++ exhaustiveTextVectors

private def nestObj (d : Nat) (inner : List UInt8) : List UInt8 :=
  match d with
  | 0 => inner
  | k + 1 => bytesOf "{\"k\":" ++ nestObj k inner ++ bytesOf "}"

private def nestArr (d : Nat) (inner : List UInt8) : List UInt8 :=
  match d with
  | 0 => inner
  | k + 1 => [91] ++ nestArr k inner ++ [93]

def curatedAbsentVectors : List (List UInt8 × List (List UInt8)) :=
  [ (bytesOf "{\"delivery_date\":1,\"client_id\":3}", [bytesOf "delivery_date", bytesOf "product_id", bytesOf "client_id"])
  , (bytesOf "{\"delivery_date\":1,\"client_id\":3}", [bytesOf "delivery_date", bytesOf "client_id"])
  , (bytesOf "{\"delivery_date\":1,\"client_id\":3}", [bytesOf "", bytesOf "delivery_date"])
  , (bytesOf "{}", [])
  , (bytesOf "{}", [bytesOf ""])
  , (bytesOf "{}", [bytesOf "", bytesOf ""])
  , (bytesOf "{}", [bytesOf "a"])
  , (bytesOf "{}", [bytesOf "", bytesOf "a", bytesOf "b"])
  , (bytesOf "{\"product_id\":null}", [bytesOf "product_id"])
  , (bytesOf "{\"a\":null,\"b\":1,\"c\":true,\"d\":false,\"e\":0,\"f\":-1.5,\"g\":\"hi\"}",
      [bytesOf "a", bytesOf "b", bytesOf "c", bytesOf "d", bytesOf "e", bytesOf "f", bytesOf "g"])
  , (bytesOf "{\"a\":null,\"b\":1}", [bytesOf "a", bytesOf "b", bytesOf "c"])
  , (bytesOf "{\"a\":1,\"b\":null}", [bytesOf "b", bytesOf "a"])
  , (bytesOf "{\"a\":1,\"a\":null}", [bytesOf "a"])
  , (bytesOf "{\"a\":null,\"a\":1}", [bytesOf "a"])
  , (bytesOf "{\"\\u0061\":1}", [bytesOf "a"])
  , (bytesOf "{\"\\u0041\":1}", [bytesOf "A", bytesOf "a"])
  , (bytesOf "{\"a\\nb\":1}", [bytesOf "a\nb"])
  , (bytesOf "{\"a\\tb\\rc\\\\d\\\"e\\/f\\bg\\fh\":1}", [bytesOf "a\tb\rc\\d\"e/f" ++ [8] ++ bytesOf "g" ++ [12] ++ bytesOf "h"])
  , (bytesOf "{\"\\uD83D\\uDE00\":1}", [bytesOf "😀"])
  , (bytesOf "{\"\":1}", [bytesOf ""])
  , (bytesOf "{\"\":1}", [bytesOf "", bytesOf "a"])
  , (bytesOf "{\"\\u0000\":1}", [[0]])
  , (bytesOf " \n\r\t { \n \"a\" \t : \r null , \"b\" : 1 \n } \t ", [bytesOf "a", bytesOf "b"])
  , (bytesOf "null", [bytesOf "a"])
  , (bytesOf "null", [bytesOf "", bytesOf "a"])
  , (bytesOf "null", [bytesOf ""])
  , (bytesOf "true", [bytesOf "a"])
  , (bytesOf "false", [bytesOf "a"])
  , (bytesOf "0", [bytesOf "a"])
  , (bytesOf "-1", [bytesOf "a"])
  , (bytesOf "1.5", [bytesOf "a"])
  , (bytesOf "\"hello\"", [bytesOf "a"])
  , (bytesOf "[]", [bytesOf "a"])
  , (bytesOf "[1,2]", [bytesOf "a"])
  , (bytesOf "[\"a\"]", [bytesOf "a"])
  , (bytesOf "[{\"a\":1}]", [bytesOf "a"])
  , (bytesOf "{\"outer\":{\"a\":1}}", [bytesOf "outer", bytesOf "a"])
  , (bytesOf "", [bytesOf "a"])
  , (bytesOf "", [bytesOf ""])
  , (bytesOf "   \n\t", [bytesOf "a"])
  , (bytesOf "not json", [bytesOf "", bytesOf "product_id"])
  , (bytesOf "not json", [bytesOf "", bytesOf ""])
  , (bytesOf "{", [bytesOf "a"])
  , (bytesOf "}", [bytesOf "a"])
  , (bytesOf "[", [bytesOf "a"])
  , (bytesOf "]", [bytesOf "a"])
  , (bytesOf "{]", [bytesOf "a"])
  , (bytesOf "{\"a\":1,}", [bytesOf "a"])
  , (bytesOf "{\"a\":1, }", [bytesOf "a"])
  , (bytesOf "{\"a\":}", [bytesOf "a"])
  , (bytesOf "{\"a\"}", [bytesOf "a"])
  , (bytesOf "{\"a\":1} trailing", [bytesOf "a"])
  , (bytesOf "{\"a\":1}}", [bytesOf "a"])
  , (bytesOf "{\"a\":1} {}", [bytesOf "a"])
  , (bytesOf "{a:1}", [bytesOf "a"])
  , (bytesOf "{'a':1}", [bytesOf "a"])
  , (bytesOf "// comment\n{\"a\":1}", [bytesOf "a"])
  , (bytesOf "/* c */ {\"a\":1}", [bytesOf "a"])
  , (bytesOf "{\"a\":1 /* c */}", [bytesOf "a"])
  , (bytesOf "{\"a\":1}" ++ [12], [bytesOf "a"])
  , (bytesOf "{\"a\":1}" ++ [11], [bytesOf "a"])
  , ([12] ++ bytesOf "{\"a\":1}", [bytesOf "a"])
  , ([123, 34, 97, 1, 34, 58, 49, 125], [[97, 1]])
  , (bytesOf "{\"a\":\"x\ny\"}", [bytesOf "a"])
  , (bytesOf "{\"\\x41\":1}", [bytesOf "A"])
  , (bytesOf "{\"\\u123\":1}", [bytesOf "a"])
  , (bytesOf "{\"\\uD800\":1}", [bytesOf "a"])
  , (bytesOf "{\"\\uDC00\":1}", [bytesOf "a"])
  , (bytesOf "{\"\\uD800\\u0041\":1}", [bytesOf "a"])
  , (bytesOf "{\"a\\", [bytesOf "a"])
  , (bytesOf "{\"a\":01}", [bytesOf "a"])
  , (bytesOf "{\"a\":-01}", [bytesOf "a"])
  , (bytesOf "{\"a\":1.}", [bytesOf "a"])
  , (bytesOf "{\"a\":1e}", [bytesOf "a"])
  , (bytesOf "{\"a\":1e+}", [bytesOf "a"])
  , (bytesOf "{\"a\":-}", [bytesOf "a"])
  , (bytesOf "{\"a\":9223372036854775807}", [bytesOf "a"])
  , (bytesOf "{\"a\":-9223372036854775808}", [bytesOf "a"])
  , (bytesOf "{\"a\":9223372036854775808}", [bytesOf "a"])
  , (bytesOf "{\"a\":-9223372036854775809}", [bytesOf "a"])
  , (bytesOf "{\"a\":99999999999999999999,\"b\":1}", [bytesOf "b"])
  , (nestObj 126 (bytesOf "{\"a\":1}"), [bytesOf "k"])
  , (nestObj 127 (bytesOf "{\"a\":1}"), [bytesOf "k"])
  , (nestArr 127 (bytesOf "1"), [bytesOf "a"])
  , (nestArr 128 (bytesOf "1"), [bytesOf "a"])
  , (bytesOf "{\"a\":1e999,\"b\":1}", [bytesOf "b"])
  , (bytesOf "{\"a\":1e309,\"b\":1}", [bytesOf "b"])
  , (bytesOf "{\"a\":-1e309,\"b\":1}", [bytesOf "b"])
  , (bytesOf "{\"a\":1e-400,\"b\":1}", [bytesOf "b"])
  , (bytesOf "{\"a\":1e-2000,\"b\":1}", [bytesOf "b"])
  , (bytesOf "{\"a\":1.797693134862315907e308,\"b\":1}", [bytesOf "b"])
  , (bytesOf "{\"a\":1.797693134862315908e308,\"b\":1}", [bytesOf "b"])
  , (bytesOf "{\"a\":1e537,\"b\":1}", [bytesOf "b"])
  , (bytesOf "{\"a\":1e-1181,\"b\":1}", [bytesOf "b"])
  , (bytesOf "{\"a\":1e-1182,\"b\":1}", [bytesOf "b"])
  , (bytesOf "{\"a\":0e999,\"b\":1}", [bytesOf "b"])
  , (bytesOf "{\"a\":0e99999999999999999999,\"b\":1}", [bytesOf "b"])
  , (bytesOf "{\"a\":-0,\"b\":1}", [bytesOf "b"])
  , (bytesOf "{\"a\":-0.0,\"b\":1}", [bytesOf "b"])
  , (bytesOf "{\"a\":NaN,\"b\":1}", [bytesOf "b"])
  , (bytesOf "{\"a\":Infinity,\"b\":1}", [bytesOf "b"])
  , (bytesOf "{\"a\":00,\"b\":1}", [bytesOf "b"])
  , (bytesOf "{\"a\":+1,\"b\":1}", [bytesOf "b"])
  , (bytesOf "{\"a\":.5,\"b\":1}", [bytesOf "b"])
  , (bytesOf "{\"a\":18446744073709551615,\"b\":1}", [bytesOf "b"])
  , (bytesOf "{\"a\":-9223372036854775807,\"b\":1}", [bytesOf "b"])
  , (bytesOf "{\"\\uDBFF\\uDFFF\":1}", [bytesOf "a"])
  , (bytesOf "{\"\\uD800\\uDC00\":1}", [bytesOf "a"])
  , (bytesOf "{\"\\uD800\\uDBFF\":1}", [bytesOf "a"])
  , (bytesOf "{\"\\uD800\\u12\":1}", [bytesOf "a"])
  , (bytesOf "{\"\\uD800\\n\":1}", [bytesOf "a"])
  , (bytesOf "{\"\\u123G\":1}", [bytesOf "a"])
  , ([123, 34, 92, 10, 34, 58, 49, 125], [bytesOf "a"])
  , ([123, 34, 92, 0, 34, 58, 49, 125], [bytesOf "a"])
  , ([123, 34, 0xFF, 34, 58, 49, 125], [bytesOf "a"])
  , ([123, 34, 0xC0, 0x80, 34, 58, 49, 125], [bytesOf "a"])
  , (bytesOf "   " ++ nestObj 127 (bytesOf "{\"a\":1}"), [bytesOf "k"])
  , (bytesOf "{\"a\":\"{\\\"b\\\":1}\"}", [bytesOf "b"])
  , (bytesOf "{\"a\":1,\"a\":2}", [bytesOf "a"])
  ]

def matrixJsonTexts : List (List UInt8) :=
  [ bytesOf ""
  , bytesOf "{"
  , bytesOf "null"
  , bytesOf "[1]"
  , bytesOf "{}"
  , bytesOf "{\"a\":1}"
  , bytesOf "{\"a\":null}"
  , bytesOf "{\"b\":true}"
  , bytesOf "{\"a\":1,\"b\":null}"
  , bytesOf "{\"b\":\"x\",\"a\":0}"
  , bytesOf "{\"a\":1,}"
  , bytesOf "{\"a\":1}}"
  ]

def matrixFieldLists : List (List (List UInt8)) :=
  [ []
  , [bytesOf ""]
  , [bytesOf "a"]
  , [bytesOf "b"]
  , [bytesOf "c"]
  , [bytesOf "", bytesOf "a"]
  , [bytesOf "a", bytesOf ""]
  , [bytesOf "a", bytesOf "b"]
  , [bytesOf "b", bytesOf "a"]
  , [bytesOf "a", bytesOf "c"]
  , [bytesOf "c", bytesOf "a"]
  , [bytesOf "b", bytesOf "c"]
  , [bytesOf "", bytesOf "a", bytesOf "b"]
  , [bytesOf "a", bytesOf "", bytesOf "b"]
  , [bytesOf "a", bytesOf "b", bytesOf ""]
  , [bytesOf "a", bytesOf "b", bytesOf "c"]
  , [bytesOf "c", bytesOf "b", bytesOf "a"]
  , [bytesOf "b", bytesOf "a", bytesOf "c"]
  , [bytesOf "a", bytesOf "a", bytesOf "b"]
  , [bytesOf "", bytesOf "", bytesOf "c"]
  ]

def exhaustiveAbsentVectors : List (List UInt8 × List (List UInt8)) :=
  let matrix := matrixJsonTexts.flatMap fun jt =>
    matrixFieldLists.map fun fs => (jt, fs)
  let shortJsonAlphabet : List UInt8 := [123, 125, 34, 97, 58, 49, 44, 32, 91, 93]
  let short2 := (allListsOfLen shortJsonAlphabet 2).map fun jt => (jt, [bytesOf "a"])
  matrix ++ short2

def absentVectors : List (List UInt8 × List (List UInt8)) :=
  curatedAbsentVectors ++ exhaustiveAbsentVectors

/-!
## 5. Generated C3 Conformance Test File
-/

private def textVecLine (v : List UInt8 × List UInt8) : String :=
  "\t{ " ++ c3Bytes v.1 ++ ", " ++ c3Bytes v.2 ++ ", " ++
    c3Bytes (missingFieldErrorText v.1 v.2) ++ " },"

private def padFields8 (fs : List (List UInt8)) : List (List UInt8) :=
  (fs ++ List.replicate 8 []).take 8

private def absentVecLine (v : List UInt8 × List (List UInt8)) : String :=
  let padded := padFields8 v.2
  let arrStr := String.intercalate ", " (padded.map c3Bytes)
  let res := findFirstAbsentFieldInJson v.1 v.2
  let foundStr := c3Bool res.isSome
  let fieldStr := match res with | some f => c3Bytes f | none => "\"\""
  "\t{ " ++ c3Bytes v.1 ++ ", { " ++ arrStr ++ " }, " ++
    toString v.2.length ++ ", " ++ foundStr ++ ", " ++ fieldStr ++ " },"

def generatedC3Source : String :=
  let header := String.intercalate "\n"
    [ "module json_c3;"
    , ""
    , "struct LeanFieldErrorsTextVec"
    , "{"
    , "\tString field_name;"
    , "\tString json_text;"
    , "\tString expected_text;"
    , "}"
    , ""
    , "struct LeanFieldErrorsAbsentVec"
    , "{"
    , "\tString json_text;"
    , "\tString[8] required_fields;"
    , "\tsz required_count;"
    , "\tbool expected_found;"
    , "\tString expected_field;"
    , "}"
    , ""
    , "const LeanFieldErrorsTextVec[*] LEAN_FIELD_ERRORS_TEXT_VECTORS = {"
    ]
  let textLines := String.intercalate "\n" (textVectors.map textVecLine)
  let mid := String.intercalate "\n"
    [ "};"
    , ""
    , "const LeanFieldErrorsAbsentVec[*] LEAN_FIELD_ERRORS_ABSENT_VECTORS = {"
    ]
  let absentLines := String.intercalate "\n" (absentVectors.map absentVecLine)
  let footer := String.intercalate "\n"
    [ "};"
    , ""
    , "fn void lean_field_errors_text_conformance_test() @test"
    , "{"
    , "\tforeach (idx, vec : LEAN_FIELD_ERRORS_TEXT_VECTORS)"
    , "\t{"
    , "\t\t@pool()"
    , "\t\t{"
    , "\t\t\tString actual = missing_field_error_text(vec.field_name, vec.json_text);"
    , "\t\t\tassert(actual == vec.expected_text, \"missing_field_error_text conformance vector %d\", idx);"
    , "\t\t};"
    , "\t}"
    , "}"
    , ""
    , "fn void lean_field_errors_absent_conformance_test() @test"
    , "{"
    , "\tforeach (idx, vec : LEAN_FIELD_ERRORS_ABSENT_VECTORS)"
    , "\t{"
    , "\t\t@pool()"
    , "\t\t{"
    , "\t\t\tString absent_field = \"__lean_sentinel__\";"
    , "\t\t\tString[] fields = vec.required_fields[:vec.required_count];"
    , "\t\t\tbool found = find_the_first_absent_field_in_json(vec.json_text, fields, &absent_field);"
    , "\t\t\tassert(found == vec.expected_found, \"find_the_first_absent_field_in_json found conformance vector %d\", idx);"
    , "\t\t\tif (vec.expected_found)"
    , "\t\t\t{"
    , "\t\t\t\tassert(absent_field == vec.expected_field, \"find_the_first_absent_field_in_json field conformance vector %d\", idx);"
    , "\t\t\t}"
    , "\t\t\telse"
    , "\t\t\t{"
    , "\t\t\t\tassert(absent_field == \"__lean_sentinel__\", \"find_the_first_absent_field_in_json sentinel conformance vector %d\", idx);"
    , "\t\t\t}"
    , "\t\t};"
    , "\t}"
    , "}"
    , ""
    , "fn void lean_field_errors_null_out_pointer_test() @test"
    , "{"
    , "\tforeach (idx, vec : LEAN_FIELD_ERRORS_ABSENT_VECTORS)"
    , "\t{"
    , "\t\t@pool()"
    , "\t\t{"
    , "\t\t\tString[] fields = vec.required_fields[:vec.required_count];"
    , "\t\t\tbool found = find_the_first_absent_field_in_json(vec.json_text, fields, null);"
    , "\t\t\tassert(found == vec.expected_found, \"find_the_first_absent_field_in_json null out conformance vector %d\", idx);"
    , "\t\t};"
    , "\t}"
    , "}"
    , ""
    ]
  header ++ "\n" ++ textLines ++ "\n" ++ mid ++ "\n" ++ absentLines ++ "\n" ++ footer

def generated : List (String × String) :=
  [("lean_fielderrors_conformance_test.c3", generatedC3Source)]

end JsonSpec.FieldErrors
