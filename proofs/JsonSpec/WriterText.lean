import JsonSpec.Emit

namespace JsonSpec.WriterText

open JsonSpec.Emit

/-!
# Formal Specification & Verification of `json_c3` Writer Text & Nesting Law

Targets:
- `src/json_to.c3`: `JSON_ESCAPE_TEXTS`, `append_the_escaped_json_text`, `append_the_json_string`
- `src/json_from.c3`: `JSON_MAXIMUM_NESTING_DEPTH`, `stays_within_the_nesting_law`
-/

/-! ## 1. Executable Models (mirroring C3 byte-for-byte) -/

def byteQuote : UInt8 := 0x22
def byteBackslash : UInt8 := 0x5c
def byteControlLimit : UInt8 := 0x20
def byteLBracket : UInt8 := 0x5b
def byteRBracket : UInt8 := 0x5d
def byteLBrace : UInt8 := 0x7b
def byteRBrace : UInt8 := 0x7d

def jsonMaximumNestingDepth : Nat := 127

/-- Exact mirror of `JSON_ESCAPE_TEXTS` in `src/json_to.c3`. -/
def jsonEscapeTexts : List (List UInt8) :=
  [ [92, 117, 48, 48, 48, 48]  -- 0x00: \u0000
  , [92, 117, 48, 48, 48, 49]  -- 0x01: \u0001
  , [92, 117, 48, 48, 48, 50]  -- 0x02: \u0002
  , [92, 117, 48, 48, 48, 51]  -- 0x03: \u0003
  , [92, 117, 48, 48, 48, 52]  -- 0x04: \u0004
  , [92, 117, 48, 48, 48, 53]  -- 0x05: \u0005
  , [92, 117, 48, 48, 48, 54]  -- 0x06: \u0006
  , [92, 117, 48, 48, 48, 55]  -- 0x07: \u0007
  , [92, 98]                   -- 0x08: \b
  , [92, 116]                  -- 0x09: \t
  , [92, 110]                  -- 0x0a: \n
  , [92, 117, 48, 48, 48, 98]  -- 0x0b: \u000b
  , [92, 102]                  -- 0x0c: \f
  , [92, 114]                  -- 0x0d: \r
  , [92, 117, 48, 48, 48, 101] -- 0x0e: \u000e
  , [92, 117, 48, 48, 48, 102] -- 0x0f: \u000f
  , [92, 117, 48, 48, 49, 48]  -- 0x10: \u0010
  , [92, 117, 48, 48, 49, 49]  -- 0x11: \u0011
  , [92, 117, 48, 48, 49, 50]  -- 0x12: \u0012
  , [92, 117, 48, 48, 49, 51]  -- 0x13: \u0013
  , [92, 117, 48, 48, 49, 52]  -- 0x14: \u0014
  , [92, 117, 48, 48, 49, 53]  -- 0x15: \u0015
  , [92, 117, 48, 48, 49, 54]  -- 0x16: \u0016
  , [92, 117, 48, 48, 49, 55]  -- 0x17: \u0017
  , [92, 117, 48, 48, 49, 56]  -- 0x18: \u0018
  , [92, 117, 48, 48, 49, 57]  -- 0x19: \u0019
  , [92, 117, 48, 48, 49, 97]  -- 0x1a: \u001a
  , [92, 117, 48, 48, 49, 98]  -- 0x1b: \u001b
  , [92, 117, 48, 48, 49, 99]  -- 0x1c: \u001c
  , [92, 117, 48, 48, 49, 100] -- 0x1d: \u001d
  , [92, 117, 48, 48, 49, 101] -- 0x1e: \u001e
  , [92, 117, 48, 48, 49, 102] -- 0x1f: \u001f
  ]

def needsEscape (b : UInt8) : Bool :=
  b == byteQuote || b == byteBackslash || b < byteControlLimit

def escapeSpecialByte (b : UInt8) : List UInt8 :=
  if b == byteQuote then [byteBackslash, byteQuote]
  else if b == byteBackslash then [byteBackslash, byteBackslash]
  else jsonEscapeTexts.getD b.toNat []

def escapeByte (b : UInt8) : List UInt8 :=
  if needsEscape b then escapeSpecialByte b else [b]

def escapeJsonText (text : List UInt8) : List UInt8 :=
  text.flatMap escapeByte

/-- Exact byte-for-byte mirror of the run-slicing loop in `append_the_escaped_json_text`. -/
def appendEscapedLoop (text : List UInt8) (byteIdx runStart : Nat) (out : List UInt8) : List UInt8 :=
  if h : byteIdx < text.length then
    let singleByte := text[byteIdx]
    if !needsEscape singleByte then
      appendEscapedLoop text (byteIdx + 1) runStart out
    else
      let out1 :=
        if byteIdx > runStart then
          out ++ ((text.drop runStart).take (byteIdx - runStart))
        else
          out
      let out2 := out1 ++ escapeSpecialByte singleByte
      appendEscapedLoop text (byteIdx + 1) (byteIdx + 1) out2
  else
    if text.length > runStart then
      out ++ ((text.drop runStart).take (text.length - runStart))
    else
      out
termination_by text.length - byteIdx

def appendEscapedJsonText (out text : List UInt8) : List UInt8 :=
  appendEscapedLoop text 0 0 out

/-- Exact mirror of `append_the_json_string`. -/
def appendJsonString (out text : List UInt8) : List UInt8 :=
  appendEscapedJsonText (out ++ [byteQuote]) text ++ [byteQuote]

def encodeJsonString (text : List UInt8) : List UInt8 :=
  appendJsonString [] text

/-- State of `stays_within_the_nesting_law` in `src/json_from.c3`. -/
structure NestingState where
  nestingDepth : Nat
  insideString : Bool
  nextByteIsEscaped : Bool
  deriving DecidableEq, Repr

def stepNesting (st : NestingState) (b : UInt8) : Option NestingState :=
  if st.insideString then
    if st.nextByteIsEscaped then
      some { st with nextByteIsEscaped := false }
    else if b == byteBackslash then
      some { st with nextByteIsEscaped := true }
    else if b == byteQuote then
      some { st with insideString := false }
    else
      some st
  else
    if b == byteQuote then
      some { st with insideString := true }
    else if b == byteLBracket || b == byteLBrace then
      let d := st.nestingDepth + 1
      if d > jsonMaximumNestingDepth then
        none
      else
        some { st with nestingDepth := d }
    else if b == byteRBracket || b == byteRBrace then
      if st.nestingDepth == 0 then
        none
      else
        some { st with nestingDepth := st.nestingDepth - 1 }
    else
      some st

def runNesting (st : NestingState) : List UInt8 → Option NestingState
  | [] => some st
  | b :: rest =>
      match stepNesting st b with
      | none => none
      | some st' => runNesting st' rest

/-- Exact mirror of `stays_within_the_nesting_law` in `src/json_from.c3`. -/
def staysWithinNestingLaw (text : List UInt8) : Bool :=
  (runNesting { nestingDepth := 0, insideString := false, nextByteIsEscaped := false } text).isSome

/-! ## 2. Declarative Specifications (independent of the model's loops) -/

def isHexDigitByte (b : UInt8) : Bool :=
  (48 ≤ b.toNat && b.toNat ≤ 57) ||
  (97 ≤ b.toNat && b.toNat ≤ 102) ||
  (65 ≤ b.toNat && b.toNat ≤ 70)

def isShortEscapeCode (b : UInt8) : Bool :=
  b == 34 || b == 92 || b == 47 || b == 98 || b == 102 || b == 110 || b == 114 || b == 116

/-- RFC 8259 grammar for valid JSON string interior bytes:
    no raw control byte (`< 0x20`), no raw quote, no raw/dangling backslash. -/
inductive ValidEscapedContent : List UInt8 → Prop where
  | nil : ValidEscapedContent []
  | plain {b : UInt8} {rest : List UInt8} :
      b.toNat ≥ 32 → b ≠ byteQuote → b ≠ byteBackslash →
      ValidEscapedContent rest → ValidEscapedContent (b :: rest)
  | shortEsc {c : UInt8} {rest : List UInt8} :
      isShortEscapeCode c = true →
      ValidEscapedContent rest → ValidEscapedContent (byteBackslash :: c :: rest)
  | hexEsc {d1 d2 d3 d4 : UInt8} {rest : List UInt8} :
      isHexDigitByte d1 = true → isHexDigitByte d2 = true →
      isHexDigitByte d3 = true → isHexDigitByte d4 = true →
      ValidEscapedContent rest →
      ValidEscapedContent (byteBackslash :: 117 :: d1 :: d2 :: d3 :: d4 :: rest)

def hexVal (b : UInt8) : Option Nat :=
  if 48 ≤ b.toNat ∧ b.toNat ≤ 57 then some (b.toNat - 48)
  else if 97 ≤ b.toNat ∧ b.toNat ≤ 102 then some (b.toNat - 87)
  else if 65 ≤ b.toNat ∧ b.toNat ≤ 70 then some (b.toNat - 55)
  else none

def parseHex4 : List UInt8 → Option (Nat × List UInt8)
  | d1 :: d2 :: d3 :: d4 :: rest =>
      match hexVal d1, hexVal d2, hexVal d3, hexVal d4 with
      | some h1, some h2, some h3, some h4 =>
          some (((h1 * 16 + h2) * 16 + h3) * 16 + h4, rest)
      | _, _, _, _ => none
  | _ => none

theorem parseHex4_length {xs rest : List UInt8} {val : Nat}
    (h : parseHex4 xs = some (val, rest)) :
    rest.length + 4 = xs.length := by
  match xs with
  | d1 :: d2 :: d3 :: d4 :: rs =>
      unfold parseHex4 at h
      cases h1 : hexVal d1 <;> simp [h1] at h
      cases h2 : hexVal d2 <;> simp [h2] at h
      cases h3 : hexVal d3 <;> simp [h3] at h
      cases h4 : hexVal d4 <;> simp [h4] at h
      rcases h with ⟨_, rfl⟩
      simp
  | [] | [_] | [_, _] | [_, _, _] =>
      simp [parseHex4] at h

def utf8EncodeCodepoint (cp : Nat) : Option (List UInt8) :=
  if cp < 0x80 then
    some [UInt8.ofNat cp]
  else if cp < 0x800 then
    some [UInt8.ofNat (0xC0 + cp / 64), UInt8.ofNat (0x80 + cp % 64)]
  else if 0xD800 ≤ cp ∧ cp ≤ 0xDFFF then
    none
  else if cp < 0x10000 then
    some [ UInt8.ofNat (0xE0 + cp / 4096)
         , UInt8.ofNat (0x80 + (cp / 64) % 64)
         , UInt8.ofNat (0x80 + cp % 64) ]
  else if cp ≤ 0x10FFFF then
    some [ UInt8.ofNat (0xF0 + cp / 262144)
         , UInt8.ofNat (0x80 + (cp / 4096) % 64)
         , UInt8.ofNat (0x80 + (cp / 64) % 64)
         , UInt8.ofNat (0x80 + cp % 64) ]
  else
    none

/-- RFC 8259 JSON string interior escape decoder (single-step on `xs`). -/
def decodeUnicodeEscape (restAfterU : List UInt8) : Option (List UInt8 × List UInt8) :=
  match parseHex4 restAfterU with
  | none => none
  | some (cp, rest1) =>
      if 0xD800 ≤ cp ∧ cp ≤ 0xDBFF then
        match rest1 with
        | 92 :: rest1a =>
            match rest1a with
            | 117 :: restAfterU2 =>
                match parseHex4 restAfterU2 with
                | none => none
                | some (lo, rest2) =>
                    if 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF then
                      let full := 0x10000 + (cp - 0xD800) * 1024 + (lo - 0xDC00)
                      match utf8EncodeCodepoint full with
                      | some bytes => some (bytes, rest2)
                      | none => none
                    else none
            | _ => none
        | _ => none
      else
        match utf8EncodeCodepoint cp with
        | some bytes => some (bytes, rest1)
        | none => none

theorem decodeUnicodeEscape_length_le {xs bytes rem : List UInt8}
    (h : decodeUnicodeEscape xs = some (bytes, rem)) :
    rem.length < xs.length := by
  unfold decodeUnicodeEscape at h
  cases hp : parseHex4 xs with
  | none => simp [hp] at h
  | some pair =>
      rcases pair with ⟨cp, rest1⟩
      have hlen1 := parseHex4_length hp
      simp only [hp] at h
      by_cases hsur : 0xD800 ≤ cp ∧ cp ≤ 0xDBFF
      · simp only [hsur] at h
        cases rest1 with
        | nil => simp at h
        | cons a rest1a =>
            by_cases ha : a = 92
            · subst ha
              simp only at h
              cases rest1a with
              | nil => simp at h
              | cons b restAfterU2 =>
                  by_cases hb : b = 117
                  · subst hb
                    simp only at h
                    cases hp2 : parseHex4 restAfterU2 with
                    | none => simp [hp2] at h
                    | some pair2 =>
                        rcases pair2 with ⟨lo, rest2⟩
                        have hlen2 := parseHex4_length hp2
                        simp only [hp2] at h
                        by_cases hlo : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF
                        · simp only [hlo] at h
                          cases hutf : utf8EncodeCodepoint (0x10000 + (cp - 0xD800) * 1024 + (lo - 0xDC00)) with
                          | none => simp [hutf] at h
                          | some bs =>
                              simp only [hutf] at h
                              rcases h with ⟨_, rfl⟩
                              simp only [List.length_cons] at hlen1
                              omega
                        · simp only [hlo, ↓reduceIte] at h
                          cases h
                  · cases b <;> simp_all
            · cases a <;> simp_all
      · simp only [hsur, ↓reduceIte] at h
        cases hutf : utf8EncodeCodepoint cp with
        | none => simp [hutf] at h
        | some bs =>
            simp only [hutf] at h
            rcases h with ⟨_, rfl⟩
            omega

/-- RFC 8259 JSON string interior decoder (matching `std::encoding::json` on ASCII & escapes). -/
def unescapeJsonText (xs : List UInt8) : Option (List UInt8) :=
  match xs with
  | [] => some []
  | b :: rest =>
      if b == 92 then
        match rest with
        | [] => none
        | c :: rest' =>
            if c == 34 then (34 :: ·) <$> unescapeJsonText rest'
            else if c == 92 then (92 :: ·) <$> unescapeJsonText rest'
            else if c == 47 then (47 :: ·) <$> unescapeJsonText rest'
            else if c == 98 then (8 :: ·) <$> unescapeJsonText rest'
            else if c == 102 then (12 :: ·) <$> unescapeJsonText rest'
            else if c == 110 then (10 :: ·) <$> unescapeJsonText rest'
            else if c == 114 then (13 :: ·) <$> unescapeJsonText rest'
            else if c == 116 then (9 :: ·) <$> unescapeJsonText rest'
            else if c == 117 then
              match _hdec : decodeUnicodeEscape rest' with
              | none => none
              | some (bytes, rem) =>
                  (bytes ++ ·) <$> unescapeJsonText rem
            else none
      else if b < 32 || b == 34 then
        none
      else
        (b :: ·) <$> unescapeJsonText rest
termination_by xs.length
decreasing_by
  all_goals simp_wf
  all_goals try omega
  · have := decodeUnicodeEscape_length_le _hdec
    omega

theorem unescapeJsonText_nil : unescapeJsonText [] = some [] := by
  rw [unescapeJsonText.eq_def]

theorem unescapeJsonText_backslash_char {c : UInt8} (hc : c ≠ 117) (rest' : List UInt8) :
    unescapeJsonText (92 :: c :: rest') =
      (if c == 34 then (34 :: ·) <$> unescapeJsonText rest'
       else if c == 92 then (92 :: ·) <$> unescapeJsonText rest'
       else if c == 47 then (47 :: ·) <$> unescapeJsonText rest'
       else if c == 98 then (8 :: ·) <$> unescapeJsonText rest'
       else if c == 102 then (12 :: ·) <$> unescapeJsonText rest'
       else if c == 110 then (10 :: ·) <$> unescapeJsonText rest'
       else if c == 114 then (13 :: ·) <$> unescapeJsonText rest'
       else if c == 116 then (9 :: ·) <$> unescapeJsonText rest'
       else none) := by
  conv => lhs; rw [unescapeJsonText.eq_def]
  simp [beq_false_of_ne hc]

theorem unescapeJsonText_backslash_u {rest' bytes rem : List UInt8}
    (hdec : decodeUnicodeEscape rest' = some (bytes, rem)) :
    unescapeJsonText (92 :: 117 :: rest') = (bytes ++ ·) <$> unescapeJsonText rem := by
  conv => lhs; rw [unescapeJsonText.eq_def]
  simp
  split <;> simp_all

theorem unescapeJsonText_nonbackslash {b : UInt8} (hb : b ≠ 92) (rest : List UInt8) :
    unescapeJsonText (b :: rest) =
      (if b < 32 || b == 34 then none else (b :: ·) <$> unescapeJsonText rest) := by
  conv => lhs; rw [unescapeJsonText.eq_def]
  simp [beq_false_of_ne hb]

def decodeJsonString : List UInt8 → Option (List UInt8)
  | 34 :: rest =>
      match rest.reverse with
      | 34 :: revInner => unescapeJsonText revInner.reverse
      | _ => none
  | _ => none

/-- Grammatical string-body consumer for the declarative nesting spec. -/
def consumeStringBody : List UInt8 → List UInt8
  | [] => []
  | b :: rest =>
      if b == 92 then
        match rest with
        | [] => []
        | _ :: rest' => consumeStringBody rest'
      else if b == 34 then
        rest
      else
        consumeStringBody rest

theorem consumeStringBody_length_le (xs : List UInt8) :
    (consumeStringBody xs).length ≤ xs.length := by
  match xs with
  | [] => simp [consumeStringBody]
  | b :: rest =>
      unfold consumeStringBody
      by_cases hb : b = 92
      · simp only [hb, beq_self_eq_true, ↓reduceIte]
        cases rest with
        | nil => simp
        | cons _ rest' =>
            have ih := consumeStringBody_length_le rest'
            simp; omega
      · by_cases hq : b = 34
        · simp [hq]
        · have ih := consumeStringBody_length_le rest
          simp only [beq_iff_eq, hb, hq, ↓reduceIte]
          exact Nat.le_trans ih (Nat.le_succ _)
termination_by xs.length

/-- Extracts all bytes outside JSON string literals. -/
def extractStructuralBytes (xs : List UInt8) : List UInt8 :=
  match xs with
  | [] => []
  | b :: rest =>
      if b == 34 then extractStructuralBytes (consumeStringBody rest)
      else b :: extractStructuralBytes rest
termination_by xs.length
decreasing_by
  all_goals (simp_wf; try (have := consumeStringBody_length_le rest); omega)

theorem extractStructuralBytes_nil : extractStructuralBytes [] = [] := by
  rw [extractStructuralBytes]

theorem extractStructuralBytes_quote (rest : List UInt8) :
    extractStructuralBytes (34 :: rest) = extractStructuralBytes (consumeStringBody rest) := by
  rw [extractStructuralBytes]
  simp

theorem extractStructuralBytes_nonquote {b : UInt8} (hb : b ≠ 34) (rest : List UInt8) :
    extractStructuralBytes (b :: rest) = b :: extractStructuralBytes rest := by
  rw [extractStructuralBytes]
  simp [hb]

def bracketDelta (b : UInt8) : Int :=
  if b == byteLBracket || b == byteLBrace then 1
  else if b == byteRBracket || b == byteRBrace then -1
  else 0

def netBalance (bs : List UInt8) : Int :=
  bs.foldl (fun acc b => acc + bracketDelta b) 0

/-- Declarative nesting specification: every prefix of the outside-string
    structural bytes has net bracket depth in `[0, 127]`. -/
def NestingSpec (text : List UInt8) : Prop :=
  ∀ p, List.IsPrefix p (extractStructuralBytes text) →
    0 ≤ netBalance p ∧ netBalance p ≤ (jsonMaximumNestingDepth : Int)

/-! ## 3. Theorems -/

/-! ### 3A. Escape Table & Byte-Level Properties -/

private theorem uint8_not_lt_32 {b : UInt8} (h : ¬ (b < byteControlLimit)) :
    b.toNat ≥ 32 := by
  have hlt : ¬ (b.toNat < 32) := by
    intro hlt'
    exact h (UInt8.lt_iff_toNat_lt.mpr hlt')
  omega

private theorem uint8_lt_32 {b : UInt8} (h : b < byteControlLimit) :
    b.toNat < 32 :=
  UInt8.lt_iff_toNat_lt.mp h

def hexLowerByte (n : Nat) : UInt8 :=
  UInt8.ofNat (if n < 10 then 48 + n else 87 + n)

def jsonEscapeFormula (n : Nat) : List UInt8 :=
  if n == 8 then [92, 98]
  else if n == 9 then [92, 116]
  else if n == 10 then [92, 110]
  else if n == 12 then [92, 102]
  else if n == 13 then [92, 114]
  else [92, 117, 48, 48, hexLowerByte (n / 16), hexLowerByte (n % 16)]

private theorem jsonEscapeTexts_length : jsonEscapeTexts.length = 32 := rfl

theorem jsonEscapeTexts_eq_formula :
    ∀ i : Fin 32, jsonEscapeTexts.getD i.1 [] = jsonEscapeFormula i.1 := by
  decide

theorem hexLowerByte_isHexDigitByte (n : Nat) (hn : n < 16) :
    isHexDigitByte (hexLowerByte n) = true := by
  decide +revert

theorem jsonEscapeTexts_valid (i : Fin 32) :
    ValidEscapedContent (jsonEscapeTexts.getD i.1 []) := by
  rw [jsonEscapeTexts_eq_formula]
  unfold jsonEscapeFormula
  have hi : i.1 < 32 := i.isLt
  by_cases h8 : i.1 = 8
  · simp [h8]; exact ValidEscapedContent.shortEsc (by decide) ValidEscapedContent.nil
  · by_cases h9 : i.1 = 9
    · simp [h9]; exact ValidEscapedContent.shortEsc (by decide) ValidEscapedContent.nil
    · by_cases h10 : i.1 = 10
      · simp [h10]; exact ValidEscapedContent.shortEsc (by decide) ValidEscapedContent.nil
      · by_cases h12 : i.1 = 12
        · simp [h12]; exact ValidEscapedContent.shortEsc (by decide) ValidEscapedContent.nil
        · by_cases h13 : i.1 = 13
          · simp [h13]; exact ValidEscapedContent.shortEsc (by decide) ValidEscapedContent.nil
          · simp only [beq_iff_eq, h8, h9, h10, h12, h13, ↓reduceIte]
            exact ValidEscapedContent.hexEsc
              (by decide) (by decide)
              (hexLowerByte_isHexDigitByte (i.1 / 16) (by omega))
              (hexLowerByte_isHexDigitByte (i.1 % 16) (by omega))
              ValidEscapedContent.nil

theorem escapeSpecialByte_table_bounds (b : UInt8)
    (hneQ : b ≠ byteQuote) (hneB : b ≠ byteBackslash) (hlt : b < byteControlLimit) :
    b.toNat < jsonEscapeTexts.length ∧
    escapeSpecialByte b = jsonEscapeTexts.getD b.toNat [] := by
  have hnat : b.toNat < 32 := uint8_lt_32 hlt
  refine ⟨by rw [jsonEscapeTexts_length]; exact hnat, ?_⟩
  unfold escapeSpecialByte
  simp [hneQ, hneB]

theorem ValidEscapedContent.append {xs ys : List UInt8}
    (hx : ValidEscapedContent xs) (hy : ValidEscapedContent ys) :
    ValidEscapedContent (xs ++ ys) := by
  induction hx with
  | nil => exact hy
  | plain hge hq hb _ ih => exact ValidEscapedContent.plain hge hq hb ih
  | shortEsc hc _ ih => exact ValidEscapedContent.shortEsc hc ih
  | hexEsc h1 h2 h3 h4 _ ih => exact ValidEscapedContent.hexEsc h1 h2 h3 h4 ih

theorem escapeByte_valid (b : UInt8) : ValidEscapedContent (escapeByte b) := by
  unfold escapeByte needsEscape escapeSpecialByte
  by_cases hq : b = byteQuote
  · subst hq
    exact ValidEscapedContent.shortEsc (by decide) ValidEscapedContent.nil
  · by_cases hb : b = byteBackslash
    · subst hb
      exact ValidEscapedContent.shortEsc (by decide) ValidEscapedContent.nil
    · by_cases hlt : b < byteControlLimit
      · have hltNat : b.toNat < 32 := uint8_lt_32 hlt
        simp [hq, hb, hlt]
        exact jsonEscapeTexts_valid ⟨b.toNat, hltNat⟩
      · have hge : b.toNat ≥ 32 := uint8_not_lt_32 hlt
        simp [hq, hb, hlt]
        exact ValidEscapedContent.plain hge hq hb ValidEscapedContent.nil

/-- Theorem 1 (Declarative Spec Soundness): `escapeJsonText` always produces
    a valid escaped JSON string interior (no raw control byte, quote, or backslash). -/
theorem escapeJsonText_valid_grammar (text : List UInt8) :
    ValidEscapedContent (escapeJsonText text) := by
  induction text with
  | nil => exact ValidEscapedContent.nil
  | cons b rest ih =>
      unfold escapeJsonText
      simp only [List.flatMap_cons]
      exact (escapeByte_valid b).append ih

/-- No control byte (`< 0x20`) can ever appear in any `ValidEscapedContent` list. -/
theorem ValidEscapedContent_no_control_bytes {xs : List UInt8}
    (hv : ValidEscapedContent xs) : ∀ b ∈ xs, b.toNat ≥ 32 := by
  induction hv with
  | nil =>
      intro b hb
      simp at hb
  | plain hge _ _ _ ih =>
      intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hge
      · exact ih b hb
  | shortEsc hc _ ih =>
      intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | rfl | hb
      · decide
      · decide +revert
      · exact ih b hb
  | hexEsc h1 h2 h3 h4 _ ih =>
      intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | hb
      · decide
      · decide
      · decide +revert
      · decide +revert
      · decide +revert
      · decide +revert
      · exact ih b hb

/-- Theorem 2 (No Control Bytes): `escapeJsonText` never emits any byte `< 0x20`. -/
theorem escapeJsonText_no_control_bytes (text : List UInt8) :
    ∀ b ∈ escapeJsonText text, b.toNat ≥ 32 :=
  ValidEscapedContent_no_control_bytes (escapeJsonText_valid_grammar text)

/-- Theorem 3 (Safe & UTF-8 Passthrough): bytes `≥ 0x20` other than `"` and `\`
    pass through unchanged (including all multibyte UTF-8 bytes `≥ 0x80`). -/
theorem escapeJsonText_passthrough (text : List UInt8)
    (hsafe : ∀ b ∈ text, b.toNat ≥ 32 ∧ b ≠ byteQuote ∧ b ≠ byteBackslash) :
    escapeJsonText text = text := by
  induction text with
  | nil => rfl
  | cons b rest ih =>
      have hb := hsafe b (by simp)
      have hrest := ih (fun x hx => hsafe x (by simp [hx]))
      have hneeds : needsEscape b = false := by
        unfold needsEscape
        rcases hb with ⟨hge, hq, hbk⟩
        have hlt : ¬ (b < byteControlLimit) := fun h => by
          have : b.toNat < 32 := uint8_lt_32 h
          omega
        simp [hq, hbk, hlt]
      unfold escapeJsonText
      simp only [List.flatMap_cons, escapeByte, hneeds, Bool.false_eq_true, ↓reduceIte,
        List.singleton_append]
      congr 1

/-- Theorem 4 (Output Size Bounds): `escapeJsonText` expands each byte to `1..6` bytes. -/
theorem escapeByte_length_bounds (b : UInt8) :
    1 ≤ (escapeByte b).length ∧ (escapeByte b).length ≤ 6 := by
  unfold escapeByte needsEscape escapeSpecialByte
  by_cases hq : b = byteQuote
  · simp [hq]
  · by_cases hb : b = byteBackslash
    · subst hb
      simp [byteBackslash, byteQuote]
    · by_cases hlt : b < byteControlLimit
      · have hltNat : b.toNat < 32 := uint8_lt_32 hlt
        simp only [hq, hb, hlt, ↓reduceIte, beq_iff_eq]
        have hlen := jsonEscapeTexts_eq_formula ⟨b.toNat, hltNat⟩
        simp only at hlen
        rw [hlen]
        unfold jsonEscapeFormula
        by_cases h8 : b.toNat = 8 <;> simp [h8]
        by_cases h9 : b.toNat = 9 <;> simp [h9]
        by_cases h10 : b.toNat = 10 <;> simp [h10]
        by_cases h12 : b.toNat = 12 <;> simp [h12]
        by_cases h13 : b.toNat = 13 <;> simp [h13]
      · simp [hq, hb, hlt]

theorem escapeJsonText_length_bounds (text : List UInt8) :
    text.length ≤ (escapeJsonText text).length ∧
    (escapeJsonText text).length ≤ 6 * text.length := by
  induction text with
  | nil => simp [escapeJsonText]
  | cons b rest ih =>
      have hb := escapeByte_length_bounds b
      simp only [escapeJsonText, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      omega

/-! ### 3B-bis. UTF-8 Validity Kept & Raw High-Byte Passthrough -/

def isUtf8Cont (b : UInt8) : Bool :=
  0x80 ≤ b.toNat && b.toNat ≤ 0xBF

def utf8Valid3Second (b1 b2 : UInt8) : Bool :=
  if b1.toNat == 0xE0 then 0xA0 ≤ b2.toNat && b2.toNat ≤ 0xBF
  else if b1.toNat == 0xED then 0x80 ≤ b2.toNat && b2.toNat ≤ 0x9F
  else isUtf8Cont b2

def utf8Valid4Second (b1 b2 : UInt8) : Bool :=
  if b1.toNat == 0xF0 then 0x90 ≤ b2.toNat && b2.toNat ≤ 0xBF
  else if b1.toNat == 0xF4 then 0x80 ≤ b2.toNat && b2.toNat ≤ 0x8F
  else isUtf8Cont b2

def isValidUtf8 : List UInt8 → Bool
  | [] => true
  | b1 :: rest =>
      if b1.toNat < 0x80 then
        isValidUtf8 rest
      else if 0xC2 ≤ b1.toNat && b1.toNat ≤ 0xDF then
        match rest with
        | b2 :: r2 => isUtf8Cont b2 && isValidUtf8 r2
        | [] => false
      else if 0xE0 ≤ b1.toNat && b1.toNat ≤ 0xEF then
        match rest with
        | b2 :: b3 :: r3 => utf8Valid3Second b1 b2 && isUtf8Cont b3 && isValidUtf8 r3
        | _ => false
      else if 0xF0 ≤ b1.toNat && b1.toNat ≤ 0xF4 then
        match rest with
        | b2 :: b3 :: b4 :: r4 =>
            utf8Valid4Second b1 b2 && isUtf8Cont b3 && isUtf8Cont b4 && isValidUtf8 r4
        | _ => false
      else
        false

private theorem isUtf8Cont_false_of_lt128 {b : UInt8} (hb : b.toNat < 0x80) :
    isUtf8Cont b = false := by
  unfold isUtf8Cont; simp; omega

private theorem utf8Valid3Second_false_of_lt128 (b1 : UInt8) {b2 : UInt8} (hb : b2.toNat < 0x80) :
    utf8Valid3Second b1 b2 = false := by
  unfold utf8Valid3Second isUtf8Cont
  by_cases hE0 : b1.toNat = 0xE0 <;> by_cases hED : b1.toNat = 0xED <;> simp [hE0, hED] <;> omega

private theorem utf8Valid4Second_false_of_lt128 (b1 : UInt8) {b2 : UInt8} (hb : b2.toNat < 0x80) :
    utf8Valid4Second b1 b2 = false := by
  unfold utf8Valid4Second isUtf8Cont
  by_cases hF0 : b1.toNat = 0xF0 <;> by_cases hF4 : b1.toNat = 0xF4 <;> simp [hF0, hF4] <;> omega

private theorem isValidUtf8_append_ascii (pre xs : List UInt8)
    (h : ∀ b ∈ pre, b.toNat < 0x80) :
    isValidUtf8 (pre ++ xs) = isValidUtf8 xs := by
  induction pre with
  | nil => rfl
  | cons b rest ih =>
      have hb : b.toNat < 0x80 := h b (by simp)
      simp only [List.cons_append]
      conv => lhs; unfold isValidUtf8
      simp [hb, ih (fun x hx => h x (by simp [hx]))]

private theorem escapeByte_lt128_all_ascii (b : UInt8) (hb : b.toNat < 0x80) :
    ∀ x ∈ escapeByte b, x.toNat < 0x80 := by
  have helper : ∀ k : Nat, k < 32 → ∀ x ∈ jsonEscapeTexts.getD k [], x.toNat < 128 := by
    decide +revert
  unfold escapeByte needsEscape escapeSpecialByte
  by_cases hq : b = byteQuote
  · subst hq; decide
  · by_cases hbk : b = byteBackslash
    · subst hbk; decide
    · by_cases hlt : b < byteControlLimit
      · have hltNat : b.toNat < 32 := uint8_lt_32 hlt
        simp [hq, hbk, hlt]
        exact helper b.toNat hltNat
      · simp [hq, hbk, hlt, hb]

private theorem escapeByte_ge128_eq (b : UInt8) (hb : b.toNat ≥ 0x80) :
    escapeByte b = [b] := by
  unfold escapeByte needsEscape
  have hq : b ≠ byteQuote := fun h => by subst h; revert hb; decide
  have hbk : b ≠ byteBackslash := fun h => by subst h; revert hb; decide
  have hlt : ¬ (b < byteControlLimit) := fun h => by
    have := uint8_lt_32 h
    omega
  simp [hq, hbk, hlt]

private theorem escapeJsonText_head_ascii {x : UInt8} (rest : List UInt8) (hx : x.toNat < 0x80) :
    ∃ y ys, escapeJsonText (x :: rest) = y :: ys ∧ y.toNat < 0x80 := by
  have hne : 1 ≤ (escapeByte x).length := (escapeByte_length_bounds x).1
  have hall := escapeByte_lt128_all_ascii x hx
  unfold escapeJsonText
  simp only [List.flatMap_cons]
  cases he : escapeByte x with
  | nil => rw [he] at hne; simp at hne
  | cons y ys' =>
      exact ⟨y, ys' ++ rest.flatMap escapeByte, rfl, hall y (by simp [he])⟩

private theorem escapeJsonText_preserves_isValidUtf8_aux (n : Nat) :
    ∀ xs : List UInt8, xs.length ≤ n → isValidUtf8 (escapeJsonText xs) = isValidUtf8 xs := by
  induction n with
  | zero =>
      intro xs hlen
      cases xs with
      | nil => rfl
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro xs hlen
      cases xs with
      | nil => rfl
      | cons b1 rest =>
          by_cases h1 : b1.toNat < 0x80
          · unfold escapeJsonText
            simp only [List.flatMap_cons]
            rw [isValidUtf8_append_ascii (escapeByte b1) _ (escapeByte_lt128_all_ascii b1 h1)]
            conv => rhs; unfold isValidUtf8
            simp only [h1, ↓reduceIte]
            exact ih rest (by simp at hlen; omega)
          · have h1ge : 0x80 ≤ b1.toNat := by omega
            have he1 : escapeJsonText (b1 :: rest) = b1 :: escapeJsonText rest := by
              simp [escapeJsonText, escapeByte_ge128_eq b1 h1ge]
            rw [he1]
            by_cases hc2 : 0xC2 ≤ b1.toNat && b1.toNat ≤ 0xDF
            · unfold isValidUtf8
              simp only [h1, hc2, ↓reduceIte]
              cases rest with
              | nil => simp [escapeJsonText]
              | cons b2 r2 =>
                  by_cases h2 : b2.toNat < 0x80
                  · rcases escapeJsonText_head_ascii r2 h2 with ⟨y2, ys2, he2, hy2⟩
                    rw [he2]
                    simp [isUtf8Cont_false_of_lt128 h2, isUtf8Cont_false_of_lt128 hy2]
                  · have h2ge : 0x80 ≤ b2.toNat := by omega
                    have he2 : escapeJsonText (b2 :: r2) = b2 :: escapeJsonText r2 := by
                      simp [escapeJsonText, escapeByte_ge128_eq b2 h2ge]
                    rw [he2]
                    simp [ih r2 (by simp at hlen; omega)]
            · by_cases hc3 : 0xE0 ≤ b1.toNat && b1.toNat ≤ 0xEF
              · unfold isValidUtf8
                simp only [h1, hc2, hc3, Bool.false_eq_true, ↓reduceIte]
                cases rest with
                | nil => simp [escapeJsonText]
                | cons b2 r2 =>
                    by_cases h2 : b2.toNat < 0x80
                    · rcases escapeJsonText_head_ascii r2 h2 with ⟨y2, ys2, he2, hy2⟩
                      rw [he2]
                      have hRhsNil : (match b2 :: r2 with
                          | b2' :: b3' :: r3' => utf8Valid3Second b1 b2' && isUtf8Cont b3' && isValidUtf8 r3'
                          | _ => false) = false := by
                        cases r2 with | nil => rfl | cons b3 r3 => simp [utf8Valid3Second_false_of_lt128 b1 h2]
                      cases ys2 with
                      | nil => simp [hRhsNil]
                      | cons y3 ys3 => simp [utf8Valid3Second_false_of_lt128 b1 hy2, hRhsNil]
                    · have h2ge : 0x80 ≤ b2.toNat := by omega
                      have he2 : escapeJsonText (b2 :: r2) = b2 :: escapeJsonText r2 := by
                        simp [escapeJsonText, escapeByte_ge128_eq b2 h2ge]
                      rw [he2]
                      cases r2 with
                      | nil => simp [escapeJsonText]
                      | cons b3 r3 =>
                          by_cases h3 : b3.toNat < 0x80
                          · rcases escapeJsonText_head_ascii r3 h3 with ⟨y3, ys3, he3, hy3⟩
                            rw [he3]
                            simp [isUtf8Cont_false_of_lt128 h3, isUtf8Cont_false_of_lt128 hy3]
                          · have h3ge : 0x80 ≤ b3.toNat := by omega
                            have he3 : escapeJsonText (b3 :: r3) = b3 :: escapeJsonText r3 := by
                              simp [escapeJsonText, escapeByte_ge128_eq b3 h3ge]
                            rw [he3]
                            simp [ih r3 (by simp at hlen; omega)]
              · by_cases hc4 : 0xF0 ≤ b1.toNat && b1.toNat ≤ 0xF4
                · unfold isValidUtf8
                  simp only [h1, hc2, hc3, hc4, Bool.false_eq_true, ↓reduceIte]
                  cases rest with
                  | nil => simp [escapeJsonText]
                  | cons b2 r2 =>
                      by_cases h2 : b2.toNat < 0x80
                      · rcases escapeJsonText_head_ascii r2 h2 with ⟨y2, ys2, he2, hy2⟩
                        rw [he2]
                        have hRhs : (match b2 :: r2 with
                            | b2' :: b3' :: b4' :: r4' =>
                                utf8Valid4Second b1 b2' && isUtf8Cont b3' && isUtf8Cont b4' && isValidUtf8 r4'
                            | _ => false) = false := by
                          cases r2 with
                          | nil => rfl
                          | cons _ r2' => cases r2' with | nil => rfl | cons _ _ => simp [utf8Valid4Second_false_of_lt128 b1 h2]
                        rw [hRhs]
                        cases ys2 with
                        | nil => rfl
                        | cons y3 ys3 =>
                            cases ys3 with
                            | nil => rfl
                            | cons y4 ys4 => simp [utf8Valid4Second_false_of_lt128 b1 hy2]
                      · have h2ge : 0x80 ≤ b2.toNat := by omega
                        have he2 : escapeJsonText (b2 :: r2) = b2 :: escapeJsonText r2 := by
                          simp [escapeJsonText, escapeByte_ge128_eq b2 h2ge]
                        rw [he2]
                        cases r2 with
                        | nil => simp [escapeJsonText]
                        | cons b3 r3 =>
                            by_cases h3 : b3.toNat < 0x80
                            · rcases escapeJsonText_head_ascii r3 h3 with ⟨y3, ys3, he3, hy3⟩
                              rw [he3]
                              have hRhs : (match b2 :: b3 :: r3 with
                                  | b2' :: b3' :: b4' :: r4' =>
                                      utf8Valid4Second b1 b2' && isUtf8Cont b3' && isUtf8Cont b4' && isValidUtf8 r4'
                                  | _ => false) = false := by
                                cases r3 with | nil => rfl | cons _ _ => simp [isUtf8Cont_false_of_lt128 h3]
                              rw [hRhs]
                              cases ys3 with
                              | nil => rfl
                              | cons y4 ys4 => simp [isUtf8Cont_false_of_lt128 hy3]
                            · have h3ge : 0x80 ≤ b3.toNat := by omega
                              have he3 : escapeJsonText (b3 :: r3) = b3 :: escapeJsonText r3 := by
                                simp [escapeJsonText, escapeByte_ge128_eq b3 h3ge]
                              rw [he3]
                              cases r3 with
                              | nil => simp [escapeJsonText]
                              | cons b4 r4 =>
                                  by_cases h4 : b4.toNat < 0x80
                                  · rcases escapeJsonText_head_ascii r4 h4 with ⟨y4, ys4, he4, hy4⟩
                                    rw [he4]
                                    simp [isUtf8Cont_false_of_lt128 h4, isUtf8Cont_false_of_lt128 hy4]
                                  · have h4ge : 0x80 ≤ b4.toNat := by omega
                                    have he4 : escapeJsonText (b4 :: r4) = b4 :: escapeJsonText r4 := by
                                      simp [escapeJsonText, escapeByte_ge128_eq b4 h4ge]
                                    rw [he4]
                                    simp [ih r4 (by simp at hlen; omega)]
                · unfold isValidUtf8
                  simp [h1, hc2, hc3, hc4]

/-- `escape_the_escaped_json_text` preserves UTF-8 validity both ways (valid UTF-8 stays
    valid, invalid UTF-8 stays invalid because high bytes `≥ 0x80` pass through verbatim). -/
theorem escapeJsonText_preserves_isValidUtf8 (text : List UInt8) :
    isValidUtf8 (escapeJsonText text) = isValidUtf8 text :=
  escapeJsonText_preserves_isValidUtf8_aux text.length text (Nat.le_refl _)

/-! ### 3B. Run-Batching Loop Equivalence (`append_the_escaped_json_text`) -/


private theorem drop_take_suc {α : Type} (xs : List α) (r i : Nat)
    (hri : r ≤ i) (hi : i < xs.length) :
    (xs.drop r).take (i + 1 - r) = (xs.drop r).take (i - r) ++ [xs[i]] := by
  have h1 : i + 1 - r = (i - r) + 1 := by omega
  rw [h1, List.take_add_one]
  have hlen : i - r < (xs.drop r).length := by simp; omega
  simp [List.getElem?_eq_getElem hlen, List.getElem_drop]
  have hidx : r + (i - r) = i := by omega
  simp [hidx]

private theorem drop_eq_cons {α : Type} (xs : List α) (i : Nat) (hi : i < xs.length) :
    xs.drop i = xs[i] :: xs.drop (i + 1) :=
  List.drop_eq_getElem_cons hi

private theorem appendEscapedLoop_invariant (text : List UInt8) (byteIdx runStart : Nat)
    (out : List UInt8) (hri : runStart ≤ byteIdx) (hi : byteIdx ≤ text.length)
    (hrun : ∀ k, runStart ≤ k → (hk : k < byteIdx) →
      needsEscape (text[k]'(by omega)) = false) :
    appendEscapedLoop text byteIdx runStart out =
      out ++ (text.drop runStart).take (byteIdx - runStart) ++
        (text.drop byteIdx).flatMap escapeByte := by
  unfold appendEscapedLoop
  split
  · rename_i hlt
    dsimp only
    split
    · rename_i hno
      have hno' : needsEscape text[byteIdx] = false := by
        simpa using hno
      have ih := appendEscapedLoop_invariant text (byteIdx + 1) runStart out
        (by omega) (by omega) (fun k hk1 hk2 => by
          by_cases heq : k = byteIdx
          · subst heq; exact hno'
          · exact hrun k hk1 (by omega))
      rw [ih]
      rw [drop_take_suc text runStart byteIdx hri hlt]
      rw [drop_eq_cons text byteIdx hlt]
      simp only [List.flatMap_cons, List.append_assoc]
      have heb : escapeByte text[byteIdx] = [text[byteIdx]] := by
        simp [escapeByte, hno']
      rw [heb]
    · rename_i hyes
      have hyes' : needsEscape text[byteIdx] = true := by
        cases hnb : needsEscape text[byteIdx]
        · exfalso; apply hyes; simp [hnb]
        · rfl
      let out1 :=
        if byteIdx > runStart then
          out ++ (text.drop runStart).take (byteIdx - runStart)
        else
          out
      let out2 := out1 ++ escapeSpecialByte text[byteIdx]
      have ih := appendEscapedLoop_invariant text (byteIdx + 1) (byteIdx + 1) out2
        (by omega) (by omega) (fun k hk1 hk2 => by omega)
      rw [ih]
      have htake0 : (text.drop (byteIdx + 1)).take (byteIdx + 1 - (byteIdx + 1)) = [] := by
        simp
      rw [htake0]
      rw [drop_eq_cons text byteIdx hlt]
      simp only [List.flatMap_cons, List.append_nil, List.append_assoc]
      have heb : escapeByte text[byteIdx] = escapeSpecialByte text[byteIdx] := by
        simp [escapeByte, hyes']
      rw [heb]
      dsimp only [out2, out1]
      by_cases hgt : byteIdx > runStart
      · simp [hgt, List.append_assoc]
      · have heq : byteIdx = runStart := by omega
        subst heq
        simp
  · rename_i hnlt
    have heq : byteIdx = text.length := by omega
    subst heq
    simp only [List.drop_length, List.flatMap_nil, List.append_nil]
    by_cases hgt : text.length > runStart
    · simp [hgt]
    · have hle : text.length = runStart := by omega
      subst hle
      simp
termination_by text.length - byteIdx

/-- Theorem 5 (Run-Batching Soundness & Completeness): C3's slice-batching
    implementation `append_the_escaped_json_text` matches byte-by-byte escaping
    and preserves any existing prefix in `out`. -/
theorem appendEscapedJsonText_eq_append_escapeJsonText (out text : List UInt8) :
    appendEscapedJsonText out text = out ++ escapeJsonText text := by
  unfold appendEscapedJsonText escapeJsonText
  have h := appendEscapedLoop_invariant text 0 0 out (by omega) (by omega) (fun k _ hk => by omega)
  simpa using h

theorem appendJsonString_eq_append_encodeJsonString (out text : List UInt8) :
    appendJsonString out text = out ++ encodeJsonString text := by
  unfold encodeJsonString appendJsonString
  rw [appendEscapedJsonText_eq_append_escapeJsonText]
  rw [appendEscapedJsonText_eq_append_escapeJsonText]
  simp [List.append_assoc]

/-- Theorem 6 (`append_the_json_string` Envelope & Safety): encoded JSON strings
    begin and end with `"`, have valid interior grammar, and contain no control byte. -/
theorem encodeJsonString_spec (text : List UInt8) :
    encodeJsonString text = [byteQuote] ++ escapeJsonText text ++ [byteQuote] ∧
    ValidEscapedContent (escapeJsonText text) ∧
    (∀ b ∈ encodeJsonString text, b.toNat ≥ 32) := by
  have hform : encodeJsonString text = [byteQuote] ++ escapeJsonText text ++ [byteQuote] := by
    unfold encodeJsonString appendJsonString
    rw [appendEscapedJsonText_eq_append_escapeJsonText]
    simp
  refine ⟨hform, escapeJsonText_valid_grammar text, ?_⟩
  rw [hform]
  intro b hb
  simp only [List.mem_append, List.mem_singleton] at hb
  rcases hb with (rfl | hb) | rfl
  · decide
  · exact escapeJsonText_no_control_bytes text b hb
  · decide

private theorem isValidUtf8_append_lt128_right_aux (n : Nat) :
    ∀ (xs suf : List UInt8), xs.length ≤ n → (∀ b ∈ suf, b.toNat < 0x80) → isValidUtf8 suf = true →
      isValidUtf8 (xs ++ suf) = isValidUtf8 xs := by
  induction n with
  | zero =>
      intro xs suf hlen _ hsuf
      cases xs with
      | nil => simp [hsuf]; rfl
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro xs suf hlen hs hsuf
      cases xs with
      | nil => simp [hsuf]; rfl
      | cons b1 rest =>
          by_cases h1 : b1.toNat < 0x80
          · simp only [List.cons_append]
            conv => lhs; unfold isValidUtf8
            conv => rhs; unfold isValidUtf8
            simp [h1, ih rest suf (by simp at hlen; omega) hs hsuf]
          · by_cases hc2 : 0xC2 ≤ b1.toNat && b1.toNat ≤ 0xDF
            · simp only [List.cons_append]
              unfold isValidUtf8
              simp only [h1, hc2, ↓reduceIte]
              cases rest with
              | nil =>
                  cases suf with
                  | nil => rfl
                  | cons s1 _ => simp [isUtf8Cont_false_of_lt128 (hs s1 (by simp))]
              | cons b2 r2 =>
                  simp only [List.cons_append]
                  simp [ih r2 suf (by simp at hlen; omega) hs hsuf]
            · by_cases hc3 : 0xE0 ≤ b1.toNat && b1.toNat ≤ 0xEF
              · simp only [List.cons_append]
                unfold isValidUtf8
                simp only [h1, hc2, hc3, Bool.false_eq_true, ↓reduceIte]
                cases rest with
                | nil =>
                    cases suf with
                    | nil => rfl
                    | cons s1 s2 =>
                        cases s2 with
                        | nil => rfl
                        | cons _ _ => simp [utf8Valid3Second_false_of_lt128 b1 (hs s1 (by simp))]
                | cons b2 r2 =>
                    cases r2 with
                    | nil =>
                        cases suf with
                        | nil => rfl
                        | cons s1 _ => simp [isUtf8Cont_false_of_lt128 (hs s1 (by simp))]
                    | cons b3 r3 =>
                        simp only [List.cons_append]
                        simp [ih r3 suf (by simp at hlen; omega) hs hsuf]
              · by_cases hc4 : 0xF0 ≤ b1.toNat && b1.toNat ≤ 0xF4
                · simp only [List.cons_append]
                  unfold isValidUtf8
                  simp only [h1, hc2, hc3, hc4, Bool.false_eq_true, ↓reduceIte]
                  cases rest with
                  | nil =>
                      cases suf with
                      | nil => rfl
                      | cons s1 s2 =>
                          cases s2 with
                          | nil => rfl
                          | cons _ s3 =>
                              cases s3 with
                              | nil => rfl
                              | cons _ _ => simp [utf8Valid4Second_false_of_lt128 b1 (hs s1 (by simp))]
                  | cons b2 r2 =>
                      cases r2 with
                      | nil =>
                          cases suf with
                          | nil => rfl
                          | cons s1 s2 =>
                              cases s2 with
                              | nil => rfl
                              | cons _ _ => simp [isUtf8Cont_false_of_lt128 (hs s1 (by simp))]
                      | cons b3 r3 =>
                          cases r3 with
                          | nil =>
                              cases suf with
                              | nil => rfl
                              | cons s1 _ => simp [isUtf8Cont_false_of_lt128 (hs s1 (by simp))]
                          | cons b4 r4 =>
                              simp only [List.cons_append]
                              simp [ih r4 suf (by simp at hlen; omega) hs hsuf]
                · simp only [List.cons_append]
                  unfold isValidUtf8
                  simp [h1, hc2, hc3, hc4]

theorem encodeJsonString_passes_del :
    encodeJsonString [0x7F] = [34, 0x7F, 34] := by
  have h := encodeJsonString_spec [0x7F]
  rw [h.1]
  decide

theorem encodeJsonString_preserves_isValidUtf8 (text : List UInt8) :
    isValidUtf8 (encodeJsonString text) = isValidUtf8 text := by
  have hform := (encodeJsonString_spec text).1
  have hq : byteQuote.toNat < 0x80 := by decide
  rw [hform, List.append_assoc]
  rw [isValidUtf8_append_ascii [byteQuote] _ (by intro b hb; simp at hb; subst hb; exact hq)]
  rw [isValidUtf8_append_lt128_right_aux (escapeJsonText text).length (escapeJsonText text) [byteQuote]
    (Nat.le_refl _) (by intro b hb; simp at hb; subst hb; exact hq) (by decide)]
  exact escapeJsonText_preserves_isValidUtf8 text

/-- Raw high bytes (`≥ 0x80`) pass through `unescapeJsonText` without UTF-8 validation. -/
theorem unescapeJsonText_raw_high_bytes_passthrough (bs : List UInt8)
    (h : ∀ b ∈ bs, 0x80 ≤ b.toNat) :
    unescapeJsonText bs = some bs := by
  induction bs with
  | nil => exact unescapeJsonText_nil
  | cons b rest ih =>
      have hb : 0x80 ≤ b.toNat := h b (by simp)
      have hne92 : b ≠ 92 := fun h' => by subst h'; revert hb; decide
      have hne34 : b ≠ 34 := fun h' => by subst h'; revert hb; decide
      have hnot32 : ¬ (b < 32) := fun hlt => by
        have : b.toNat < 32 := uint8_lt_32 hlt
        omega
      rw [unescapeJsonText_nonbackslash hne92 rest]
      simp [hnot32, beq_false_of_ne hne34, ih (fun x hx => h x (by simp [hx]))]

/-- Contrast theorem: raw UTF-8 surrogates & invalid sequences pass through both
    `escapeJsonText` and `unescapeJsonText`, whereas `\uD800` is rejected. -/
theorem writertext_invalid_utf8_and_surrogate_contrast :
    isValidUtf8 [0x80] = false ∧
    isValidUtf8 [0xC0, 0x80] = false ∧
    isValidUtf8 [0xED, 0xA0, 0x80] = false ∧
    isValidUtf8 [0xF4, 0x90, 0x80, 0x80] = false ∧
    isValidUtf8 [0xFF] = false ∧
    escapeJsonText [0xED, 0xA0, 0x80] = [0xED, 0xA0, 0x80] ∧
    unescapeJsonText [0xED, 0xA0, 0x80] = some [0xED, 0xA0, 0x80] ∧
    escapeJsonText [0xC0, 0x80] = [0xC0, 0x80] ∧
    unescapeJsonText [0xC0, 0x80] = some [0xC0, 0x80] ∧
    decodeUnicodeEscape [68, 56, 48, 48] = none ∧
    unescapeJsonText [92, 117, 68, 56, 48, 48] = none := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · exact unescapeJsonText_raw_high_bytes_passthrough [0xED, 0xA0, 0x80] (by decide)
  · decide
  · exact unescapeJsonText_raw_high_bytes_passthrough [0xC0, 0x80] (by decide)
  · decide
  · conv => lhs; rw [unescapeJsonText.eq_def]
    simp
    split
    · rfl
    · rename_i heq
      have hnd : decodeUnicodeEscape [68, 56, 48, 48] = none := by decide
      rw [hnd] at heq; cases heq

/-! ### 3C. Unescaping Inversion & Injectivity -/

private theorem hexVal_hexLowerByte (n : Nat) (hn : n < 16) :
    hexVal (hexLowerByte n) = some n := by
  decide +revert

private theorem unescape_escapeByte_cons (b : UInt8) (tail : List UInt8) :
    unescapeJsonText (escapeByte b ++ tail) = (b :: ·) <$> unescapeJsonText tail := by
  unfold escapeByte needsEscape escapeSpecialByte
  by_cases hq : b = byteQuote
  · subst hq
    simp only [byteQuote, byteBackslash, beq_self_eq_true, Bool.true_or, ↓reduceIte,
      List.cons_append, List.nil_append]
    rw [unescapeJsonText_backslash_char (by decide)]
    simp
  · by_cases hb : b = byteBackslash
    · subst hb
      simp only [byteBackslash, byteQuote, beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte]
      change unescapeJsonText (92 :: 92 :: tail) = _
      rw [unescapeJsonText_backslash_char (by decide)]
      simp
    · by_cases hlt : b < byteControlLimit
      · have hltNat : b.toNat < 32 := uint8_lt_32 hlt
        simp only [hq, hb, hlt, decide_true, Bool.or_true, ↓reduceIte, beq_iff_eq]
        rw [jsonEscapeTexts_eq_formula ⟨b.toNat, hltNat⟩]
        unfold jsonEscapeFormula
        by_cases h8 : b.toNat = 8
        · have hb8 : b = 8 := UInt8.toNat_inj.mp h8
          subst hb8
          change unescapeJsonText (92 :: 98 :: tail) = _
          rw [unescapeJsonText_backslash_char (by decide)]
          simp
        · by_cases h9 : b.toNat = 9
          · have hb9 : b = 9 := UInt8.toNat_inj.mp h9
            subst hb9
            change unescapeJsonText (92 :: 116 :: tail) = _
            rw [unescapeJsonText_backslash_char (by decide)]
            simp
          · by_cases h10 : b.toNat = 10
            · have hb10 : b = 10 := UInt8.toNat_inj.mp h10
              subst hb10
              change unescapeJsonText (92 :: 110 :: tail) = _
              rw [unescapeJsonText_backslash_char (by decide)]
              simp
            · by_cases h12 : b.toNat = 12
              · have hb12 : b = 12 := UInt8.toNat_inj.mp h12
                subst hb12
                change unescapeJsonText (92 :: 102 :: tail) = _
                rw [unescapeJsonText_backslash_char (by decide)]
                simp
              · by_cases h13 : b.toNat = 13
                · have hb13 : b = 13 := UInt8.toNat_inj.mp h13
                  subst hb13
                  change unescapeJsonText (92 :: 114 :: tail) = _
                  rw [unescapeJsonText_backslash_char (by decide)]
                  simp
                · simp only [beq_iff_eq, h8, h9, h10, h12, h13, ↓reduceIte]
                  change unescapeJsonText (92 :: 117 :: 48 :: 48 :: hexLowerByte (b.toNat / 16) ::
                    hexLowerByte (b.toNat % 16) :: tail) = _
                  have hd1 : hexVal 48 = some 0 := by decide
                  have hd3 : hexVal (hexLowerByte (b.toNat / 16)) = some (b.toNat / 16) :=
                    hexVal_hexLowerByte (b.toNat / 16) (by omega)
                  have hd4 : hexVal (hexLowerByte (b.toNat % 16)) = some (b.toNat % 16) :=
                    hexVal_hexLowerByte (b.toNat % 16) (by omega)
                  have hcp : b.toNat / 16 * 16 + b.toNat % 16 = b.toNat := by omega
                  have hcpLt : b.toNat < 0x80 := by omega
                  have hnotSur : ¬ (0xD800 ≤ b.toNat ∧ b.toNat ≤ 0xDBFF) := by omega
                  have hu : utf8EncodeCodepoint b.toNat = some [b] := by
                    unfold utf8EncodeCodepoint
                    simp [hcpLt, UInt8.ofNat_toNat]
                  have hdec : decodeUnicodeEscape
                      (48 :: 48 :: hexLowerByte (b.toNat / 16) :: hexLowerByte (b.toNat % 16) :: tail) =
                      some ([b], tail) := by
                    unfold decodeUnicodeEscape parseHex4
                    simp only [hd1, hd3, hd4, Nat.zero_mul, Nat.zero_add]
                    rw [hcp]
                    simp [hnotSur, hu]
                  rw [unescapeJsonText_backslash_u hdec]
                  cases unescapeJsonText tail <;> simp
      · have hnotLt : ¬ (b < 32) := hlt
        simp only [beq_false_of_ne hq, beq_false_of_ne hb, hlt, Bool.false_or,
          decide_false, Bool.false_eq_true, ↓reduceIte, List.singleton_append]
        have h92 : b ≠ 92 := hb
        have h34 : b ≠ 34 := hq
        rw [unescapeJsonText_nonbackslash h92]
        simp [hnotLt, beq_false_of_ne h34]

/-- Theorem 7 (Unescaping Inverts Escaping): `unescapeJsonText` recovers the exact
    original byte sequence from `escapeJsonText`. -/
theorem unescape_escapeJsonText (text : List UInt8) :
    unescapeJsonText (escapeJsonText text) = some text := by
  have aux : ∀ xs tail, unescapeJsonText (escapeJsonText xs ++ tail) =
      (xs ++ ·) <$> unescapeJsonText tail := by
    intro xs
    induction xs with
    | nil =>
        intro tail
        simp [escapeJsonText]
    | cons b rest ih =>
        intro tail
        unfold escapeJsonText
        simp only [List.flatMap_cons, List.append_assoc]
        rw [unescape_escapeByte_cons b (List.flatMap escapeByte rest ++ tail)]
        change (b :: ·) <$> unescapeJsonText (escapeJsonText rest ++ tail) = _
        rw [ih tail]
        cases unescapeJsonText tail <;> simp
  have h := aux text []
  rw [unescapeJsonText_nil] at h
  simpa using h

/-- Theorem 8 (Full JSON String Round-Trip): `decodeJsonString` inverts `encodeJsonString`. -/
theorem decode_encodeJsonString (text : List UInt8) :
    decodeJsonString (encodeJsonString text) = some text := by
  have hform := (encodeJsonString_spec text).1
  rw [hform]
  simp only [byteQuote, List.cons_append, List.nil_append]
  unfold decodeJsonString
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.reverse_reverse]
  exact unescape_escapeJsonText text

/-- Theorem 9 (Injectivity / Uniqueness): distinct inputs produce distinct escaped outputs
    and distinct encoded JSON strings. -/
theorem escapeJsonText_injective {xs ys : List UInt8}
    (h : escapeJsonText xs = escapeJsonText ys) : xs = ys := by
  have h1 := unescape_escapeJsonText xs
  have h2 := unescape_escapeJsonText ys
  rw [h] at h1
  rw [h1] at h2
  exact Option.some.inj h2

theorem encodeJsonString_injective {xs ys : List UInt8}
    (h : encodeJsonString xs = encodeJsonString ys) : xs = ys := by
  have h1 := decode_encodeJsonString xs
  have h2 := decode_encodeJsonString ys
  rw [h] at h1
  rw [h1] at h2
  exact Option.some.inj h2

/-! ### 3D. Nesting Law Soundness, Completeness, Bounds, and Attack Rejection -/

theorem runNesting_append (st : NestingState) (xs ys : List UInt8) :
    runNesting st (xs ++ ys) =
      match runNesting st xs with
      | none => none
      | some st' => runNesting st' ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons b rest ih =>
      simp only [List.cons_append, runNesting]
      cases hstep : stepNesting st b with
      | none => rfl
      | some st' => exact ih st'

/-- Any `ValidEscapedContent` inside an open string literal keeps `insideString = true`,
    leaves `nextByteIsEscaped = false`, and leaves `nestingDepth` completely untouched. -/
theorem ValidEscapedContent_preserves_string_state {xs : List UInt8}
    (hv : ValidEscapedContent xs) (d : Nat) :
    runNesting { nestingDepth := d, insideString := true, nextByteIsEscaped := false } xs =
      some { nestingDepth := d, insideString := true, nextByteIsEscaped := false } := by
  induction hv with
  | nil => rfl
  | @plain b _ _ hq hb _ ih =>
      have hstep : stepNesting { nestingDepth := d, insideString := true, nextByteIsEscaped := false } b =
          some { nestingDepth := d, insideString := true, nextByteIsEscaped := false } := by
        unfold stepNesting
        simp [beq_false_of_ne hq, beq_false_of_ne hb]
      simp only [runNesting, hstep]
      exact ih
  | @shortEsc c _ _ _ ih =>
      have h1 : stepNesting { nestingDepth := d, insideString := true, nextByteIsEscaped := false } byteBackslash =
          some { nestingDepth := d, insideString := true, nextByteIsEscaped := true } := by
        unfold stepNesting
        simp [byteBackslash]
      have h2 : stepNesting { nestingDepth := d, insideString := true, nextByteIsEscaped := true } c =
          some { nestingDepth := d, insideString := true, nextByteIsEscaped := false } := by
        unfold stepNesting
        simp
      simp only [runNesting, h1, h2]
      exact ih
  | @hexEsc d1 d2 d3 d4 _ h1 h2 h3 h4 _ ih =>
      have hbs : stepNesting { nestingDepth := d, insideString := true, nextByteIsEscaped := false } byteBackslash =
          some { nestingDepth := d, insideString := true, nextByteIsEscaped := true } := by
        unfold stepNesting
        simp [byteBackslash]
      have hclr : stepNesting { nestingDepth := d, insideString := true, nextByteIsEscaped := true } 117 =
          some { nestingDepth := d, insideString := true, nextByteIsEscaped := false } := by
        unfold stepNesting; simp
      have hstepHex : ∀ c, isHexDigitByte c = true →
          stepNesting { nestingDepth := d, insideString := true, nextByteIsEscaped := false } c =
          some { nestingDepth := d, insideString := true, nextByteIsEscaped := false } := by
        intro c hc
        have hneB : c ≠ byteBackslash := by decide +revert
        have hneQ : c ≠ byteQuote := by decide +revert
        unfold stepNesting
        simp [beq_false_of_ne hneB, beq_false_of_ne hneQ]
      simp only [runNesting, hbs, hclr, hstepHex d1 h1, hstepHex d2 h2, hstepHex d3 h3, hstepHex d4 h4]
      exact ih

/-- Theorem 10a (No Raw Quote or Dangling Backslash in `escapeJsonText`):
    inside an open string literal, `escapeJsonText text` never exits the string
    at any prefix and never leaves `nextByteIsEscaped = true` at the end. -/
theorem ValidEscapedContent_prefix_stays_inside_string {xs p : List UInt8}
    (hv : ValidEscapedContent xs) (hp : List.IsPrefix p xs) (d : Nat) :
    ∃ esc, runNesting { nestingDepth := d, insideString := true, nextByteIsEscaped := false } p =
      some { nestingDepth := d, insideString := true, nextByteIsEscaped := esc } := by
  induction hv generalizing p with
  | nil =>
      have hnil : p = [] := List.eq_nil_of_prefix_nil hp
      subst hnil
      exact ⟨false, rfl⟩
  | @plain _ rest _ hq hb _ ih =>
      cases p with
      | nil => exact ⟨false, rfl⟩
      | cons p0 ps =>
          rcases List.cons_prefix_cons.mp hp with ⟨rfl, hps⟩
          have hstep : stepNesting { nestingDepth := d, insideString := true, nextByteIsEscaped := false } p0 =
              some { nestingDepth := d, insideString := true, nextByteIsEscaped := false } := by
            unfold stepNesting; simp [beq_false_of_ne hq, beq_false_of_ne hb]
          simp only [runNesting, hstep]
          exact ih hps
  | @shortEsc _ rest _ _ ih =>
      cases p with
      | nil => exact ⟨false, rfl⟩
      | cons p0 ps =>
          rcases List.cons_prefix_cons.mp hp with ⟨rfl, hps⟩
          have h1 : stepNesting { nestingDepth := d, insideString := true, nextByteIsEscaped := false } byteBackslash =
              some { nestingDepth := d, insideString := true, nextByteIsEscaped := true } := by
            unfold stepNesting; simp [byteBackslash]
          cases ps with
          | nil =>
              exact ⟨true, by simp [runNesting, h1]⟩
          | cons p1 ps' =>
              rcases List.cons_prefix_cons.mp hps with ⟨rfl, hps'⟩
              have h2 : stepNesting { nestingDepth := d, insideString := true, nextByteIsEscaped := true } p1 =
                  some { nestingDepth := d, insideString := true, nextByteIsEscaped := false } := by
                unfold stepNesting; simp
              simp only [runNesting, h1, h2]
              exact ih hps'
  | @hexEsc _ _ _ _ rest h1 h2 h3 h4 _ ih =>
      have hbs : stepNesting { nestingDepth := d, insideString := true, nextByteIsEscaped := false } byteBackslash =
          some { nestingDepth := d, insideString := true, nextByteIsEscaped := true } := by
        unfold stepNesting; simp [byteBackslash]
      have hclr : stepNesting { nestingDepth := d, insideString := true, nextByteIsEscaped := true } 117 =
          some { nestingDepth := d, insideString := true, nextByteIsEscaped := false } := by
        unfold stepNesting; simp
      have hstepHex : ∀ c, isHexDigitByte c = true →
          stepNesting { nestingDepth := d, insideString := true, nextByteIsEscaped := false } c =
          some { nestingDepth := d, insideString := true, nextByteIsEscaped := false } := by
        intro c hc
        have hneB : c ≠ byteBackslash := by decide +revert
        have hneQ : c ≠ byteQuote := by decide +revert
        unfold stepNesting; simp [beq_false_of_ne hneB, beq_false_of_ne hneQ]
      cases p with
      | nil => exact ⟨false, rfl⟩
      | cons p0 ps =>
          rcases List.cons_prefix_cons.mp hp with ⟨rfl, hps⟩
          cases ps with
          | nil => exact ⟨true, by simp [runNesting, hbs]⟩
          | cons p1 ps1 =>
              rcases List.cons_prefix_cons.mp hps with ⟨rfl, hps1⟩
              cases ps1 with
              | nil => exact ⟨false, by simp [runNesting, hbs, hclr]⟩
              | cons p2 ps2 =>
                  rcases List.cons_prefix_cons.mp hps1 with ⟨rfl, hps2⟩
                  cases ps2 with
                  | nil => exact ⟨false, by simp [runNesting, hbs, hclr, hstepHex p2 h1]⟩
                  | cons p3 ps3 =>
                      rcases List.cons_prefix_cons.mp hps2 with ⟨rfl, hps3⟩
                      cases ps3 with
                      | nil => exact ⟨false, by simp [runNesting, hbs, hclr, hstepHex p2 h1, hstepHex p3 h2]⟩
                      | cons p4 ps4 =>
                          rcases List.cons_prefix_cons.mp hps3 with ⟨rfl, hps4⟩
                          cases ps4 with
                          | nil => exact ⟨false, by simp [runNesting, hbs, hclr, hstepHex p2 h1, hstepHex p3 h2, hstepHex p4 h3]⟩
                          | cons p5 ps5 =>
                              rcases List.cons_prefix_cons.mp hps4 with ⟨rfl, hps5⟩
                              simp only [runNesting, hbs, hclr, hstepHex p2 h1, hstepHex p3 h2, hstepHex p4 h3, hstepHex p5 h4]
                              exact ih hps5

theorem escapeJsonText_no_raw_quote_or_backslash (text p : List UInt8)
    (hp : List.IsPrefix p (escapeJsonText text)) (d : Nat) :
    (∃ esc, runNesting { nestingDepth := d, insideString := true, nextByteIsEscaped := false } p =
      some { nestingDepth := d, insideString := true, nextByteIsEscaped := esc }) ∧
    runNesting { nestingDepth := d, insideString := true, nextByteIsEscaped := false }
      (escapeJsonText text) =
      some { nestingDepth := d, insideString := true, nextByteIsEscaped := false } :=
  ⟨ValidEscapedContent_prefix_stays_inside_string (escapeJsonText_valid_grammar text) hp d,
   ValidEscapedContent_preserves_string_state (escapeJsonText_valid_grammar text) d⟩

/-- Theorem 10b (Cross-Function Security / Quote-Injection Freedom): wrapping ANY
    payload (even brackets/quotes/backslashes) in `append_the_json_string` leaves
    `stays_within_the_nesting_law`'s state completely invariant. -/
theorem encodeJsonString_preserves_nesting_state (d : Nat) (text : List UInt8) :
    runNesting { nestingDepth := d, insideString := false, nextByteIsEscaped := false }
      (encodeJsonString text) =
      some { nestingDepth := d, insideString := false, nextByteIsEscaped := false } := by
  have hspec := encodeJsonString_spec text
  rw [hspec.1]
  have hopen : stepNesting { nestingDepth := d, insideString := false, nextByteIsEscaped := false } byteQuote =
      some { nestingDepth := d, insideString := true, nextByteIsEscaped := false } := by
    unfold stepNesting
    simp [byteQuote]
  have hclose : stepNesting { nestingDepth := d, insideString := true, nextByteIsEscaped := false } byteQuote =
      some { nestingDepth := d, insideString := false, nextByteIsEscaped := false } := by
    unfold stepNesting
    simp [byteQuote, byteBackslash]
  simp only [List.singleton_append, runNesting, hopen, runNesting_append]
  rw [ValidEscapedContent_preserves_string_state hspec.2.1 d]
  simp [hclose]

theorem staysWithinNestingLaw_encodeJsonString (text : List UInt8) :
    staysWithinNestingLaw (encodeJsonString text) = true := by
  unfold staysWithinNestingLaw
  rw [encodeJsonString_preserves_nesting_state 0 text]
  rfl

/-- Theorem 11 (Depth Ceiling & Overflow Freedom): `nestingDepth` never exceeds
    `127` in any accepted state and every step keeps `nestingDepth ≤ 128` (no `sz` overflow). -/
theorem stepNesting_depth_bound {st st' : NestingState} {b : UInt8}
    (hbound : st.nestingDepth ≤ jsonMaximumNestingDepth)
    (hstep : stepNesting st b = some st') :
    st'.nestingDepth ≤ jsonMaximumNestingDepth := by
  unfold stepNesting at hstep
  split at hstep
  · split at hstep
    · cases hstep; exact hbound
    · split at hstep
      · cases hstep; exact hbound
      · split at hstep
        · cases hstep; exact hbound
        · cases hstep; exact hbound
  · split at hstep
    · cases hstep; exact hbound
    · split at hstep
      · dsimp only at hstep
        split at hstep
        · cases hstep
        · cases hstep; dsimp only; omega
      · split at hstep
        · split at hstep
          · cases hstep
          · cases hstep; dsimp only; omega
        · cases hstep; exact hbound

theorem runNesting_depth_bound {st st' : NestingState} {text : List UInt8}
    (hbound : st.nestingDepth ≤ jsonMaximumNestingDepth)
    (hrun : runNesting st text = some st') :
    st'.nestingDepth ≤ jsonMaximumNestingDepth := by
  induction text generalizing st with
  | nil =>
      cases hrun
      exact hbound
  | cons b rest ih =>
      simp only [runNesting] at hrun
      cases hstep : stepNesting st b with
      | none =>
          rw [hstep] at hrun
          cases hrun
      | some st1 =>
          rw [hstep] at hrun
          exact ih (stepNesting_depth_bound hbound hstep) hrun

/-- Helper connecting `consumeStringBody` with `runNesting` inside a string literal. -/
private theorem runNesting_stringBody_isSome (d : Nat) (xs : List UInt8) :
    (runNesting { nestingDepth := d, insideString := true, nextByteIsEscaped := false } xs).isSome =
      (runNesting { nestingDepth := d, insideString := false, nextByteIsEscaped := false }
        (consumeStringBody xs)).isSome := by
  match xs with
  | [] =>
      simp [consumeStringBody, runNesting]
  | b :: rest =>
      by_cases hb : b = 92
      · subst hb
        have h1 : stepNesting { nestingDepth := d, insideString := true, nextByteIsEscaped := false } 92 =
            some { nestingDepth := d, insideString := true, nextByteIsEscaped := true } := by
          unfold stepNesting; simp [byteBackslash]
        cases rest with
        | nil =>
            simp [consumeStringBody, runNesting, h1]
        | cons c rest' =>
            have h2 : stepNesting { nestingDepth := d, insideString := true, nextByteIsEscaped := true } c =
                some { nestingDepth := d, insideString := true, nextByteIsEscaped := false } := by
              unfold stepNesting; simp
            simp only [consumeStringBody, beq_self_eq_true, ↓reduceIte, runNesting, h1, h2]
            exact runNesting_stringBody_isSome d rest'
      · by_cases hq : b = 34
        · subst hq
          have h1 : stepNesting { nestingDepth := d, insideString := true, nextByteIsEscaped := false } 34 =
              some { nestingDepth := d, insideString := false, nextByteIsEscaped := false } := by
            unfold stepNesting; simp [byteQuote, byteBackslash]
          unfold consumeStringBody
          simp [runNesting, h1]
        · have h1 : stepNesting { nestingDepth := d, insideString := true, nextByteIsEscaped := false } b =
              some { nestingDepth := d, insideString := true, nextByteIsEscaped := false } := by
            unfold stepNesting; simp [byteQuote, byteBackslash, hb, hq]
          unfold consumeStringBody
          simp only [beq_iff_eq, hb, hq, ↓reduceIte]
          simp only [runNesting, h1]
          exact runNesting_stringBody_isSome d rest

private theorem netBalance_cons (b : UInt8) (xs : List UInt8) :
    netBalance (b :: xs) = bracketDelta b + netBalance xs := by
  unfold netBalance
  simp only [List.foldl_cons]
  have aux : ∀ (ys : List UInt8) (a : Int),
      ys.foldl (fun acc x => acc + bracketDelta x) a =
        a + ys.foldl (fun acc x => acc + bracketDelta x) 0 := by
    intro ys
    induction ys with
    | nil => intro a; simp
    | cons y ys ih =>
        intro a
        simp only [List.foldl_cons, Int.zero_add]
        rw [ih (a + bracketDelta y), ih (bracketDelta y)]
        omega
  rw [aux xs (0 + bracketDelta b)]
  omega

private theorem isSome_structural_iff (d : Nat) (hd : d ≤ jsonMaximumNestingDepth)
    (text : List UInt8) :
    (runNesting { nestingDepth := d, insideString := false, nextByteIsEscaped := false } text).isSome = true ↔
      (∀ p, List.IsPrefix p (extractStructuralBytes text) →
        0 ≤ (d : Int) + netBalance p ∧ (d : Int) + netBalance p ≤ (jsonMaximumNestingDepth : Int)) := by
  match text with
  | [] =>
      simp only [runNesting, Option.isSome_some, extractStructuralBytes_nil, true_iff]
      intro p hp
      have hpnil : p = [] := List.eq_nil_of_prefix_nil hp
      subst hpnil
      simp [netBalance]
      omega
  | b :: rest =>
      by_cases hq : b = 34
      · subst hq
        have hstepq : stepNesting { nestingDepth := d, insideString := false, nextByteIsEscaped := false } 34 =
            some { nestingDepth := d, insideString := true, nextByteIsEscaped := false } := by
          unfold stepNesting; simp [byteQuote]
        simp only [runNesting, hstepq, extractStructuralBytes_quote]
        rw [runNesting_stringBody_isSome d rest]
        exact isSome_structural_iff d hd (consumeStringBody rest)
      · rw [extractStructuralBytes_nonquote hq rest]
        by_cases hopen : b == byteLBracket || b == byteLBrace
        · have hdelta : bracketDelta b = 1 := by
            unfold bracketDelta; simp [hopen]
          have hstep : stepNesting { nestingDepth := d, insideString := false, nextByteIsEscaped := false } b =
              if d + 1 > jsonMaximumNestingDepth then none
              else some { nestingDepth := d + 1, insideString := false, nextByteIsEscaped := false } := by
            unfold stepNesting
            simp [hq, byteQuote, hopen]
          simp only [runNesting, hstep]
          by_cases hgt : d + 1 > jsonMaximumNestingDepth
          · simp only [hgt, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
            intro hall
            have h1 := hall [b] (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩)
            have hbal : netBalance [b] = 1 := by simp [netBalance, hdelta]
            rw [hbal] at h1
            omega
          · have hd1 : d + 1 ≤ jsonMaximumNestingDepth := by omega
            simp only [hgt, ↓reduceIte]
            rw [isSome_structural_iff (d + 1) hd1 rest]
            constructor
            · intro hall p hp
              cases p with
              | nil =>
                  simp [netBalance]; omega
              | cons p0 ps =>
                  rcases List.cons_prefix_cons.mp hp with ⟨rfl, hps⟩
                  have hrec := hall ps hps
                  rw [netBalance_cons, hdelta]
                  omega
            · intro hall ps hps
              have hrec := hall (b :: ps) (List.cons_prefix_cons.mpr ⟨rfl, hps⟩)
              rw [netBalance_cons, hdelta] at hrec
              omega
        · have hopenFalse : (b == byteLBracket || b == byteLBrace) = false := by
            cases h : (b == byteLBracket || b == byteLBrace) <;> simp_all
          by_cases hclose : b == byteRBracket || b == byteRBrace
          · have hdelta : bracketDelta b = -1 := by
              unfold bracketDelta; simp [hopenFalse, hclose]
            have hstep : stepNesting { nestingDepth := d, insideString := false, nextByteIsEscaped := false } b =
                if d == 0 then none
                else some { nestingDepth := d - 1, insideString := false, nextByteIsEscaped := false } := by
              unfold stepNesting
              simp [hq, byteQuote, hopenFalse, hclose]
            simp only [runNesting, hstep]
            by_cases hd0 : d = 0
            · subst hd0
              simp only [beq_self_eq_true, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
              intro hall
              have h1 := hall [b] (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩)
              have hbal : netBalance [b] = -1 := by simp [netBalance, hdelta]
              rw [hbal] at h1
              omega
            · have hd1 : d - 1 ≤ jsonMaximumNestingDepth := by omega
              have hbeq : (d == 0) = false := beq_false_of_ne hd0
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
              rw [isSome_structural_iff (d - 1) hd1 rest]
              constructor
              · intro hall p hp
                cases p with
                | nil =>
                    simp [netBalance]; omega
                | cons p0 ps =>
                    rcases List.cons_prefix_cons.mp hp with ⟨rfl, hps⟩
                    have hrec := hall ps hps
                    rw [netBalance_cons, hdelta]
                    omega
              · intro hall ps hps
                have hrec := hall (b :: ps) (List.cons_prefix_cons.mpr ⟨rfl, hps⟩)
                rw [netBalance_cons, hdelta] at hrec
                omega
          · have hcloseFalse : (b == byteRBracket || b == byteRBrace) = false := by
              cases h : (b == byteRBracket || b == byteRBrace) <;> simp_all
            have hdelta : bracketDelta b = 0 := by
              unfold bracketDelta; simp [hopenFalse, hcloseFalse]
            have hstep : stepNesting { nestingDepth := d, insideString := false, nextByteIsEscaped := false } b =
                some { nestingDepth := d, insideString := false, nextByteIsEscaped := false } := by
              unfold stepNesting
              simp [hq, byteQuote, hopenFalse, hcloseFalse]
            simp only [runNesting, hstep]
            rw [isSome_structural_iff d hd rest]
            constructor
            · intro hall p hp
              cases p with
              | nil =>
                  simp [netBalance]; omega
              | cons p0 ps =>
                  rcases List.cons_prefix_cons.mp hp with ⟨rfl, hps⟩
                  have hrec := hall ps hps
                  rw [netBalance_cons, hdelta]
                  omega
            · intro hall ps hps
              have hrec := hall (b :: ps) (List.cons_prefix_cons.mpr ⟨rfl, hps⟩)
              rw [netBalance_cons, hdelta] at hrec
              omega
termination_by text.length
decreasing_by
  all_goals simp_wf
  · have := consumeStringBody_length_le rest
    omega
  all_goals omega

/-- Theorem 12 (Soundness & Completeness of `stays_within_the_nesting_law`):
    `staysWithinNestingLaw text = true` if and only if every prefix of outside-string
    structural bytes keeps net bracket balance in `[0, 127]`. -/
theorem staysWithinNestingLaw_iff_spec (text : List UInt8) :
    staysWithinNestingLaw text = true ↔ NestingSpec text := by
  unfold staysWithinNestingLaw NestingSpec
  have h := isSome_structural_iff 0 (by decide) text
  simpa using h

private theorem extractStructuralBytes_replicate {b : UInt8} (hb : b ≠ 34) (k : Nat) :
    extractStructuralBytes (List.replicate k b) = List.replicate k b := by
  induction k with
  | zero => exact extractStructuralBytes_nil
  | succ k ih =>
      rw [List.replicate_succ, extractStructuralBytes_nonquote hb, ih]

private theorem extractStructuralBytes_append_nonquote {xs ys : List UInt8}
    (hxs : ∀ b ∈ xs, b ≠ 34) :
    extractStructuralBytes (xs ++ ys) = xs ++ extractStructuralBytes ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx : x ≠ 34 := hxs x (by simp)
      simp only [List.cons_append]
      rw [extractStructuralBytes_nonquote hx, ih (fun z hz => hxs z (by simp [hz]))]

private theorem prefix_eq_take {α : Type} {p xs : List α} (hp : List.IsPrefix p xs) :
    p = xs.take p.length := by
  rcases hp with ⟨t, rfl⟩
  simp

/-- Theorem 13 (Attack-Class Rejection — Depth Bomb): any input with `n > 127`
    consecutive `[` (or `{`) outside strings is rejected. -/
theorem staysWithinNestingLaw_rejects_depth_bomb (n : Nat) (hn : n > jsonMaximumNestingDepth) :
    staysWithinNestingLaw (List.replicate n byteLBracket) = false := by
  have hnot : ¬ (staysWithinNestingLaw (List.replicate n byteLBracket) = true) := by
    rw [staysWithinNestingLaw_iff_spec]
    intro hspec
    have hbal : ∀ k, netBalance (List.replicate k byteLBracket) = (k : Int) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
          rw [List.replicate_succ, netBalance_cons, ih]
          have hd : bracketDelta byteLBracket = 1 := by decide
          omega
    have hpref : List.IsPrefix (List.replicate n byteLBracket)
        (extractStructuralBytes (List.replicate n byteLBracket)) := by
      rw [extractStructuralBytes_replicate (by decide)]
      exact List.prefix_refl _
    have hbound := (hspec (List.replicate n byteLBracket) hpref).2
    rw [hbal] at hbound
    omega
  cases h : staysWithinNestingLaw (List.replicate n byteLBracket)
  · rfl
  · exact absurd h hnot

/-- Theorem 14 (Exact Ceiling Acceptance): `n ≤ 127` nested `[`s followed by `n` `]`s
    is accepted. -/
theorem staysWithinNestingLaw_accepts_up_to_ceiling (n : Nat) (hn : n ≤ jsonMaximumNestingDepth) :
    staysWithinNestingLaw (List.replicate n byteLBracket ++ List.replicate n byteRBracket) = true := by
  rw [staysWithinNestingLaw_iff_spec]
  unfold NestingSpec
  rw [extractStructuralBytes_append_nonquote (fun b hb => by
    have := List.eq_of_mem_replicate hb
    subst this; decide)]
  rw [extractStructuralBytes_replicate (by decide)]
  have hbalOpen : ∀ k, netBalance (List.replicate k byteLBracket) = (k : Int) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [List.replicate_succ, netBalance_cons, ih]
        have hd : bracketDelta byteLBracket = 1 := by decide
        omega
  have hbalClose : ∀ k, netBalance (List.replicate k byteRBracket) = -(k : Int) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [List.replicate_succ, netBalance_cons, ih]
        have hd : bracketDelta byteRBracket = -1 := by decide
        omega
  have hbalAppend : ∀ xs ys, netBalance (xs ++ ys) = netBalance xs + netBalance ys := by
    intro xs ys
    induction xs with
    | nil => simp [netBalance]
    | cons x xs ih => simp [List.cons_append, netBalance_cons, ih]; omega
  intro p hp
  have hprefCases : ∀ {α : Type} {p a b : List α}, List.IsPrefix p (a ++ b) →
      List.IsPrefix p a ∨ ∃ p2, p = a ++ p2 ∧ List.IsPrefix p2 b := by
    intro α p a b hp
    induction a generalizing p with
    | nil => exact Or.inr ⟨p, rfl, hp⟩
    | cons x xs ih =>
        cases p with
        | nil => exact Or.inl List.nil_prefix
        | cons y ys =>
            rcases List.cons_prefix_cons.mp hp with ⟨rfl, hys⟩
            rcases ih hys with hleft | ⟨p2, rfl, hp2⟩
            · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, hleft⟩)
            · exact Or.inr ⟨p2, rfl, hp2⟩
  rcases hprefCases hp with hleft | ⟨p2, rfl, hp2⟩
  · have hlen : p.length ≤ n := by
      have := List.IsPrefix.length_le hleft
      simpa using this
    have hpEq : p = List.replicate p.length byteLBracket := by
      rw [prefix_eq_take hleft, List.take_replicate]
      simp [Nat.min_eq_left hlen]
    rw [hpEq, hbalOpen]
    omega
  · have hlen : p2.length ≤ n := by
      have := List.IsPrefix.length_le hp2
      simpa using this
    have hp2Eq : p2 = List.replicate p2.length byteRBracket := by
      rw [prefix_eq_take hp2, List.take_replicate]
      simp [Nat.min_eq_left hlen]
    rw [hbalAppend, hbalOpen, hp2Eq, hbalClose]
    omega

/-- Theorem 15 (Attack-Class Rejection — Underflow): any balanced prefix followed
    by `]` or `}` (and arbitrary trailing bytes) is rejected immediately. -/
theorem staysWithinNestingLaw_rejects_underflow_after_balanced
    (pref tail : List UInt8)
    (hbal : runNesting { nestingDepth := 0, insideString := false, nextByteIsEscaped := false } pref =
      some { nestingDepth := 0, insideString := false, nextByteIsEscaped := false }) :
    staysWithinNestingLaw (pref ++ byteRBracket :: tail) = false ∧
    staysWithinNestingLaw (pref ++ byteRBrace :: tail) = false := by
  unfold staysWithinNestingLaw
  have hrb : stepNesting { nestingDepth := 0, insideString := false, nextByteIsEscaped := false } byteRBracket = none := by
    decide
  have hrc : stepNesting { nestingDepth := 0, insideString := false, nextByteIsEscaped := false } byteRBrace = none := by
    decide
  constructor
  · rw [runNesting_append, hbal]
    simp [runNesting, hrb]
  · rw [runNesting_append, hbal]
    simp [runNesting, hrc]

/-- Theorem 16 (String Shielding): arbitrarily many brackets inside a JSON string
    literal (`n = 200` or any `n`) are ignored by `stays_within_the_nesting_law`. -/
theorem staysWithinNestingLaw_ignores_brackets_in_string (n : Nat) :
    staysWithinNestingLaw ([byteQuote] ++ List.replicate n byteLBracket ++ [byteQuote]) = true := by
  have h1 : ∀ k, runNesting { nestingDepth := 0, insideString := true, nextByteIsEscaped := false }
      (List.replicate k byteLBracket) =
      some { nestingDepth := 0, insideString := true, nextByteIsEscaped := false } := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [List.replicate_succ]
        have hstep : stepNesting { nestingDepth := 0, insideString := true, nextByteIsEscaped := false } byteLBracket =
            some { nestingDepth := 0, insideString := true, nextByteIsEscaped := false } := by
          unfold stepNesting; simp [byteLBracket, byteBackslash, byteQuote]
        simp only [runNesting, hstep]
        exact ih
  unfold staysWithinNestingLaw
  have hopen : stepNesting { nestingDepth := 0, insideString := false, nextByteIsEscaped := false } byteQuote =
      some { nestingDepth := 0, insideString := true, nextByteIsEscaped := false } := by
    unfold stepNesting; simp [byteQuote]
  simp only [List.singleton_append, runNesting, hopen, runNesting_append, h1]
  have hclose : stepNesting { nestingDepth := 0, insideString := true, nextByteIsEscaped := false } byteQuote =
      some { nestingDepth := 0, insideString := false, nextByteIsEscaped := false } := by
    unfold stepNesting; simp [byteQuote, byteBackslash]
  simp [hclose]

/-! ### 3E. Strengthened Nesting Law Theorems & Structural Stack Comparison -/

def checkWellFormed (stack : List UInt8) (inStr esc : Bool) : List UInt8 → Bool
  | [] => stack.isEmpty && !inStr && !esc
  | b :: rest =>
      if inStr then
        if esc then checkWellFormed stack true false rest
        else if b == byteBackslash then checkWellFormed stack true true rest
        else if b == byteQuote then checkWellFormed stack false false rest
        else checkWellFormed stack true false rest
      else
        if b == byteQuote then checkWellFormed stack true false rest
        else if b == byteLBracket || b == byteLBrace then
          if stack.length + 1 > jsonMaximumNestingDepth then false
          else checkWellFormed (b :: stack) false false rest
        else if b == byteRBracket then
          match stack with
          | top :: tail => if top == byteLBracket then checkWellFormed tail false false rest else false
          | [] => false
        else if b == byteRBrace then
          match stack with
          | top :: tail => if top == byteLBrace then checkWellFormed tail false false rest else false
          | [] => false
        else checkWellFormed stack false false rest

def WellFormedBrackets (text : List UInt8) : Prop :=
  checkWellFormed [] false false text = true

private theorem checkWellFormed_implies_runNesting (bs stack : List UInt8) (inStr esc : Bool)
    (hEscOutside : inStr = false → esc = false)
    (h : checkWellFormed stack inStr esc bs = true) :
    ∃ stack' : List UInt8,
      runNesting { nestingDepth := stack.length, insideString := inStr, nextByteIsEscaped := esc } bs =
        some { nestingDepth := stack'.length, insideString := false, nextByteIsEscaped := false } ∧
      stack'.isEmpty = true := by
  induction bs generalizing stack inStr esc with
  | nil =>
      unfold checkWellFormed at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases h with ⟨⟨hst, hns⟩, hesc⟩
      subst hns; subst hesc
      exact ⟨stack, rfl, hst⟩
  | cons b rest ih =>
      unfold checkWellFormed at h
      unfold runNesting
      by_cases hIn : inStr = true
      · subst hIn
        by_cases hEsc : esc = true
        · subst hEsc
          simp only [↓reduceIte] at h
          have hstep : stepNesting { nestingDepth := stack.length, insideString := true, nextByteIsEscaped := true } b =
              some { nestingDepth := stack.length, insideString := true, nextByteIsEscaped := false } := by
            unfold stepNesting; simp
          simp only [hstep]
          exact ih stack true false (fun hc => by cases hc) h
        · have hEscF : esc = false := Bool.eq_false_iff.mpr hEsc
          subst hEscF
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          by_cases hB : b == byteBackslash
          · simp only [hB, ↓reduceIte] at h
            have hstep : stepNesting { nestingDepth := stack.length, insideString := true, nextByteIsEscaped := false } b =
                some { nestingDepth := stack.length, insideString := true, nextByteIsEscaped := true } := by
              unfold stepNesting; simp [hB]
            simp only [hstep]
            exact ih stack true true (fun hc => by cases hc) h
          · simp only [hB, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hQ : b == byteQuote
            · simp only [hQ, ↓reduceIte] at h
              have hstep : stepNesting { nestingDepth := stack.length, insideString := true, nextByteIsEscaped := false } b =
                  some { nestingDepth := stack.length, insideString := false, nextByteIsEscaped := false } := by
                unfold stepNesting; simp [hB, hQ]
              simp only [hstep]
              exact ih stack false false (fun _ => rfl) h
            · simp only [hQ, Bool.false_eq_true, ↓reduceIte] at h
              have hstep : stepNesting { nestingDepth := stack.length, insideString := true, nextByteIsEscaped := false } b =
                  some { nestingDepth := stack.length, insideString := true, nextByteIsEscaped := false } := by
                unfold stepNesting; simp [hB, hQ]
              simp only [hstep]
              exact ih stack true false (fun hc => by cases hc) h
      · have hInF : inStr = false := Bool.eq_false_iff.mpr hIn
        subst hInF
        have hEscF := hEscOutside rfl
        subst hEscF
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases hQ : b == byteQuote
        · simp only [hQ, ↓reduceIte] at h
          have hstep : stepNesting { nestingDepth := stack.length, insideString := false, nextByteIsEscaped := false } b =
              some { nestingDepth := stack.length, insideString := true, nextByteIsEscaped := false } := by
            unfold stepNesting; simp [hQ]
          simp only [hstep]
          exact ih stack true false (fun hc => by cases hc) h
        · simp only [hQ, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hOp : b == byteLBracket || b == byteLBrace
          · simp only [hOp, ↓reduceIte] at h
            by_cases hOver : stack.length + 1 > jsonMaximumNestingDepth
            · simp [hOver] at h
            · simp only [hOver, ↓reduceIte] at h
              have hstep : stepNesting { nestingDepth := stack.length, insideString := false, nextByteIsEscaped := false } b =
                  some { nestingDepth := (b :: stack).length, insideString := false, nextByteIsEscaped := false } := by
                unfold stepNesting
                simp [hQ, hOp, hOver]
              simp only [hstep]
              exact ih (b :: stack) false false (fun _ => rfl) h
          · simp only [hOp, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hRb : b == byteRBracket
            · simp only [hRb, ↓reduceIte] at h
              cases stack with
              | nil => simp at h
              | cons top tail =>
                  by_cases hTop : top == byteLBracket
                  · simp only [hTop, ↓reduceIte] at h
                    have hstep : stepNesting { nestingDepth := (top :: tail).length, insideString := false, nextByteIsEscaped := false } b =
                        some { nestingDepth := tail.length, insideString := false, nextByteIsEscaped := false } := by
                      unfold stepNesting
                      have hClose : (b == byteRBracket || b == byteRBrace) = true := by simp [hRb]
                      simp [hQ, hOp, hClose]
                    simp only [hstep]
                    exact ih tail false false (fun _ => rfl) h
                  · simp [hTop] at h
            · simp only [hRb, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hRc : b == byteRBrace
              · simp only [hRc, ↓reduceIte] at h
                cases stack with
                | nil => simp at h
                | cons top tail =>
                    by_cases hTop : top == byteLBrace
                    · simp only [hTop, ↓reduceIte] at h
                      have hstep : stepNesting { nestingDepth := (top :: tail).length, insideString := false, nextByteIsEscaped := false } b =
                          some { nestingDepth := tail.length, insideString := false, nextByteIsEscaped := false } := by
                        unfold stepNesting
                        have hClose : (b == byteRBracket || b == byteRBrace) = true := by simp [hRc]
                        simp [hQ, hOp, hClose]
                      simp only [hstep]
                      exact ih tail false false (fun _ => rfl) h
                    · simp [hTop] at h
              · simp only [hRc, Bool.false_eq_true, ↓reduceIte] at h
                have hstep : stepNesting { nestingDepth := stack.length, insideString := false, nextByteIsEscaped := false } b =
                    some { nestingDepth := stack.length, insideString := false, nextByteIsEscaped := false } := by
                  unfold stepNesting
                  simp [hQ, hOp, hRb, hRc]
                simp only [hstep]
                exact ih stack false false (fun _ => rfl) h

theorem WellFormedBrackets_implies_staysWithinNestingLaw (text : List UInt8)
    (hwf : WellFormedBrackets text) :
    staysWithinNestingLaw text = true := by
  unfold WellFormedBrackets at hwf
  rcases checkWellFormed_implies_runNesting text [] false false (fun _ => rfl) hwf with ⟨_, hrun, _⟩
  simp only [List.length_nil] at hrun
  unfold staysWithinNestingLaw
  rw [hrun]
  rfl

/-- Documents why `stays_within_the_nesting_law` is strictly weaker than full JSON
    bracket well-formedness: unclosed strings/brackets (`"["`, `"\""`, `"\"\\"`) and
    mismatched closers (`"[}"`) are intentionally left to `parse_document`
    (`std::encoding::json::parse`). -/
theorem staysWithinNestingLaw_strictly_weaker_than_WellFormedBrackets :
    (staysWithinNestingLaw [byteLBracket, byteRBrace] = true ∧ ¬ WellFormedBrackets [byteLBracket, byteRBrace]) ∧
    (staysWithinNestingLaw [byteLBracket] = true ∧ ¬ WellFormedBrackets [byteLBracket]) ∧
    (staysWithinNestingLaw [byteQuote] = true ∧ ¬ WellFormedBrackets [byteQuote]) ∧
    (staysWithinNestingLaw [byteQuote, byteBackslash] = true ∧ ¬ WellFormedBrackets [byteQuote, byteBackslash]) := by
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩ <;>
  · unfold WellFormedBrackets; decide

/-- Non-vacuous transparency of encoded JSON strings at ANY depth `d`: splicing
    `encodeJsonString payload` (containing arbitrary brackets, quotes, and backslashes)
    at an outside-string prefix never alters `runNesting` or `staysWithinNestingLaw`. -/
theorem staysWithinNestingLaw_encodeJsonString_transparent (pref payload suff : List UInt8) (d : Nat)
    (hpref : runNesting { nestingDepth := 0, insideString := false, nextByteIsEscaped := false } pref =
      some { nestingDepth := d, insideString := false, nextByteIsEscaped := false }) :
    staysWithinNestingLaw (pref ++ encodeJsonString payload ++ suff) =
    staysWithinNestingLaw (pref ++ suff) := by
  unfold staysWithinNestingLaw
  rw [List.append_assoc, runNesting_append, runNesting_append, hpref]
  dsimp only
  rw [runNesting_append, encodeJsonString_preserves_nesting_state d payload]

/-- Mixed `{` / `[` nesting chain with embedded arbitrarily-encoded string payload
    up to exact depth `127`: every prefix remains within `[0, 127]` and returns to depth `0`. -/
theorem staysWithinNestingLaw_mixed_nesting_chain
    (opens : List UInt8) (payload : List UInt8)
    (hOpens : ∀ b ∈ opens, b = byteLBracket ∨ b = byteLBrace)
    (hLen : opens.length ≤ jsonMaximumNestingDepth) :
    staysWithinNestingLaw
      (opens ++ encodeJsonString payload ++
        opens.reverse.map (fun b => if b == byteLBracket then byteRBracket else byteRBrace)) = true := by
  have stepOpenChain : ∀ (xs : List UInt8) (d : Nat),
      (∀ b ∈ xs, b = byteLBracket ∨ b = byteLBrace) →
      d + xs.length ≤ jsonMaximumNestingDepth →
      runNesting { nestingDepth := d, insideString := false, nextByteIsEscaped := false } xs =
        some { nestingDepth := d + xs.length, insideString := false, nextByteIsEscaped := false } := by
    intro xs
    induction xs with
    | nil => intro d _ _; simp; rfl
    | cons x rest ih =>
        intro d hx hd
        have hx0 := hx x (by simp)
        have hle : ¬ (d + 1 > jsonMaximumNestingDepth) := by
          simp only [List.length_cons] at hd
          omega
        have hstep : stepNesting { nestingDepth := d, insideString := false, nextByteIsEscaped := false } x =
            some { nestingDepth := d + 1, insideString := false, nextByteIsEscaped := false } := by
          unfold stepNesting
          rcases hx0 with rfl | rfl
          · simp [byteLBracket, byteQuote, hle]
          · simp [byteLBrace, byteLBracket, byteQuote, hle]
        simp only [runNesting, hstep]
        have hrest := ih (d + 1) (fun z hz => hx z (by simp [hz])) (by simp only [List.length_cons] at hd; omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrest
  have stepCloseChain : ∀ (xs : List UInt8) (k : Nat),
      runNesting { nestingDepth := k + xs.length, insideString := false, nextByteIsEscaped := false }
        (xs.map (fun b => if b == byteLBracket then byteRBracket else byteRBrace)) =
        some { nestingDepth := k, insideString := false, nextByteIsEscaped := false } := by
    intro xs
    induction xs with
    | nil => intro k; simp; rfl
    | cons x rest ih =>
        intro k
        simp only [List.map_cons, runNesting]
        have hnz : ¬ ((k + (x :: rest).length == 0) = true) := by simp
        have hsub : k + (x :: rest).length - 1 = k + rest.length := by simp
        have hstep : stepNesting { nestingDepth := k + (x :: rest).length, insideString := false, nextByteIsEscaped := false }
            (if x == byteLBracket then byteRBracket else byteRBrace) =
            some { nestingDepth := k + rest.length, insideString := false, nextByteIsEscaped := false } := by
          by_cases hxb : x == byteLBracket
          · simp only [hxb, ↓reduceIte]
            unfold stepNesting
            simp [byteRBracket, byteLBracket, byteLBrace, byteQuote]
          · simp only [hxb, Bool.false_eq_true, ↓reduceIte]
            unfold stepNesting
            simp [byteRBrace, byteLBracket, byteLBrace, byteQuote]
        rw [hstep]
        exact ih k
  unfold staysWithinNestingLaw
  rw [List.append_assoc, runNesting_append]
  rw [stepOpenChain opens 0 hOpens (by simpa using hLen)]
  simp only [Nat.zero_add, runNesting_append, encodeJsonString_preserves_nesting_state opens.length payload]
  have hrev := stepCloseChain opens.reverse 0
  simp only [Nat.zero_add, List.length_reverse] at hrev
  rw [hrev]
  rfl

/-! ## 4. Conformance Vectors (Curated Adversarial + Bounded Exhaustive) -/

def allSingleBytes : List (List UInt8) :=
  (List.range 256).map (fun n => [UInt8.ofNat n])

def curatedEscapeVectors : List (List UInt8) :=
  [ []
  , bytesOf "hello"
  , bytesOf "a\"b\\c\x08d"
  , bytesOf "café.jpg"
  , bytesOf "🚀"
  , bytesOf "\x01\x1f"
  , bytesOf "\x08\x09\x0a\x0c\x0d"
  , [0x00, 0x31, 0x61, 0x00]
  , bytesOf "abc\"def"
  , bytesOf "\"\\"
  , bytesOf "\\u0000\\n\\t\\\""
  , bytesOf "x\",\"admin\":true,\""
  , bytesOf "[[[[{\"a\":}]]]]"
  , [0x7f, 0x80, 0xc3, 0xa9, 0xff]
  , bytesOf "/slash/stays/raw"
  , List.replicate 80 0x61
  , List.replicate 35 0x61 ++ bytesOf "\"\\" ++ List.replicate 35 0x62 ++ bytesOf "\n\t\x01" ++ List.replicate 35 0x63
  , bytesOf "</script><script>alert(1)</script>"
  , [0xe2, 0x80, 0xa8]
  , [0xe2, 0x80, 0xa9]
  , [0x80]
  , [0xc0, 0x80]
  , [0xed, 0xa0, 0x80]
  , [0xf4, 0x90, 0x80, 0x80]
  ]

def enumLen2 (alpha : List UInt8) : List (List UInt8) :=
  alpha.flatMap (fun a => alpha.map (fun b => [a, b]))

def enumLen3 (alpha : List UInt8) : List (List UInt8) :=
  alpha.flatMap (fun a => alpha.flatMap (fun b => alpha.map (fun c => [a, b, c])))

def enumLen4 (alpha : List UInt8) : List (List UInt8) :=
  alpha.flatMap (fun a =>
    alpha.flatMap (fun b =>
      alpha.flatMap (fun c => alpha.map (fun d => [a, b, c, d]))))

def escapeAlpha2 : List UInt8 := [0x00, 0x08, 0x0a, 0x22, 0x5c, 0x61, 0x7f, 0xc3]
def escapeAlpha3 : List UInt8 := [0x00, 0x0a, 0x22, 0x5c, 0x61]

def escapeVectors : List (List UInt8) :=
  curatedEscapeVectors ++ allSingleBytes ++ enumLen2 escapeAlpha2 ++ enumLen3 escapeAlpha3

def altOpen (n : Nat) : List UInt8 :=
  (List.range n).map (fun i => if i % 2 == 0 then byteLBracket else byteLBrace)

def altClose (n : Nat) : List UInt8 :=
  (List.range n).reverse.map (fun i => if i % 2 == 0 then byteRBracket else byteRBrace)

def curatedNestingVectors : List (List UInt8) :=
  [ []
  , bytesOf "123"
  , bytesOf "true"
  , bytesOf "null"
  , bytesOf "\"hello\""
  , List.replicate 127 byteLBracket ++ List.replicate 127 byteRBracket
  , List.replicate 127 byteLBrace ++ List.replicate 127 byteRBrace
  , altOpen 127 ++ altClose 127
  , List.replicate 128 byteLBracket
  , List.replicate 128 byteLBrace
  , altOpen 128
  , List.replicate 127 byteLBracket ++ [byteRBracket, byteLBracket, byteLBracket]
  , List.replicate 127 byteLBracket ++ List.replicate 127 byteRBracket ++ [byteLBracket]
  , List.replicate 127 byteLBracket ++ List.replicate 128 byteRBracket
  , List.replicate 127 byteLBracket ++ bytesOf "\"[[[{{{]]]}\"" ++ List.replicate 127 byteRBracket
  , [byteQuote] ++ List.replicate 200 byteLBracket ++ [byteQuote]
  , bytesOf "\"\\\"[\""
  , bytesOf "\"\\\\\"["
  , bytesOf "\"\\\\\"" ++ List.replicate 127 byteLBracket
  , bytesOf "\"\\\\\"" ++ List.replicate 128 byteLBracket
  , bytesOf "\"]\""
  , bytesOf "\"\\\"]"
  , bytesOf "\"\\\\\"]"
  , bytesOf "]"
  , bytesOf "}"
  , bytesOf "[]]"
  , bytesOf "{}}"
  , bytesOf "[1,2]]"
  , bytesOf "\"a\"]"
  , bytesOf "["
  , bytesOf "\""
  , bytesOf "[}"
  , bytesOf "\"\\"
  , encodeJsonString (List.replicate 150 byteLBracket ++ bytesOf "\"\\}]")
  , bytesOf "\"\\\"\"" ++ List.replicate 128 byteLBracket
  , bytesOf "\"a\\\"" ++ List.replicate 128 byteLBrace
  , bytesOf " \n\t " ++ List.replicate 128 byteLBrace
  , bytesOf "   ]"
  , [123, 0, 125]
  , [34, 92, 0, 34, 93]
  , List.replicate 127 byteLBrace ++ List.replicate 127 byteRBrace ++ List.replicate 128 byteLBracket
  ]

def stringParseVectors : List (List UInt8) :=
  [ bytesOf "\"hello\""
  , bytesOf "\"\""
  , bytesOf "\"a\\nb\\tc\\\"d\\\\e\\/f\""
  , bytesOf "\"\\u0041\""
  , bytesOf "\"\\uD83D\\uDE80\""
  , bytesOf "\"\\uD800\""
  , bytesOf "\"\\uD800\\u0041\""
  , bytesOf "\"\\x41\""
  , bytesOf "\"\\a\""
  , bytesOf "\"unterminated"
  , [34, 0x0a, 34]
  , [34, 0x00, 34]
  , [34, 92]
  , bytesOf "\"extra\"tail"
  , [34, 0x80, 34]
  , [34, 0xed, 0xa0, 0x80, 34]
  , bytesOf "  \"outer-ws\"  "
  ]

def nestingAlpha3 : List UInt8 := [byteQuote, byteBackslash, byteLBracket, byteRBracket, byteLBrace, 0x61]
def nestingAlpha4 : List UInt8 := [byteQuote, byteBackslash, byteLBracket, byteRBracket]

def nestingVectors : List (List UInt8) :=
  curatedNestingVectors ++
    (nestingAlpha3.map (fun a => [a])) ++
    enumLen2 nestingAlpha3 ++
    enumLen3 nestingAlpha3 ++
    enumLen4 nestingAlpha4

/-! ## 5. C3 Conformance Test Codegen -/

private def renderEscapeRow (bs : List UInt8) : String :=
  "\t{ .input_text = " ++ c3Bytes bs ++
  ", .expected_escaped = " ++ c3Bytes (appendEscapedJsonText [] bs) ++
  ", .expected_json_string = " ++ c3Bytes (appendJsonString [] bs) ++ " }"

private def renderNestingRow (bs : List UInt8) : String :=
  "\t{ .input_text = " ++ c3Bytes bs ++
  ", .expected_allowed = " ++ c3Bool (staysWithinNestingLaw bs) ++ " }"

private def renderStringParseRow (bs : List UInt8) : String :=
  match decodeJsonString bs with
  | some decoded =>
      "\t{ .input_text = " ++ c3Bytes bs ++
      ", .expected_decode_valid = true" ++
      ", .expected_decoded = " ++ c3Bytes decoded ++ " }"
  | none =>
      "\t{ .input_text = " ++ c3Bytes bs ++
      ", .expected_decode_valid = false" ++
      ", .expected_decoded = \"\" }"

private def renderC3ConformanceTest : String :=
  let escRows := String.intercalate ",\n" (escapeVectors.map renderEscapeRow)
  let nestRows := String.intercalate ",\n" (nestingVectors.map renderNestingRow)
  let strRows := String.intercalate ",\n" (stringParseVectors.map renderStringParseRow)
  let escLen := toString escapeVectors.length
  let nestLen := toString nestingVectors.length
  let strLen := toString stringParseVectors.length
  String.intercalate "\n"
    [ "module json_c3;"
    , ""
    , "import std::collections::object;"
    , ""
    , "struct LeanWriterTextEscapeVector"
    , "{"
    , "\tString input_text;"
    , "\tString expected_escaped;"
    , "\tString expected_json_string;"
    , "}"
    , ""
    , "struct LeanWriterTextNestingVector"
    , "{"
    , "\tString input_text;"
    , "\tbool expected_allowed;"
    , "}"
    , ""
    , "struct LeanWriterTextStringParseVector"
    , "{"
    , "\tString input_text;"
    , "\tbool expected_decode_valid;"
    , "\tString expected_decoded;"
    , "}"
    , ""
    , "const LeanWriterTextEscapeVector[" ++ escLen ++ "] LEAN_WRITERTEXT_ESCAPE_VECTORS = {"
    , escRows
    , "};"
    , ""
    , "const LeanWriterTextNestingVector[" ++ nestLen ++ "] LEAN_WRITERTEXT_NESTING_VECTORS = {"
    , nestRows
    , "};"
    , ""
    , "const LeanWriterTextStringParseVector[" ++ strLen ++ "] LEAN_WRITERTEXT_STRING_PARSE_VECTORS = {"
    , strRows
    , "};"
    , ""
    , "fn void lean_writertext_escape_conformance() @test"
    , "{"
    , "\t@pool()"
    , "\t{"
    , "\t\tDString escaped_out = dstring::temp();"
    , "\t\tDString quoted_out = dstring::temp();"
    , "\t\tforeach (vector_index, vector_item : LEAN_WRITERTEXT_ESCAPE_VECTORS)"
    , "\t\t{"
    , "\t\t\tescaped_out.clear();"
    , "\t\t\tappend_the_escaped_json_text(&escaped_out, vector_item.input_text);"
    , "\t\t\tassert(escaped_out.str_view() == vector_item.expected_escaped, \"escape vector %d mismatch\", vector_index);"
    , "\t\t\tquoted_out.clear();"
    , "\t\t\tappend_the_json_string(&quoted_out, vector_item.input_text);"
    , "\t\t\tassert(quoted_out.str_view() == vector_item.expected_json_string, \"json string vector %d mismatch\", vector_index);"
    , "\t\t}"
    , "\t};"
    , "}"
    , ""
    , "fn void lean_writertext_prefix_kept() @test"
    , "{"
    , "\t@pool()"
    , "\t{"
    , "\t\tDString out = dstring::temp();"
    , "\t\tout.append(\"prefix:\");"
    , "\t\tappend_the_json_string(&out, \"a\\\"b\\\\c\\nd\");"
    , "\t\tassert(out.str_view() == \"prefix:\\\"a\\\\\\\"b\\\\\\\\c\\\\nd\\\"\", \"prefix kept vector 0 mismatch\");"
    , "\t};"
    , "}"
    , ""
    , "fn void lean_writertext_roundtrip_conformance() @test"
    , "{"
    , "\t@pool()"
    , "\t{"
    , "\t\tDString quoted_out = dstring::temp();"
    , "\t\tforeach (vector_index, vector_item : LEAN_WRITERTEXT_ESCAPE_VECTORS)"
    , "\t\t{"
    , "\t\t\tquoted_out.clear();"
    , "\t\t\tappend_the_json_string(&quoted_out, vector_item.input_text);"
    , "\t\t\tString wire_text = quoted_out.str_view();"
    , "\t\t\tassert(stays_within_the_nesting_law(wire_text), \"encoded string nesting vector %d failed\", vector_index);"
    , "\t\t\tif (try parsed_node = parse_document(tmem, wire_text))"
    , "\t\t\t{"
    , "\t\t\t\tassert(parsed_node.is_string(), \"roundtrip vector %d did not parse as string\", vector_index);"
    , "\t\t\t\tassert(parsed_node.s == vector_item.input_text, \"roundtrip vector %d mismatch\", vector_index);"
    , "\t\t\t}"
    , "\t\t\telse"
    , "\t\t\t{"
    , "\t\t\t\tassert(false, \"parse_document failed on encoded vector %d\", vector_index);"
    , "\t\t\t}"
    , "\t\t}"
    , "\t};"
    , "}"
    , ""
    , "fn void lean_writertext_nesting_conformance() @test"
    , "{"
    , "\tforeach (vector_index, vector_item : LEAN_WRITERTEXT_NESTING_VECTORS)"
    , "\t{"
    , "\t\tbool actual = stays_within_the_nesting_law(vector_item.input_text);"
    , "\t\tassert(actual == vector_item.expected_allowed, \"nesting vector %d mismatch\", vector_index);"
    , "\t}"
    , "}"
    , ""
    , "fn void lean_writertext_decode_string_vs_parse_document_conformance() @test"
    , "{"
    , "\t@pool()"
    , "\t{"
    , "\t\tforeach (vector_index, vector_item : LEAN_WRITERTEXT_STRING_PARSE_VECTORS)"
    , "\t\t{"
    , "\t\t\tString trimmed = vector_item.input_text.trim(\" \\t\\r\\n\");"
    , "\t\t\tbool has_outer_ws = trimmed.len != vector_item.input_text.len;"
    , "\t\t\tif (try parsed_node = parse_document(tmem, vector_item.input_text))"
    , "\t\t\t{"
    , "\t\t\t\tassert(parsed_node.is_string(), \"string parse vector %d not a string\", vector_index);"
    , "\t\t\t\tif (!has_outer_ws)"
    , "\t\t\t\t{"
    , "\t\t\t\t\tassert(vector_item.expected_decode_valid, \"decodeJsonString unexpectedly rejected vector %d\", vector_index);"
    , "\t\t\t\t\tassert(parsed_node.s == vector_item.expected_decoded, \"string decode vector %d mismatch\", vector_index);"
    , "\t\t\t\t}"
    , "\t\t\t\telse"
    , "\t\t\t\t{"
    , "\t\t\t\t\tassert(!vector_item.expected_decode_valid, \"decodeJsonString does not strip outer ws vector %d\", vector_index);"
    , "\t\t\t\t}"
    , "\t\t\t}"
    , "\t\t\telse"
    , "\t\t\t{"
    , "\t\t\t\tassert(!vector_item.expected_decode_valid, \"parse_document unexpectedly rejected vector %d\", vector_index);"
    , "\t\t\t}"
    , "\t\t}"
    , "\t};"
    , "}"
    , ""
    ]

def generated : List (String × String) :=
  [("lean_writertext_conformance_test.c3", renderC3ConformanceTest)]

end JsonSpec.WriterText
