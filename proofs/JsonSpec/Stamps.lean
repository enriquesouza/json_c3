import JsonSpec.Emit

namespace JsonSpec.Stamps

open JsonSpec.Emit

-- ============================================================================
-- 1. Executable Model (byte-for-byte mirror of src/json_from.c3)
-- ============================================================================

def c3LongMax : Int := 9223372036854775807
def c3LongMin : Int := -9223372036854775808
def jsonMaximumYearDigitCount : Nat := 4

def usPerSec : Int := 1000000
def usPerMin : Int := 60000000
def usPerHour : Int := 3600000000
def usPerDay : Int := 86400000000

def isDigit (b : UInt8) : Bool := b.toNat >= 48 && b.toNat <= 57

def digitVal (b : UInt8) : Nat := b.toNat - 48

def isWhitespaceByte (b : UInt8) : Bool :=
  b.toNat == 9 || b.toNat == 10 || b.toNat == 11 || b.toNat == 12 || b.toNat == 13 || b.toNat == 32

def isBlankByte (b : UInt8) : Bool :=
  b.toNat == 32 || b.toNat == 9

def takeWhileDigits : List UInt8 → List UInt8 × List UInt8
  | [] => ([], [])
  | b :: bs =>
    if isDigit b then
      let (ds, rest) := takeWhileDigits bs
      (b :: ds, rest)
    else
      ([], b :: bs)

def takeAtMostDigits : Nat → List UInt8 → List UInt8 × List UInt8
  | 0, bs => ([], bs)
  | _ + 1, [] => ([], [])
  | n + 1, b :: bs =>
    if isDigit b then
      let (ds, rest) := takeAtMostDigits n bs
      (b :: ds, rest)
    else
      ([], b :: bs)

def parseDigitsNatAux (acc : Nat) : List UInt8 → Nat
  | [] => acc
  | b :: bs => parseDigitsNatAux (acc * 10 + digitVal b) bs

def parseDigitsNat (ds : List UInt8) : Nat :=
  parseDigitsNatAux 0 ds

def parseDigitsLongAux (acc : Int) : List UInt8 → Option Int
  | [] => some acc
  | b :: bs =>
    let mul := acc * 10
    if mul > c3LongMax then none
    else
      let next := mul + (digitVal b : Int)
      if next > c3LongMax then none
      else parseDigitsLongAux next bs

def parseDigitsLong (ds : List UInt8) : Option Int :=
  if ds.isEmpty then none else parseDigitsLongAux 0 ds

def readStampDigits (bs : List UInt8) : Option (Int × List UInt8) :=
  match takeWhileDigits bs with
  | (ds, rest) =>
    if ds.isEmpty then none
    else
      match parseDigitsLong ds with
      | none => none
      | some v => some (v, rest)

def readYearStampDigits (bs : List UInt8) : Option (Int × List UInt8) :=
  match takeWhileDigits bs with
  | (ds, rest) =>
    if ds.isEmpty then none
    else
      match parseDigitsLong ds with
      | none => none
      | some v =>
        if ds.length > jsonMaximumYearDigitCount then none
        else some (v, rest)

def readYearFieldAndSep (bs : List UInt8) : Option (Int × List UInt8) :=
  match readYearStampDigits bs with
  | none => none
  | some (y, rest) =>
    match rest with
    | 45 :: rest' => some (y, rest')
    | _ => none

def readFieldAndSep (sep : UInt8) (bs : List UInt8) : Option (Int × List UInt8) :=
  match readStampDigits bs with
  | none => none
  | some (v, rest) =>
    match rest with
    | b :: rest' => if b == sep then some (v, rest') else none
    | [] => none

def isLeapYear (yearValue : Int) : Bool :=
  (Int.tmod yearValue 4 == 0 && Int.tmod yearValue 100 != 0) || Int.tmod yearValue 400 == 0

def daysInMonth (yearValue monthValue : Int) : Int :=
  if monthValue == 1 then 31
  else if monthValue == 2 then (if isLeapYear yearValue then 29 else 28)
  else if monthValue == 3 then 31
  else if monthValue == 4 then 30
  else if monthValue == 5 then 31
  else if monthValue == 6 then 30
  else if monthValue == 7 then 31
  else if monthValue == 8 then 31
  else if monthValue == 9 then 30
  else if monthValue == 10 then 31
  else if monthValue == 11 then 30
  else if monthValue == 12 then 31
  else 0

def countDaysSinceEpoch (yearValue monthValue dayValue : Int) : Int :=
  let shiftedYear : Int := if monthValue <= 2 then yearValue - 1 else yearValue
  let blockNumerator : Int := if shiftedYear < 0 then shiftedYear - 399 else shiftedYear
  let fourHundredYearBlockCount : Int := Int.tdiv blockNumerator 400
  let yearInsideBlock : Int := shiftedYear - fourHundredYearBlockCount * 400
  let shiftedMonth : Int := if monthValue > 2 then monthValue - 3 else monthValue + 9
  let dayOfYear : Int := Int.tdiv (153 * shiftedMonth + 2) 5 + dayValue - 1
  let dayInsideBlock : Int :=
    yearInsideBlock * 365 + Int.tdiv yearInsideBlock 4 - Int.tdiv yearInsideBlock 100 + dayOfYear
  fourHundredYearBlockCount * 146097 + dayInsideBlock - 719468

def pow10Nat : Nat → Nat
  | 0 => 1
  | n + 1 => 10 * pow10Nat n

def scaleToMicros (val : Nat) (digitCount : Nat) : Nat :=
  if digitCount < 6 then val * pow10Nat (6 - digitCount) else val

def parseRfcTimePart (r3 : List UInt8) : Option (Bool × Int × Int × Int × List UInt8) :=
  match r3 with
  | b :: rest =>
    if b == 84 || b == 32 then
      match readStampDigits rest with
      | none => none
      | some (h, r3a) =>
        match r3a with
        | c :: rest2 =>
          if c == 58 then
            match readStampDigits rest2 with
            | none => none
            | some (m, r3b) =>
              match r3b with
              | d :: rest3 =>
                if d == 58 then
                  match readStampDigits rest3 with
                  | none => none
                  | some (s, r3c) => some (true, h, m, s, r3c)
                else some (true, h, m, 0, r3b)
              | [] => some (true, h, m, 0, [])
          else none
        | [] => none
    else some (false, 0, 0, 0, r3)
  | [] => some (false, 0, 0, 0, [])

def parseRfcFractionPart (hasTimePart : Bool) (r4 : List UInt8) : Option (Int × List UInt8) :=
  match r4 with
  | b :: rest =>
    if b == 46 then
      if !hasTimePart then none
      else
        match takeWhileDigits rest with
        | (fds, r4a) =>
          let used := fds.take 6
          if used.isEmpty then none
          else
            let val := parseDigitsNat used
            some ((scaleToMicros val used.length : Int), r4a)
    else some (0, r4)
  | [] => some (0, [])

def parseRfcZonePart (r5 : List UInt8) : Option (Int × List UInt8) :=
  match r5 with
  | [] => some (0, [])
  | b :: rest =>
    if b == 90 then some (0, rest)
    else if b == 43 || b == 45 then
      let isNeg := b == 45
      match readStampDigits rest with
      | none => none
      | some (oh, r5a) =>
        let minRes :=
          match r5a with
          | c :: r =>
            if c == 58 then readStampDigits r
            else if isDigit c then readStampDigits r5a
            else some (0, r5a)
          | [] => some (0, [])
        match minRes with
        | none => none
        | some (om, r5c) =>
          if oh > 23 || om > 59 then none
          else
            let off := oh * 3600 + om * 60
            some (if isNeg then -off else off, r5c)
    else some (0, r5)

def parseStampTextAsTime (bs : List UInt8) : Option Int :=
  if bs.isEmpty then none
  else
    match readYearFieldAndSep bs with
    | none => none
    | some (yearVal, r1) =>
      match readFieldAndSep 45 r1 with
      | none => none
      | some (monthVal, r2) =>
        match readStampDigits r2 with
        | none => none
        | some (dayVal, r3) =>
          match parseRfcTimePart r3 with
          | none => none
          | some (hasTimePart, hourVal, minVal, secVal, r4) =>
            match parseRfcFractionPart hasTimePart r4 with
            | none => none
            | some (fracUs, r5) =>
              match parseRfcZonePart r5 with
              | none => none
              | some (offsetSec, r6) =>
                if !r6.isEmpty then none
                else if monthVal < 1 || monthVal > 12 || dayVal < 1 || dayVal > daysInMonth yearVal monthVal then none
                else if hourVal > 23 || minVal > 59 || secVal > 60 then none
                else
                  let dayCount := countDaysSinceEpoch yearVal monthVal dayVal
                  some (dayCount * usPerDay + hourVal * usPerHour + minVal * usPerMin + (secVal - offsetSec) * usPerSec + fracUs)

def dropLeadingWs : List UInt8 → List UInt8
  | [] => []
  | b :: bs => if isWhitespaceByte b then dropLeadingWs bs else b :: bs

def trimCharset (bs : List UInt8) : List UInt8 :=
  (dropLeadingWs (dropLeadingWs bs).reverse).reverse

def stripSuffixZ (bs : List UInt8) : List UInt8 :=
  match bs.reverse with
  | 90 :: revRest => revRest.reverse
  | _ => bs

def skipDayFirstBlanks : List UInt8 → List UInt8
  | [] => []
  | b :: bs => if isBlankByte b then skipDayFirstBlanks bs else b :: bs

def readDayFirstNumber (maxDigits : Nat) (bs : List UInt8) : Option (Int × List UInt8) :=
  let bs1 := skipDayFirstBlanks bs
  if bs1.isEmpty || maxDigits == 0 then none
  else
    match takeAtMostDigits maxDigits bs1 with
    | (ds, rest) =>
      if ds.isEmpty then none
      else
        match parseDigitsLong ds with
        | none => none
        | some v => some (v, rest)

def readDayFirstSep (sep : UInt8) (bs : List UInt8) : Option (List UInt8) :=
  match bs with
  | b :: rest => if b == sep then some rest else none
  | [] => none

def checkDayFirstNumbers (dayVal monthVal yearVal hourVal minVal secVal : Int) : Bool :=
  if monthVal < 1 || monthVal > 12 then false
  else if hourVal > 23 || minVal > 59 || secVal > 60 then false
  else dayVal >= 1 && dayVal <= daysInMonth yearVal monthVal

def readDayFirstStampTime (bs : List UInt8) : Option Int :=
  if bs.isEmpty then none
  else
    let stamp := stripSuffixZ (trimCharset bs)
    match readDayFirstNumber 2 stamp with
    | none => none
    | some (dayVal, r1) =>
      match readDayFirstSep 47 r1 with
      | none => none
      | some r2 =>
        match readDayFirstNumber 2 r2 with
        | none => none
        | some (monthVal, r3) =>
          match readDayFirstSep 47 r3 with
          | none => none
          | some r4 =>
            match readDayFirstNumber 4 r4 with
            | none => none
            | some (yearVal, r5) =>
              let r6 := skipDayFirstBlanks r5
              if r6.length == r5.length then none
              else
                match readDayFirstNumber 2 r6 with
              | none => none
              | some (hourVal, r7) =>
                match readDayFirstSep 58 r7 with
                | none => none
                | some r8 =>
                  match readDayFirstNumber 2 r8 with
                  | none => none
                  | some (minVal, r9) =>
                    let r10 := skipDayFirstBlanks r9
                    if !r10.isEmpty || !checkDayFirstNumbers dayVal monthVal yearVal hourVal minVal 0 then none
                    else
                      let dayCount := countDaysSinceEpoch yearVal monthVal dayVal
                      some (dayCount * usPerDay + hourVal * usPerHour + minVal * usPerMin)

def splitOnByteAux (sep : UInt8) (curRev : List UInt8) : List UInt8 → List (List UInt8)
  | [] => [curRev.reverse]
  | b :: bs =>
    if b == sep then curRev.reverse :: splitOnByteAux sep [] bs
    else splitOnByteAux sep (b :: curRev) bs

def splitOnByte (sep : UInt8) (bs : List UInt8) : List (List UInt8) :=
  splitOnByteAux sep [] bs

def validClockPart (p : List UInt8) : Bool :=
  p.length >= 1 && p.length <= 2 && p.all isDigit

def readClockStampTime (bs : List UInt8) : Option Int :=
  if bs.isEmpty then none
  else
    let trimmed := trimCharset bs
    let parts := splitOnByte 58 trimmed
    match parts with
    | [p0, p1] =>
      if !validClockPart p0 || !validClockPart p1 then none
      else
        match parseDigitsLong p0, parseDigitsLong p1 with
        | some h, some m =>
          if h > 24 || m > 59 then none
          else if h == 24 && m != 0 then none
          else some (h * usPerHour + m * usPerMin)
        | _, _ => none
    | [p0, p1, p2] =>
      if !validClockPart p0 || !validClockPart p1 || !validClockPart p2 then none
      else
        match parseDigitsLong p0, parseDigitsLong p1, parseDigitsLong p2 with
        | some h, some m, some s =>
          if h > 24 || m > 59 || s > 59 then none
          else if h == 24 && (m != 0 || s != 0) then none
          else some (h * usPerHour + m * usPerMin + s * usPerSec)
        | _, _, _ => none
    | _ => none

def parseAcceptedStampTime (bs : List UInt8) : Option Int :=
  match readDayFirstStampTime bs with
  | some t => some t
  | none =>
    match parseStampTextAsTime bs with
    | some t => some t
    | none => readClockStampTime bs

-- ============================================================================
-- 2. Declarative Specifications (independent of model loops/cursors)
-- ============================================================================

def AllDigits (ds : List UInt8) : Prop :=
  ∀ b ∈ ds, isDigit b = true

def AllWs (bs : List UInt8) : Prop :=
  ∀ b ∈ bs, isWhitespaceByte b = true

def AllBlanks (bs : List UInt8) : Prop :=
  ∀ b ∈ bs, isBlankByte b = true

def NotStartsDigit (bs : List UInt8) : Prop :=
  match bs with
  | [] => True
  | b :: _ => isDigit b = false

def NotStartsWs (bs : List UInt8) : Prop :=
  match bs with
  | [] => True
  | b :: _ => isWhitespaceByte b = false

def NotEndsWs (bs : List UInt8) : Prop :=
  match bs.reverse with
  | [] => True
  | b :: _ => isWhitespaceByte b = false

def NotStartsBlank (bs : List UInt8) : Prop :=
  match bs with
  | [] => True
  | b :: _ => isBlankByte b = false

def DecimalVal : List UInt8 → Nat
  | [] => 0
  | b :: bs => digitVal b * pow10Nat bs.length + DecimalVal bs

def GreedyFieldSpec (bs : List UInt8) (v : Nat) (rest : List UInt8) : Prop :=
  ∃ ds, bs = ds ++ rest ∧ ds ≠ [] ∧ AllDigits ds ∧ NotStartsDigit rest ∧
    DecimalVal ds = v ∧ (DecimalVal ds : Int) ≤ c3LongMax

def ValidCalendarDate (y m d : Nat) : Prop :=
  1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ (d : Int) ≤ daysInMonth (y : Int) (m : Int)

def ValidClockTime (h m s : Nat) : Prop :=
  h ≤ 23 ∧ m ≤ 59 ∧ s ≤ 60

def ValidZoneOffset (oh om : Nat) : Prop :=
  oh ≤ 23 ∧ om ≤ 59

def rfcSemanticTime (y m d h min s fracUs : Nat) (offsetSec : Int) : Int :=
  countDaysSinceEpoch (y : Int) (m : Int) (d : Int) * usPerDay
    + (h : Int) * usPerHour
    + (min : Int) * usPerMin
    + ((s : Int) - offsetSec) * usPerSec
    + (fracUs : Int)

def RfcTimePartSpec (hasTime : Bool) (r3 : List UInt8) (h m s : Nat) (r4 : List UInt8) : Prop :=
  match r3 with
  | b :: rest =>
    if b == 84 || b == 32 then
      hasTime = true ∧
      ∃ r3a r3b,
        GreedyFieldSpec rest h (58 :: r3a) ∧
        GreedyFieldSpec r3a m r3b ∧
        (match r3b with
         | c :: rest3 => if c == 58 then GreedyFieldSpec rest3 s r4 else s = 0 ∧ r4 = r3b
         | [] => s = 0 ∧ r4 = [])
    else hasTime = false ∧ h = 0 ∧ m = 0 ∧ s = 0 ∧ r4 = r3
  | [] => hasTime = false ∧ h = 0 ∧ m = 0 ∧ s = 0 ∧ r4 = []

def RfcFracPartSpec (hasTime : Bool) (r4 : List UInt8) (fracUs : Nat) (r5 : List UInt8) : Prop :=
  match r4 with
  | b :: rest =>
    if b == 46 then
      hasTime = true ∧
      ∃ fds, rest = fds ++ r5 ∧ fds ≠ [] ∧ AllDigits fds ∧ NotStartsDigit r5 ∧
        fracUs = scaleToMicros (DecimalVal (fds.take 6)) (min fds.length 6)
    else fracUs = 0 ∧ r5 = r4
  | [] => fracUs = 0 ∧ r5 = []

def RfcZonePartSpec (r5 : List UInt8) (offsetSec : Int) : Prop :=
  match r5 with
  | [] => offsetSec = 0
  | b :: rest =>
    if b == 90 then rest = [] ∧ offsetSec = 0
    else if b == 43 || b == 45 then
      ∃ oh om r5a,
        GreedyFieldSpec rest oh r5a ∧
        (match r5a with
         | c :: r =>
           if c == 58 then GreedyFieldSpec r om []
           else if isDigit c then GreedyFieldSpec r5a om []
           else False
         | [] => om = 0) ∧
        ValidZoneOffset oh om ∧
        offsetSec = (if b == 45 then -((oh : Int) * 3600 + (om : Int) * 60)
                     else (oh : Int) * 3600 + (om : Int) * 60)
    else False

def RfcDeclarativeSpec (bs : List UInt8) (t : Int) : Prop :=
  bs ≠ [] ∧
  ∃ hasTime y m d h min s fracUs offsetSec r1 r2 r3 r4 r5,
    (∃ yDs, bs = yDs ++ 45 :: r1 ∧ yDs ≠ [] ∧ AllDigits yDs ∧ NotStartsDigit (45 :: r1) ∧
      yDs.length ≤ jsonMaximumYearDigitCount ∧ DecimalVal yDs = y) ∧
    GreedyFieldSpec r1 m (45 :: r2) ∧
    GreedyFieldSpec r2 d r3 ∧
    RfcTimePartSpec hasTime r3 h min s r4 ∧
    RfcFracPartSpec hasTime r4 fracUs r5 ∧
    RfcZonePartSpec r5 offsetSec ∧
    ValidCalendarDate y m d ∧
    ValidClockTime h min s ∧
    t = rfcSemanticTime y m d h min s fracUs offsetSec

structure StrictRfcFields where
  year : Nat
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  fracDigits : List UInt8
  offsetNeg : Bool
  offsetHour : Nat
  offsetMin : Nat
  hasExplicitZ : Bool

def twoDigitBytes (n : Nat) : List UInt8 :=
  [UInt8.ofNat (48 + n / 10), UInt8.ofNat (48 + n % 10)]

def fourDigitBytes (n : Nat) : List UInt8 :=
  [ UInt8.ofNat (48 + (n / 1000) % 10),
    UInt8.ofNat (48 + (n / 100) % 10),
    UInt8.ofNat (48 + (n / 10) % 10),
    UInt8.ofNat (48 + n % 10) ]

def StrictRfc3339 (bs : List UInt8) (f : StrictRfcFields) : Prop :=
  f.year ≤ 9999 ∧
  ValidCalendarDate f.year f.month f.day ∧
  ValidClockTime f.hour f.minute f.second ∧
  AllDigits f.fracDigits ∧
  ValidZoneOffset f.offsetHour f.offsetMin ∧
  let dateBytes := fourDigitBytes f.year ++ [45] ++ twoDigitBytes f.month ++ [45] ++ twoDigitBytes f.day
  let timeBytes := twoDigitBytes f.hour ++ [58] ++ twoDigitBytes f.minute ++ [58] ++ twoDigitBytes f.second
  let fracBytes := if f.fracDigits.isEmpty then [] else 46 :: f.fracDigits
  let zoneBytes :=
    if f.hasExplicitZ then [90]
    else (if f.offsetNeg then [45] else [43]) ++ twoDigitBytes f.offsetHour ++ [58] ++ twoDigitBytes f.offsetMin
  bs = dateBytes ++ [84] ++ timeBytes ++ fracBytes ++ zoneBytes

def strictRfcTime (f : StrictRfcFields) : Int :=
  let fracUs := scaleToMicros (DecimalVal (f.fracDigits.take 6)) (min f.fracDigits.length 6)
  let off := (f.offsetHour : Int) * 3600 + (f.offsetMin : Int) * 60
  let offSec := if f.hasExplicitZ then 0 else if f.offsetNeg then -off else off
  rfcSemanticTime f.year f.month f.day f.hour f.minute f.second fracUs offSec

def BoundedDigitsField (maxLen : Nat) (ds : List UInt8) (v : Nat) : Prop :=
  1 ≤ ds.length ∧ ds.length ≤ maxLen ∧ AllDigits ds ∧ DecimalVal ds = v

def DayFirstChunk (k : Nat) (bs : List UInt8) (v : Nat) (rest : List UInt8) : Prop :=
  ∃ bks ds, AllBlanks bks ∧ bs = bks ++ ds ++ rest ∧
    1 ≤ ds.length ∧ ds.length ≤ k ∧ AllDigits ds ∧ DecimalVal ds = v ∧
    (ds.length = k ∨ NotStartsDigit rest)

def NotEndsZ : List UInt8 → Prop
  | [] => True
  | xs => xs.reverse.head! ≠ 90

def DayFirstDeclarativeSpec (bs : List UInt8) (t : Int) : Prop :=
  bs ≠ [] ∧
  ∃ pre core post stamp zOpt bEnd d m y h min r1 r2 r3 r3' r4 r5,
    AllWs pre ∧ AllWs post ∧
    bs = pre ++ core ++ post ∧
    NotStartsWs core ∧ NotEndsWs core ∧
    (zOpt = [] ∨ zOpt = [90]) ∧
    core = stamp ++ zOpt ∧
    (zOpt = [] → NotEndsZ stamp) ∧
    DayFirstChunk 2 stamp d (47 :: r1) ∧
    DayFirstChunk 2 r1 m (47 :: r2) ∧
    DayFirstChunk 4 r2 y r3 ∧
    AllBlanks r3' ∧ r3' ≠ [] ∧ r3 = r3' ++ r4 ∧
    DayFirstChunk 2 r4 h (58 :: r5) ∧
    DayFirstChunk 2 r5 min bEnd ∧
    AllBlanks bEnd ∧
    ValidCalendarDate y m d ∧ h ≤ 23 ∧ min ≤ 59 ∧
    t = countDaysSinceEpoch (y : Int) (m : Int) (d : Int) * usPerDay
        + (h : Int) * usPerHour + (min : Int) * usPerMin

def ClockDeclarativeSpec (bs : List UInt8) (t : Int) : Prop :=
  bs ≠ [] ∧
  ∃ pre core post hDs mDs h m s,
    AllWs pre ∧ AllWs post ∧
    bs = pre ++ core ++ post ∧
    NotStartsWs core ∧ NotEndsWs core ∧
    BoundedDigitsField 2 hDs h ∧
    BoundedDigitsField 2 mDs m ∧
    ((core = hDs ++ [58] ++ mDs ∧ s = 0) ∨
     (∃ sDs, core = hDs ++ [58] ++ mDs ++ [58] ++ sDs ∧ BoundedDigitsField 2 sDs s)) ∧
    h ≤ 24 ∧ m ≤ 59 ∧ s ≤ 59 ∧ (h = 24 → m = 0 ∧ s = 0) ∧
    t = (h : Int) * usPerHour + (m : Int) * usPerMin + (s : Int) * usPerSec

def AcceptedDeclarativeSpec (bs : List UInt8) (t : Int) : Prop :=
  DayFirstDeclarativeSpec bs t ∨ RfcDeclarativeSpec bs t ∨ ClockDeclarativeSpec bs t

-- ============================================================================
-- 3. Theorems
-- ============================================================================

-- ---- Primitive & Arithmetic Lemmas ----

theorem digitVal_lt_ten {b : UInt8} (hb : isDigit b = true) : digitVal b < 10 := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hb
  simp only [digitVal]
  omega

theorem isDigit_ofNat {n : Nat} (_hn : n < 10) : isDigit (UInt8.ofNat (48 + n)) = true := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨
         n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem isDigit_48_add_ofNat {n : Nat} (_hn : n < 10) : isDigit (48 + UInt8.ofNat n) = true := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨
         n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem not_ws_48_add_ofNat {n : Nat} (hn : n < 10) : isWhitespaceByte (48 + UInt8.ofNat n) = false := by
  have hdig : isDigit (48 + UInt8.ofNat n) = true := isDigit_48_add_ofNat hn
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hdig
  simp only [isWhitespaceByte, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> omega

theorem ne_90_48_add_ofNat {n : Nat} (_hn : n < 10) : (48 + UInt8.ofNat n) ≠ 90 := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨
         n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem ne_90_ofNat {n : Nat} (_hn : n < 10) : UInt8.ofNat (48 + n) ≠ 90 := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨
         n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem digitVal_ofNat {n : Nat} (_hn : n < 10) : digitVal (UInt8.ofNat (48 + n)) = n := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨
         n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem isDigit_not_ws {b : UInt8} (hb : isDigit b = true) : isWhitespaceByte b = false := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hb
  simp only [isWhitespaceByte, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> omega

theorem isDigit_not_blank {b : UInt8} (hb : isDigit b = true) : isBlankByte b = false := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hb
  simp only [isBlankByte, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  constructor <;> omega

theorem isDigit_ne_colon {b : UInt8} (hb : isDigit b = true) : b ≠ 58 := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hb
  intro h; subst h; simp at hb

theorem isDigit_ne_slash {b : UInt8} (hb : isDigit b = true) : b ≠ 47 := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hb
  intro h; subst h; simp at hb

theorem isDigit_ne_dash {b : UInt8} (hb : isDigit b = true) : b ≠ 45 := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hb
  intro h; subst h; simp at hb

theorem pow10Nat_pos (n : Nat) : 0 < pow10Nat n := by
  induction n with
  | zero => simp [pow10Nat]
  | succ _ ih => simp [pow10Nat]; omega

theorem parseDigitsNatAux_eq : (acc : Nat) → (ds : List UInt8) →
    parseDigitsNatAux acc ds = acc * pow10Nat ds.length + DecimalVal ds
  | acc, [] => by
    have h1 : parseDigitsNatAux acc [] = acc := rfl
    have h2 : pow10Nat ([] : List UInt8).length = 1 := rfl
    have h3 : DecimalVal [] = 0 := rfl
    rw [h1, h2, h3]; omega
  | acc, b :: bs => by
    have h1 : parseDigitsNatAux acc (b :: bs) = parseDigitsNatAux (acc * 10 + digitVal b) bs := rfl
    have h2 : DecimalVal (b :: bs) = digitVal b * pow10Nat bs.length + DecimalVal bs := rfl
    have h3 : pow10Nat (b :: bs).length = 10 * pow10Nat bs.length := rfl
    rw [h1, h2, h3, parseDigitsNatAux_eq (acc * 10 + digitVal b) bs]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem parseDigitsNat_eq_decimalVal (ds : List UInt8) :
    parseDigitsNat ds = DecimalVal ds := by
  simp [parseDigitsNat, parseDigitsNatAux_eq]

theorem decimalVal_lt_pow10 (ds : List UInt8) (h : AllDigits ds) :
    DecimalVal ds < pow10Nat ds.length := by
  induction ds with
  | nil =>
    simp [DecimalVal, pow10Nat]
  | cons b bs ih =>
    have hb : isDigit b = true := h b (by simp)
    have hbs : AllDigits bs := fun x hx => h x (by simp [hx])
    have hd : digitVal b < 10 := digitVal_lt_ten hb
    have ih' := ih hbs
    simp only [DecimalVal, List.length_cons, pow10Nat]
    have h9 : digitVal b ≤ 9 := by omega
    have hmul := Nat.mul_le_mul_right (pow10Nat bs.length) h9
    omega

theorem decimalVal_twoDigitBytes {n : Nat} (hn : n < 100) :
    DecimalVal (twoDigitBytes n) = n := by
  simp only [twoDigitBytes, DecimalVal, List.length_cons, List.length_nil, pow10Nat]
  rw [digitVal_ofNat (by omega), digitVal_ofNat (by omega)]
  omega

theorem twoDigitBytes_allDigits {n : Nat} (hn : n < 100) :
    AllDigits (twoDigitBytes n) := by
  intro b hb
  simp only [twoDigitBytes, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact isDigit_ofNat (by omega)
  · exact isDigit_ofNat (by omega)

theorem decimalVal_fourDigitBytes {n : Nat} (hn : n ≤ 9999) :
    DecimalVal (fourDigitBytes n) = n := by
  simp only [fourDigitBytes, DecimalVal, List.length_cons, List.length_nil, pow10Nat]
  rw [digitVal_ofNat (by omega), digitVal_ofNat (by omega),
      digitVal_ofNat (by omega), digitVal_ofNat (by omega)]
  omega

theorem fourDigitBytes_allDigits {n : Nat} (_hn : n ≤ 9999) :
    AllDigits (fourDigitBytes n) := by
  intro b hb
  simp only [fourDigitBytes, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> exact isDigit_ofNat (by omega)

theorem decimalVal_inj_same_len {ds1 ds2 : List UInt8}
    (h1 : AllDigits ds1) (h2 : AllDigits ds2) (hlen : ds1.length = ds2.length)
    (heq : DecimalVal ds1 = DecimalVal ds2) : ds1 = ds2 := by
  induction ds1 generalizing ds2 with
  | nil =>
    cases ds2 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases ds2 with
    | nil => simp at hlen
    | cons b bs =>
      have ha : isDigit a = true := h1 a (by simp)
      have hb : isDigit b = true := h2 b (by simp)
      have has : AllDigits as := fun x hx => h1 x (by simp [hx])
      have hbs : AllDigits bs := fun x hx => h2 x (by simp [hx])
      have hlen' : as.length = bs.length := by simp at hlen; omega
      have hva := decimalVal_lt_pow10 as has
      have hvb := decimalVal_lt_pow10 bs hbs
      rw [hlen'] at hva
      simp only [DecimalVal, hlen'] at heq
      have hda := digitVal_lt_ten ha
      have hdb := digitVal_lt_ten hb
      have hd : digitVal a = digitVal b := by
        by_cases hlt1 : digitVal a < digitVal b
        · have hle : digitVal a + 1 ≤ digitVal b := by omega
          have hm := Nat.mul_le_mul_right (pow10Nat bs.length) hle
          rw [Nat.add_mul, Nat.one_mul] at hm
          omega
        · by_cases hlt2 : digitVal b < digitVal a
          · have hle : digitVal b + 1 ≤ digitVal a := by omega
            have hm := Nat.mul_le_mul_right (pow10Nat bs.length) hle
            rw [Nat.add_mul, Nat.one_mul] at hm
            omega
          · omega
      have hab : a = b := by
        simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at ha hb
        simp only [digitVal] at hd
        exact UInt8.toNat_inj.mp (by omega)
      subst hab
      have hval_as : DecimalVal as = DecimalVal bs := by omega
      rw [ih has hbs hlen' hval_as]

theorem parseDigitsNatAux_ge (acc : Nat) (ds : List UInt8) :
    acc ≤ parseDigitsNatAux acc ds := by
  rw [parseDigitsNatAux_eq]
  have hp := pow10Nat_pos ds.length
  have h1 := Nat.mul_le_mul_left acc hp
  omega

theorem parseDigitsLongAux_iff : (acc : Nat) → (ds : List UInt8) →
    (hacc : (acc : Int) ≤ c3LongMax) → (hdig : AllDigits ds) →
    parseDigitsLongAux (acc : Int) ds =
      if (parseDigitsNatAux acc ds : Int) ≤ c3LongMax
      then some (parseDigitsNatAux acc ds : Int)
      else none
  | acc, [], hacc, _ => by
    change some (acc : Int) = if (acc : Int) ≤ c3LongMax then some (acc : Int) else none
    rw [ite_eq_left_of_eq_true _ _ (eq_true hacc)]
  | acc, b :: bs, hacc, hdig => by
    have hbs : AllDigits bs := fun x hx => hdig x (by simp [hx])
    change (if (acc : Int) * 10 > c3LongMax then none
      else if (acc : Int) * 10 + (digitVal b : Int) > c3LongMax then none
      else parseDigitsLongAux ((acc : Int) * 10 + (digitVal b : Int)) bs) =
      if (parseDigitsNatAux (acc * 10 + digitVal b) bs : Int) ≤ c3LongMax
      then some (parseDigitsNatAux (acc * 10 + digitVal b) bs : Int)
      else none
    have hmul_eq : (acc : Int) * 10 = ((acc * 10 : Nat) : Int) := by
      simp [Int.natCast_mul]
    have hadd_eq : ((acc * 10 : Nat) : Int) + (digitVal b : Int) = ((acc * 10 + digitVal b : Nat) : Int) := by
      simp [Int.natCast_add]
    have hge := parseDigitsNatAux_ge (acc * 10 + digitVal b) bs
    by_cases h1 : (acc : Int) * 10 > c3LongMax
    · have hgt : ¬ ((parseDigitsNatAux (acc * 10 + digitVal b) bs : Int) ≤ c3LongMax) := by omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false hgt)]
    · by_cases h2 : (acc : Int) * 10 + (digitVal b : Int) > c3LongMax
      · have hgt : ¬ ((parseDigitsNatAux (acc * 10 + digitVal b) bs : Int) ≤ c3LongMax) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
          ite_eq_right_of_eq_false _ _ (eq_false hgt)]
      · have hnext : ((acc * 10 + digitVal b : Nat) : Int) ≤ c3LongMax := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
          hmul_eq, hadd_eq]
        exact parseDigitsLongAux_iff (acc * 10 + digitVal b) bs hnext hbs

theorem parseDigitsLong_iff (ds : List UInt8) (hdig : AllDigits ds) :
    parseDigitsLong ds =
      if !ds.isEmpty && decide ((DecimalVal ds : Int) ≤ c3LongMax)
      then some (DecimalVal ds : Int)
      else none := by
  cases hempty : ds.isEmpty with
  | true =>
    simp only [parseDigitsLong, hempty, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true]
  | false =>
    simp only [parseDigitsLong, hempty, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
    have h0 : ((0 : Nat) : Int) ≤ c3LongMax := by decide
    have h := parseDigitsLongAux_iff 0 ds h0 hdig
    have hnat : parseDigitsNatAux 0 ds = DecimalVal ds := by
      rw [parseDigitsNatAux_eq]; simp
    rw [hnat] at h
    have h0_eq : (0 : Int) = ((0 : Nat) : Int) := rfl
    rw [h0_eq, h]
    by_cases hle : (DecimalVal ds : Int) ≤ c3LongMax
    · simp only [hle, decide_true, ↓reduceIte]
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]

theorem scaleToMicros_lt_of_le6 (val n : Nat) (hn : n ≤ 6) (hval : val < pow10Nat n) :
    scaleToMicros val n < 1000000 := by
  simp only [scaleToMicros]
  by_cases h6 : n < 6
  · simp only [h6, ↓reduceIte]
    have hpow : pow10Nat n * pow10Nat (6 - n) = 1000000 := by
      have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h1 : val + 1 ≤ pow10Nat n := by omega
    have h2 := Nat.mul_le_mul_right (pow10Nat (6 - n)) h1
    rw [Nat.add_mul, Nat.one_mul, hpow] at h2
    have hpos := pow10Nat_pos (6 - n)
    omega
  · have hn6 : n = 6 := by omega
    subst hn6
    simp only [Nat.lt_irrefl, ↓reduceIte]
    have h106 : pow10Nat 6 = 1000000 := by decide
    omega

theorem scaleToMicros_inj6 {v1 v2 : Nat}
    (heq : scaleToMicros v1 6 = scaleToMicros v2 6) : v1 = v2 := by
  simp only [scaleToMicros, Nat.lt_irrefl, ↓reduceIte] at heq
  exact heq

theorem takeWhileDigits_spec (bs : List UInt8) :
    let (ds, rest) := takeWhileDigits bs
    bs = ds ++ rest ∧ AllDigits ds ∧ NotStartsDigit rest := by
  induction bs with
  | nil =>
    exact ⟨rfl, fun _ h => by simp at h, trivial⟩
  | cons b bs ih =>
    simp only [takeWhileDigits]
    cases hb : isDigit b with
    | true =>
      simp only [↓reduceIte]
      rcases ih with ⟨happ, hdig, hnot⟩
      refine ⟨?_, ?_, hnot⟩
      · rw [List.cons_append, ← happ]
      · intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx
        · exact hb
        · exact hdig x hx
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, fun _ h => by simp at h, hb⟩

theorem takeWhileDigits_unique {bs ds rest : List UInt8}
    (happ : bs = ds ++ rest) (hdig : AllDigits ds) (hnot : NotStartsDigit rest) :
    takeWhileDigits bs = (ds, rest) := by
  subst happ
  induction ds with
  | nil =>
    cases rest with
    | nil => rfl
    | cons c cs =>
      simp only [NotStartsDigit] at hnot
      simp only [List.nil_append, takeWhileDigits, hnot, Bool.false_eq_true, ↓reduceIte]
  | cons b ds' ih =>
    have hb : isDigit b = true := hdig b (by simp)
    have hds' : AllDigits ds' := fun x hx => hdig x (by simp [hx])
    simp only [List.cons_append, takeWhileDigits, hb, ↓reduceIte, ih hds']

theorem takeAtMostDigits_spec (k : Nat) (bs : List UInt8) :
    let (ds, rest) := takeAtMostDigits k bs
    bs = ds ++ rest ∧ ds.length ≤ k ∧ AllDigits ds ∧ (ds.length = k ∨ NotStartsDigit rest) := by
  induction k generalizing bs with
  | zero =>
    exact ⟨rfl, Nat.le_refl 0, fun _ h => by simp at h, Or.inl rfl⟩
  | succ k ih =>
    cases bs with
    | nil =>
      exact ⟨rfl, Nat.zero_le _, fun _ h => by simp at h, Or.inr trivial⟩
    | cons b bs =>
      simp only [takeAtMostDigits]
      cases hb : isDigit b with
      | true =>
        simp only [↓reduceIte]
        rcases ih bs with ⟨happ, hlen, hdig, hstop⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [List.cons_append, ← happ]
        · simp only [List.length_cons]; omega
        · intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact hb; exact hdig x hx
        · rcases hstop with hlen' | hnot
          · left; simp only [List.length_cons, hlen']
          · right; exact hnot
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, Nat.zero_le _, fun _ h => by simp at h, Or.inr hb⟩

theorem takeAtMostDigits_unique {k : Nat} {bs ds rest : List UInt8}
    (happ : bs = ds ++ rest) (hlen : ds.length ≤ k) (hdig : AllDigits ds)
    (hstop : ds.length = k ∨ NotStartsDigit rest) :
    takeAtMostDigits k bs = (ds, rest) := by
  subst happ
  induction k generalizing ds with
  | zero =>
    have : ds = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  | succ k ih =>
    cases ds with
    | nil =>
      rcases hstop with h0 | hnot
      · simp at h0
      · cases rest with
        | nil => rfl
        | cons c cs =>
          simp only [NotStartsDigit] at hnot
          simp only [List.nil_append, takeAtMostDigits, hnot, Bool.false_eq_true, ↓reduceIte]
    | cons b ds' =>
      have hb : isDigit b = true := hdig b (by simp)
      have hds' : AllDigits ds' := fun x hx => hdig x (by simp [hx])
      have hlen' : ds'.length ≤ k := by simp at hlen; omega
      have hstop' : ds'.length = k ∨ NotStartsDigit rest := by
        rcases hstop with heq | hnot
        · left; simp at heq; omega
        · right; exact hnot
      simp only [List.cons_append, takeAtMostDigits, hb, ↓reduceIte, ih hlen' hds' hstop']

theorem dropLeadingWs_spec (bs : List UInt8) :
    ∃ pre, AllWs pre ∧ bs = pre ++ dropLeadingWs bs ∧ NotStartsWs (dropLeadingWs bs) := by
  induction bs with
  | nil =>
    exact ⟨[], fun _ h => by simp at h, rfl, trivial⟩
  | cons b bs ih =>
    simp only [dropLeadingWs]
    cases hw : isWhitespaceByte b with
    | true =>
      simp only [↓reduceIte]
      rcases ih with ⟨pre, hws, happ, hnot⟩
      refine ⟨b :: pre, ?_, by rw [List.cons_append, ← happ], hnot⟩
      intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact hw; exact hws x hx
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨[], fun _ h => by simp at h, rfl, hw⟩

theorem dropLeadingWs_unique {bs pre rest : List UInt8}
    (hws : AllWs pre) (happ : bs = pre ++ rest) (hnot : NotStartsWs rest) :
    dropLeadingWs bs = rest := by
  subst happ
  induction pre with
  | nil =>
    cases rest with
    | nil => rfl
    | cons c cs =>
      simp only [NotStartsWs] at hnot
      simp only [List.nil_append, dropLeadingWs, hnot, Bool.false_eq_true, ↓reduceIte]
  | cons b ps ih =>
    have hb : isWhitespaceByte b = true := hws b (by simp)
    have hps : AllWs ps := fun x hx => hws x (by simp [hx])
    simp only [List.cons_append, dropLeadingWs, hb, ↓reduceIte, ih hps]

theorem dropLeadingWs_allWs {bs : List UInt8} (h : AllWs bs) : dropLeadingWs bs = [] := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb : isWhitespaceByte b = true := h b (by simp)
    have hbs : AllWs bs := fun x hx => h x (by simp [hx])
    simp only [dropLeadingWs, hb, ↓reduceIte, ih hbs]

theorem trimCharset_spec (bs : List UInt8) :
    ∃ pre post, AllWs pre ∧ AllWs post ∧ bs = pre ++ trimCharset bs ++ post ∧
      NotStartsWs (trimCharset bs) ∧ NotEndsWs (trimCharset bs) := by
  rcases dropLeadingWs_spec bs with ⟨pre, hpre, h1, hnotStart1⟩
  rcases dropLeadingWs_spec (dropLeadingWs bs).reverse with ⟨revPost, hrevPost, h2, hnotStart2⟩
  refine ⟨pre, revPost.reverse, hpre, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hrevPost x (List.mem_reverse.mp hx)
  · have h2' := congrArg List.reverse h2
    simp only [List.reverse_reverse, List.reverse_append] at h2'
    conv => lhs; rw [h1, h2']
    simp only [trimCharset, List.append_assoc]
  · simp only [trimCharset]
    cases hrem : dropLeadingWs bs with
    | nil => simp [dropLeadingWs, NotStartsWs]
    | cons c cs =>
      have hc : isWhitespaceByte c = false := by rw [hrem] at hnotStart1; exact hnotStart1
      have h2' := congrArg List.reverse h2
      simp only [List.reverse_reverse, List.reverse_append] at h2'
      rw [hrem] at h2'
      cases hmid : (dropLeadingWs (c :: cs).reverse).reverse with
      | nil => simp [NotStartsWs]
      | cons d ds =>
        rw [hmid] at h2'
        simp only [List.cons_append] at h2'
        cases h2'
        simpa [NotStartsWs] using hc
  · simp only [trimCharset, NotEndsWs, List.reverse_reverse]
    exact hnotStart2

theorem trimCharset_unique {bs pre core post : List UInt8}
    (hpre : AllWs pre) (hpost : AllWs post) (happ : bs = pre ++ core ++ post)
    (hstart : NotStartsWs core) (hend : NotEndsWs core) :
    trimCharset bs = core := by
  cases core with
  | nil =>
    simp only [List.append_nil] at happ
    have hall : AllWs bs := by
      rw [happ]; intro x hx; simp only [List.mem_append] at hx
      rcases hx with h | h; exact hpre x h; exact hpost x h
    simp only [trimCharset, dropLeadingWs_allWs hall, List.reverse_nil, dropLeadingWs]
  | cons c cs =>
    have hc : isWhitespaceByte c = false := hstart
    have h1 : dropLeadingWs bs = (c :: cs) ++ post := by
      apply dropLeadingWs_unique hpre
      · rw [happ, List.append_assoc]
      · simp [NotStartsWs, hc]
    have hpostRev : AllWs post.reverse := fun x hx => hpost x (List.mem_reverse.mp hx)
    have hendRev : NotStartsWs (c :: cs).reverse := hend
    have h2 : dropLeadingWs (dropLeadingWs bs).reverse = (c :: cs).reverse := by
      rw [h1, List.reverse_append]
      exact dropLeadingWs_unique hpostRev rfl hendRev
    simp only [trimCharset, h2, List.reverse_reverse]

theorem stripSuffixZ_spec (bs : List UInt8) :
    ∃ zOpt, (zOpt = [] ∨ zOpt = [90]) ∧
      bs = stripSuffixZ bs ++ zOpt ∧
      (zOpt = [] → NotEndsZ (stripSuffixZ bs)) := by
  simp only [stripSuffixZ]
  cases hrev : bs.reverse with
  | nil =>
    have hb : bs = [] := List.reverse_eq_nil_iff.mp hrev
    subst hb
    exact ⟨[], Or.inl rfl, rfl, fun _ => trivial⟩
  | cons b revRest =>
    by_cases hb90 : b == 90
    · have hb : b = 90 := beq_iff_eq.mp hb90
      subst hb
      refine ⟨[90], Or.inr rfl, ?_, fun h => by contradiction⟩
      have h1 := congrArg List.reverse hrev
      simpa using h1
    · simp only [Bool.not_eq_true, beq_eq_false_iff_ne] at hb90
      have hmatch : (match b :: revRest with | 90 :: revRest => revRest.reverse | _ => bs) = bs := by
        split
        · next h => cases h; contradiction
        · rfl
      rw [hmatch]
      refine ⟨[], Or.inl rfl, by simp, fun _ => ?_⟩
      cases hbs' : bs with
      | nil => trivial
      | cons c cs =>
        unfold NotEndsZ
        dsimp only
        rw [← hbs', hrev]
        exact hb90

theorem stripSuffixZ_unique {bs stamp zOpt : List UInt8}
    (hz : zOpt = [] ∨ zOpt = [90]) (happ : bs = stamp ++ zOpt)
    (hnot : zOpt = [] → NotEndsZ stamp) :
    stripSuffixZ bs = stamp := by
  subst happ
  rcases hz with rfl | rfl
  · simp only [List.append_nil, stripSuffixZ]
    have hnot' := hnot rfl
    cases hrev : stamp.reverse with
    | nil =>
      have hst : stamp = [] := List.reverse_eq_nil_iff.mp hrev
      subst hst; rfl
    | cons b bs =>
      split
      · next h =>
        cases h
        exfalso
        cases hst : stamp with
        | nil => rw [hst] at hrev; simp at hrev
        | cons c cs =>
          unfold NotEndsZ at hnot'
          rw [hst] at hnot' hrev
          dsimp only at hnot'
          rw [hrev] at hnot'
          exact hnot' rfl
      · rfl
  · simp [stripSuffixZ]

theorem skipDayFirstBlanks_spec (bs : List UInt8) :
    ∃ bks, AllBlanks bks ∧ bs = bks ++ skipDayFirstBlanks bs ∧ NotStartsBlank (skipDayFirstBlanks bs) := by
  induction bs with
  | nil =>
    exact ⟨[], fun _ h => by simp at h, rfl, trivial⟩
  | cons b bs ih =>
    simp only [skipDayFirstBlanks]
    cases hb : isBlankByte b with
    | true =>
      simp only [↓reduceIte]
      rcases ih with ⟨bks, hbks, happ, hnot⟩
      refine ⟨b :: bks, ?_, by rw [List.cons_append, ← happ], hnot⟩
      intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact hb; exact hbks x hx
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨[], fun _ h => by simp at h, rfl, hb⟩

theorem skipDayFirstBlanks_unique {bs bks rest : List UInt8}
    (hbks : AllBlanks bks) (happ : bs = bks ++ rest) (hnot : NotStartsBlank rest) :
    skipDayFirstBlanks bs = rest := by
  subst happ
  induction bks with
  | nil =>
    cases rest with
    | nil => rfl
    | cons c cs =>
      simp only [NotStartsBlank] at hnot
      simp only [List.nil_append, skipDayFirstBlanks, hnot, Bool.false_eq_true, ↓reduceIte]
  | cons b bs ih =>
    have hb : isBlankByte b = true := hbks b (by simp)
    have hbs : AllBlanks bs := fun x hx => hbks x (by simp [hx])
    simp only [List.cons_append, skipDayFirstBlanks, hb, ↓reduceIte, ih hbs]

-- ---- Split-on-byte Lemmas ----

def joinWith (sep : UInt8) : List (List UInt8) → List UInt8
  | [] => []
  | [p] => p
  | p :: ps => p ++ sep :: joinWith sep ps

theorem splitOnByteAux_mem_no_sep (sep : UInt8) (curRev bs : List UInt8)
    (hcur : ∀ x ∈ curRev, x ≠ sep) :
    ∀ p ∈ splitOnByteAux sep curRev bs, ∀ x ∈ p, x ≠ sep := by
  induction bs generalizing curRev with
  | nil =>
    intro p hp x hx
    simp only [splitOnByteAux, List.mem_singleton] at hp
    subst hp
    exact hcur x (List.mem_reverse.mp hx)
  | cons b bs ih =>
    simp only [splitOnByteAux]
    cases hb : b == sep with
    | true =>
      simp only [↓reduceIte, List.mem_cons]
      intro p hp x hx
      rcases hp with rfl | hp
      · exact hcur x (List.mem_reverse.mp hx)
      · exact ih [] (fun _ h => by simp at h) p hp x hx
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : b ≠ sep := beq_eq_false_iff_ne.mp hb
      apply ih (b :: curRev)
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hne
      · exact hcur y hy

theorem splitOnByteAux_ne_nil (sep : UInt8) (curRev bs : List UInt8) :
    splitOnByteAux sep curRev bs ≠ [] := by
  induction bs generalizing curRev with
  | nil => simp [splitOnByteAux]
  | cons b bs ih =>
    simp only [splitOnByteAux]
    split
    · simp
    · exact ih _

theorem splitOnByteAux_join (sep : UInt8) (curRev bs : List UInt8) :
    joinWith sep (splitOnByteAux sep curRev bs) = curRev.reverse ++ bs := by
  induction bs generalizing curRev with
  | nil =>
    simp [splitOnByteAux, joinWith]
  | cons b bs ih =>
    simp only [splitOnByteAux]
    cases hb : b == sep with
    | true =>
      have hbeq : b = sep := beq_iff_eq.mp hb
      subst b
      simp only [↓reduceIte]
      have hne : splitOnByteAux sep [] bs ≠ [] := splitOnByteAux_ne_nil sep [] bs
      have hjoin : joinWith sep (curRev.reverse :: splitOnByteAux sep [] bs) =
                   curRev.reverse ++ sep :: joinWith sep (splitOnByteAux sep [] bs) := by
        cases hsp : splitOnByteAux sep [] bs with
        | nil => exact False.elim (hne hsp)
        | cons _ _ => rfl
      rw [hjoin, ih []]
      simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (b :: curRev)]
      simp [List.append_assoc]

theorem splitOnByteAux_single (sep : UInt8) (curRev p : List UInt8)
    (hp : ∀ x ∈ p, x ≠ sep) :
    splitOnByteAux sep curRev p = [curRev.reverse ++ p] := by
  induction p generalizing curRev with
  | nil =>
    simp [splitOnByteAux]
  | cons b ps ih =>
    have hb : b ≠ sep := hp b (by simp)
    have hps : ∀ x ∈ ps, x ≠ sep := fun x hx => hp x (by simp [hx])
    have hbf : (b == sep) = false := beq_false_of_ne hb
    simp only [splitOnByteAux, hbf, Bool.false_eq_true, ↓reduceIte]
    rw [ih (b :: curRev) hps]
    simp [List.append_assoc]

theorem splitOnByteAux_append_sep (sep : UInt8) (curRev p rest : List UInt8)
    (hp : ∀ x ∈ p, x ≠ sep) :
    splitOnByteAux sep curRev (p ++ sep :: rest) =
      (curRev.reverse ++ p) :: splitOnByteAux sep [] rest := by
  induction p generalizing curRev with
  | nil =>
    simp [splitOnByteAux]
  | cons b ps ih =>
    have hb : b ≠ sep := hp b (by simp)
    have hps : ∀ x ∈ ps, x ≠ sep := fun x hx => hp x (by simp [hx])
    have hbf : (b == sep) = false := beq_false_of_ne hb
    simp only [List.cons_append, splitOnByteAux, hbf, Bool.false_eq_true, ↓reduceIte]
    rw [ih (b :: curRev) hps]
    simp [List.append_assoc]

theorem splitOnByte_two_iff (sep : UInt8) (bs p0 p1 : List UInt8) :
    splitOnByte sep bs = [p0, p1] ↔
      (∀ x ∈ p0, x ≠ sep) ∧ (∀ x ∈ p1, x ≠ sep) ∧ bs = p0 ++ [sep] ++ p1 := by
  constructor
  · intro h
    have hmem := splitOnByteAux_mem_no_sep sep [] bs (fun _ hx => by simp at hx)
    have hjoin := splitOnByteAux_join sep [] bs
    simp only [splitOnByte] at h
    rw [h] at hmem hjoin
    refine ⟨hmem p0 (by simp), hmem p1 (by simp), ?_⟩
    simp only [joinWith, List.reverse_nil, List.nil_append] at hjoin
    simpa [List.append_assoc] using hjoin.symm
  · rintro ⟨hp0, hp1, happ⟩
    subst happ
    simp only [splitOnByte]
    rw [show p0 ++ [sep] ++ p1 = p0 ++ sep :: p1 by simp [List.append_assoc]]
    rw [splitOnByteAux_append_sep sep [] p0 p1 hp0]
    rw [splitOnByteAux_single sep [] p1 hp1]
    simp

theorem splitOnByte_three_iff (sep : UInt8) (bs p0 p1 p2 : List UInt8) :
    splitOnByte sep bs = [p0, p1, p2] ↔
      (∀ x ∈ p0, x ≠ sep) ∧ (∀ x ∈ p1, x ≠ sep) ∧ (∀ x ∈ p2, x ≠ sep) ∧
        bs = p0 ++ [sep] ++ p1 ++ [sep] ++ p2 := by
  constructor
  · intro h
    have hmem := splitOnByteAux_mem_no_sep sep [] bs (fun _ hx => by simp at hx)
    have hjoin := splitOnByteAux_join sep [] bs
    simp only [splitOnByte] at h
    rw [h] at hmem hjoin
    refine ⟨hmem p0 (by simp), hmem p1 (by simp), hmem p2 (by simp), ?_⟩
    simp only [joinWith, List.reverse_nil, List.nil_append] at hjoin
    simpa [List.append_assoc] using hjoin.symm
  · rintro ⟨hp0, hp1, hp2, happ⟩
    subst happ
    simp only [splitOnByte]
    rw [show p0 ++ [sep] ++ p1 ++ [sep] ++ p2 = p0 ++ sep :: (p1 ++ sep :: p2) by simp [List.append_assoc]]
    rw [splitOnByteAux_append_sep sep [] p0 (p1 ++ sep :: p2) hp0]
    rw [splitOnByteAux_append_sep sep [] p1 p2 hp1]
    rw [splitOnByteAux_single sep [] p2 hp2]
    simp

-- ---- Calendar Arithmetic, Bounds, and Injectivity ----

theorem daysInMonth_bounds (y m : Int) (hm1 : 1 ≤ m) (hm2 : m ≤ 12) :
    28 ≤ daysInMonth y m ∧ daysInMonth y m ≤ 31 := by
  have hm2_eq : daysInMonth y 2 = (if isLeapYear y then 29 else 28) := by simp [daysInMonth]
  have hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
            m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show daysInMonth y 1 = 31 by simp [daysInMonth]]; omega
  · rw [hm2_eq]; split <;> omega
  · rw [show daysInMonth y 3 = 31 by simp [daysInMonth]]; omega
  · rw [show daysInMonth y 4 = 30 by simp [daysInMonth]]; omega
  · rw [show daysInMonth y 5 = 31 by simp [daysInMonth]]; omega
  · rw [show daysInMonth y 6 = 30 by simp [daysInMonth]]; omega
  · rw [show daysInMonth y 7 = 31 by simp [daysInMonth]]; omega
  · rw [show daysInMonth y 8 = 31 by simp [daysInMonth]]; omega
  · rw [show daysInMonth y 9 = 30 by simp [daysInMonth]]; omega
  · rw [show daysInMonth y 10 = 31 by simp [daysInMonth]]; omega
  · rw [show daysInMonth y 11 = 30 by simp [daysInMonth]]; omega
  · rw [show daysInMonth y 12 = 31 by simp [daysInMonth]]; omega

def isLeapNat (y : Nat) : Bool :=
  (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

theorem int_tdiv_nat (a b : Nat) : Int.tdiv (a : Int) (b : Int) = ((a / b : Nat) : Int) := rfl
theorem int_tmod_nat (a b : Nat) : Int.tmod (a : Int) (b : Int) = ((a % b : Nat) : Int) := rfl

theorem nat_beq_zero (n : Nat) : ((n : Int) == 0) = (n == 0) := by cases n <;> rfl
theorem nat_bne_zero (n : Nat) : ((n : Int) != 0) = (n != 0) := by cases n <;> rfl

theorem isLeapYear_ofNat (y : Nat) : isLeapYear (y : Int) = isLeapNat y := by
  have h4 : (4 : Int) = ((4 : Nat) : Int) := rfl
  have h100 : (100 : Int) = ((100 : Nat) : Int) := rfl
  have h400 : (400 : Int) = ((400 : Nat) : Int) := rfl
  simp only [isLeapYear, isLeapNat]
  rw [h4, h100, h400]
  simp only [int_tmod_nat, nat_beq_zero, nat_bne_zero]

theorem isLeapNat_add_400 (y : Nat) : isLeapNat (y + 400) = isLeapNat y := by
  simp only [isLeapNat]
  have h4 : (y + 400) % 4 = y % 4 := by omega
  have h100 : (y + 400) % 100 = y % 100 := by omega
  have h400 : (y + 400) % 400 = y % 400 := by omega
  simp [h4, h100, h400]

def daysSinceMinus400 (y m d : Nat) : Nat :=
  let sy400 := if m ≤ 2 then y + 399 else y + 400
  let block400 := sy400 / 400
  let yib := sy400 % 400
  let sm := if m > 2 then m - 3 else m + 9
  let doy := (153 * sm + 2) / 5 + d - 1
  let dib := yib * 365 + yib / 4 - yib / 100 + doy
  block400 * 146097 + dib

theorem countDaysSinceEpoch_eq_daysSinceMinus400 (y m d : Nat) (hm1 : 1 ≤ m) (hd1 : 1 ≤ d) :
    countDaysSinceEpoch (y : Int) (m : Int) (d : Int) =
      (daysSinceMinus400 y m d : Int) - 865565 := by
  simp only [countDaysSinceEpoch, daysSinceMinus400]
  by_cases hm2 : m ≤ 2
  · have hm_int : (m : Int) ≤ 2 := by omega
    have hm_gt : ¬ ((m : Int) > 2) := by omega
    have hm_not_gt : ¬ (m > 2) := by omega
    simp only [hm2, hm_int, hm_gt, hm_not_gt, ↓reduceIte]
    by_cases hy0 : y = 0
    · subst hy0
      have hsub : ((0 : Nat) : Int) - 1 = -1 := by decide
      have hlt : (-1 : Int) < 0 := by decide
      have htdiv_blk : Int.tdiv (-1 - 399 : Int) 400 = -1 := by decide
      have h_m : (m : Int) + 9 = ((m + 9 : Nat) : Int) := by omega
      have h_153 : (153 : Int) * ((m + 9 : Nat) : Int) + 2 = ((153 * (m + 9) + 2 : Nat) : Int) := by
        show ((153 : Nat) : Int) * ((m + 9 : Nat) : Int) + ((2 : Nat) : Int) = ((153 * (m + 9) + 2 : Nat) : Int)
        rw [← Int.natCast_mul, ← Int.natCast_add]
      have htdiv_5 : Int.tdiv (153 * ((m + 9 : Nat) : Int) + 2) 5 = (((153 * (m + 9) + 2) / 5 : Nat) : Int) := by
        rw [h_153]; exact int_tdiv_nat _ 5
      have h_yib : (-1 : Int) - (-1) * 400 = 399 := by decide
      have htdiv_4 : Int.tdiv 399 4 = 99 := by decide
      have htdiv_100 : Int.tdiv 399 100 = 3 := by decide
      simp only [hsub, hlt, ↓reduceIte, htdiv_blk, h_yib, htdiv_4, htdiv_100, h_m, htdiv_5]
      have hnat_div : (0 + 399) / 400 = 0 := by decide
      have hnat_mod : (0 + 399) % 400 = 399 := by decide
      have hnat_399_4 : 399 / 4 = 99 := by decide
      have hnat_399_100 : 399 / 100 = 3 := by decide
      simp only [hnat_div, hnat_mod, hnat_399_4, hnat_399_100]
      have hdoy_ge : 1 ≤ (153 * (m + 9) + 2) / 5 + d := by omega
      have hcast : ((0 * 146097 + (399 * 365 + 99 - 3 + ((153 * (m + 9) + 2) / 5 + d - 1)) : Nat) : Int) =
          145731 + (((153 * (m + 9) + 2) / 5 : Nat) : Int) + (d : Int) - 1 := by omega
      rw [hcast]
      omega
    · have hy_pos : 1 ≤ y := by omega
      have hsy_eq : (y : Int) - 1 = ((y - 1 : Nat) : Int) := by omega
      have hsy_nonneg : ¬ (((y - 1 : Nat) : Int) < 0) := by omega
      have hsy400_div : (y + 399) / 400 = (y - 1) / 400 + 1 := by omega
      have hsy400_mod : (y + 399) % 400 = (y - 1) % 400 := by omega
      have htdiv_blk : Int.tdiv ((y - 1 : Nat) : Int) 400 = (((y - 1) / 400 : Nat) : Int) :=
        int_tdiv_nat _ 400
      have hyib_eq : ((y - 1 : Nat) : Int) - (((y - 1) / 400 : Nat) : Int) * 400 = (((y - 1) % 400 : Nat) : Int) := by
        have : (y - 1) = ((y - 1) / 400) * 400 + (y - 1) % 400 := (Nat.div_add_mod' (y - 1) 400).symm
        omega
      have htdiv_4 : Int.tdiv (((y - 1) % 400 : Nat) : Int) 4 = ((((y - 1) % 400) / 4 : Nat) : Int) :=
        int_tdiv_nat _ 4
      have htdiv_100 : Int.tdiv (((y - 1) % 400 : Nat) : Int) 100 = ((((y - 1) % 400) / 100 : Nat) : Int) :=
        int_tdiv_nat _ 100
      have h_m : (m : Int) + 9 = ((m + 9 : Nat) : Int) := by omega
      have h_153 : (153 : Int) * ((m + 9 : Nat) : Int) + 2 = ((153 * (m + 9) + 2 : Nat) : Int) := by
        show ((153 : Nat) : Int) * ((m + 9 : Nat) : Int) + ((2 : Nat) : Int) = ((153 * (m + 9) + 2 : Nat) : Int)
        rw [← Int.natCast_mul, ← Int.natCast_add]
      have htdiv_5 : Int.tdiv (153 * ((m + 9 : Nat) : Int) + 2) 5 = (((153 * (m + 9) + 2) / 5 : Nat) : Int) := by
        rw [h_153]; exact int_tdiv_nat _ 5
      simp only [hsy_eq, hsy_nonneg, ↓reduceIte, htdiv_blk, hyib_eq, htdiv_4, htdiv_100, h_m, htdiv_5,
        hsy400_div, hsy400_mod]
      have hmod_ge : ((y - 1) % 400) / 100 ≤ ((y - 1) % 400) * 365 + ((y - 1) % 400) / 4 := by omega
      have hdoy_ge : 1 ≤ (153 * (m + 9) + 2) / 5 + d := by omega
      have hcast : ((((y - 1) / 400 + 1) * 146097 + (((y - 1) % 400) * 365 + ((y - 1) % 400) / 4 -
          ((y - 1) % 400) / 100 + ((153 * (m + 9) + 2) / 5 + d - 1)) : Nat) : Int) =
          ((((y - 1) / 400 : Nat) : Int) + 1) * 146097 + ((((y - 1) % 400 : Nat) : Int) * 365 +
          ((((y - 1) % 400) / 4 : Nat) : Int) - ((((y - 1) % 400) / 100 : Nat) : Int) +
          ((((153 * (m + 9) + 2) / 5 : Nat) : Int) + (d : Int) - 1)) := by
        simp only [Int.natCast_add, Int.natCast_mul]
        omega
      rw [hcast]
      omega
  · have hm_not_le : ¬ ((m : Int) ≤ 2) := by omega
    have hm_gt : (m : Int) > 2 := by omega
    have hm_nat_gt : m > 2 := by omega
    simp only [hm2, hm_not_le, hm_gt, hm_nat_gt, ↓reduceIte]
    have hsy_nonneg : ¬ ((y : Int) < 0) := by omega
    have hsy400_div : (y + 400) / 400 = y / 400 + 1 := by omega
    have hsy400_mod : (y + 400) % 400 = y % 400 := by omega
    have htdiv_blk : Int.tdiv (y : Int) 400 = ((y / 400 : Nat) : Int) := int_tdiv_nat _ 400
    have hyib_eq : (y : Int) - ((y / 400 : Nat) : Int) * 400 = ((y % 400 : Nat) : Int) := by
      have : y = (y / 400) * 400 + y % 400 := (Nat.div_add_mod' y 400).symm
      omega
    have htdiv_4 : Int.tdiv ((y % 400 : Nat) : Int) 4 = (((y % 400) / 4 : Nat) : Int) := int_tdiv_nat _ 4
    have htdiv_100 : Int.tdiv ((y % 400 : Nat) : Int) 100 = (((y % 400) / 100 : Nat) : Int) := int_tdiv_nat _ 100
    have h_m : (m : Int) - 3 = ((m - 3 : Nat) : Int) := by omega
    have h_153 : (153 : Int) * ((m - 3 : Nat) : Int) + 2 = ((153 * (m - 3) + 2 : Nat) : Int) := by
      show ((153 : Nat) : Int) * ((m - 3 : Nat) : Int) + ((2 : Nat) : Int) = ((153 * (m - 3) + 2 : Nat) : Int)
      rw [← Int.natCast_mul, ← Int.natCast_add]
    have htdiv_5 : Int.tdiv (153 * ((m - 3 : Nat) : Int) + 2) 5 = (((153 * (m - 3) + 2) / 5 : Nat) : Int) := by
      rw [h_153]; exact int_tdiv_nat _ 5
    simp only [hsy_nonneg, ↓reduceIte, htdiv_blk, hyib_eq, htdiv_4, htdiv_100, h_m, htdiv_5,
      hsy400_div, hsy400_mod]
    have hmod_ge : (y % 400) / 100 ≤ (y % 400) * 365 + (y % 400) / 4 := by omega
    have hdoy_ge : 1 ≤ (153 * (m - 3) + 2) / 5 + d := by omega
    have hcast : (((y / 400 + 1) * 146097 + ((y % 400) * 365 + (y % 400) / 4 -
        (y % 400) / 100 + ((153 * (m - 3) + 2) / 5 + d - 1)) : Nat) : Int) =
        (((y / 400 : Nat) : Int) + 1) * 146097 + (((y % 400 : Nat) : Int) * 365 +
        (((y % 400) / 4 : Nat) : Int) - (((y % 400) / 100 : Nat) : Int) +
        ((((153 * (m - 3) + 2) / 5 : Nat) : Int) + (d : Int) - 1)) := by
      simp only [Int.natCast_add, Int.natCast_mul]
      omega
    rw [hcast]
    omega

theorem daysSinceMinus400_bounds (y m d : Nat) (hy : y ≤ 9999) (hm1 : 1 ≤ m) (hm2 : m ≤ 12)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 31) :
    146037 ≤ daysSinceMinus400 y m d ∧ daysSinceMinus400 y m d ≤ 3798523 := by
  simp only [daysSinceMinus400]
  let sy400 := if m ≤ 2 then y + 399 else y + 400
  have hsy_lo : 399 ≤ sy400 := by simp only [sy400]; split <;> omega
  have hsy_hi : sy400 ≤ 10399 := by simp only [sy400]; split <;> omega
  let sm := if m > 2 then m - 3 else m + 9
  have hsm_hi : sm ≤ 11 := by simp only [sm]; split <;> omega
  have hdoy_hi : (153 * sm + 2) / 5 + d - 1 ≤ 367 := by omega
  have hlo : 146037 ≤ (sy400 / 400) * 146097 + ((sy400 % 400) * 365 + (sy400 % 400) / 4 - (sy400 % 400) / 100 + ((153 * sm + 2) / 5 + d - 1)) := by
    by_cases hblk0 : sy400 / 400 = 0
    · have hyib_eq : sy400 % 400 = 399 := by omega
      have hsm_ge10 : sm ≥ 10 := by
        simp only [sy400, sm] at *
        split at hblk0 <;> split <;> omega
      rw [hblk0, hyib_eq]
      omega
    · have hblk_ge1 : sy400 / 400 ≥ 1 := by omega
      omega
  have hblk_le : sy400 / 400 ≤ 25 := by omega
  have hyib_le : sy400 % 400 ≤ 399 := by omega
  have hyib_base : (sy400 % 400) * 365 + (sy400 % 400) / 4 - (sy400 % 400) / 100 ≤ 145731 := by
    have h4 : (sy400 % 400) / 4 ≤ 99 := by omega
    by_cases h399 : sy400 % 400 = 399
    · rw [h399]; decide
    · have : sy400 % 400 ≤ 398 := by omega
      have : (sy400 % 400) / 4 ≤ 99 := by omega
      omega
  have hhi : (sy400 / 400) * 146097 + ((sy400 % 400) * 365 + (sy400 % 400) / 4 - (sy400 % 400) / 100 + ((153 * sm + 2) / 5 + d - 1)) ≤ 3798523 := by
    omega
  exact ⟨hlo, hhi⟩

theorem countDaysSinceEpoch_bounds (y m d : Nat) (hy : y ≤ 9999) (hm1 : 1 ≤ m) (hm2 : m ≤ 12)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 31) :
    -719528 ≤ countDaysSinceEpoch (y : Int) (m : Int) (d : Int) ∧
    countDaysSinceEpoch (y : Int) (m : Int) (d : Int) ≤ 2932958 := by
  rw [countDaysSinceEpoch_eq_daysSinceMinus400 y m d hm1 hd1]
  have hb := daysSinceMinus400_bounds y m d hy hm1 hm2 hd1 hd2
  omega

theorem rfcSemanticTime_bounds (y m d h min s fracUs : Nat) (offsetSec : Int)
    (hy : y ≤ 9999) (hm1 : 1 ≤ m) (hm2 : m ≤ 12) (hd1 : 1 ≤ d) (hd2 : d ≤ 31)
    (hh : h ≤ 23) (hmin : min ≤ 59) (hs : s ≤ 60) (hfrac : fracUs < 1000000)
    (hoff1 : -86340 ≤ offsetSec) (hoff2 : offsetSec ≤ 86340) :
    c3LongMin ≤ rfcSemanticTime y m d h min s fracUs offsetSec ∧
    rfcSemanticTime y m d h min s fracUs offsetSec ≤ c3LongMax := by
  simp only [rfcSemanticTime, usPerDay, usPerHour, usPerMin, usPerSec, c3LongMin, c3LongMax]
  have hc := countDaysSinceEpoch_bounds y m d hy hm1 hm2 hd1 hd2
  have hday_lo := Int.mul_le_mul_of_nonneg_right hc.1 (by decide : (0 : Int) ≤ 86400000000)
  have hday_hi := Int.mul_le_mul_of_nonneg_right hc.2 (by decide : (0 : Int) ≤ 86400000000)
  have hh_hi := Int.mul_le_mul_of_nonneg_right (by omega : (h : Int) ≤ 23) (by decide : (0 : Int) ≤ 3600000000)
  have hmin_hi := Int.mul_le_mul_of_nonneg_right (by omega : (min : Int) ≤ 59) (by decide : (0 : Int) ≤ 60000000)
  have hsec_lo := Int.mul_le_mul_of_nonneg_right (by omega : (-86340 : Int) ≤ (s : Int) - offsetSec) (by decide : (0 : Int) ≤ 1000000)
  have hsec_hi := Int.mul_le_mul_of_nonneg_right (by omega : (s : Int) - offsetSec ≤ 86400) (by decide : (0 : Int) ≤ 1000000)
  have hh_lo : (0 : Int) ≤ (h : Int) * 3600000000 := Int.mul_nonneg (by omega) (by decide)
  have hmin_lo : (0 : Int) ≤ (min : Int) * 60000000 := Int.mul_nonneg (by omega) (by decide)
  omega

theorem rfcSemanticTime_tight_bounds (y m d h min s fracUs : Nat) (offsetSec : Int)
    (hy : y ≤ 9999) (hm1 : 1 ≤ m) (hm2 : m ≤ 12) (hd1 : 1 ≤ d) (hd2 : d ≤ 31)
    (hh : h ≤ 23) (hmin : min ≤ 59) (hs : s ≤ 60) (hfrac : fracUs < 1000000)
    (hoff1 : -86340 ≤ offsetSec) (hoff2 : offsetSec ≤ 86340) :
    -62167305600000000 ≤ rfcSemanticTime y m d h min s fracUs offsetSec ∧
    rfcSemanticTime y m d h min s fracUs offsetSec ≤ 253408348740000000 := by
  simp only [rfcSemanticTime, usPerDay, usPerHour, usPerMin, usPerSec]
  have hc := countDaysSinceEpoch_bounds y m d hy hm1 hm2 hd1 hd2
  have hday_lo := Int.mul_le_mul_of_nonneg_right hc.1 (by decide : (0 : Int) ≤ 86400000000)
  have hday_hi := Int.mul_le_mul_of_nonneg_right hc.2 (by decide : (0 : Int) ≤ 86400000000)
  have hh_hi := Int.mul_le_mul_of_nonneg_right (by omega : (h : Int) ≤ 23) (by decide : (0 : Int) ≤ 3600000000)
  have hmin_hi := Int.mul_le_mul_of_nonneg_right (by omega : (min : Int) ≤ 59) (by decide : (0 : Int) ≤ 60000000)
  have hsec_lo := Int.mul_le_mul_of_nonneg_right (by omega : (-86340 : Int) ≤ (s : Int) - offsetSec) (by decide : (0 : Int) ≤ 1000000)
  have hsec_hi := Int.mul_le_mul_of_nonneg_right (by omega : (s : Int) - offsetSec ≤ 86400) (by decide : (0 : Int) ≤ 1000000)
  have hh_lo : (0 : Int) ≤ (h : Int) * 3600000000 := Int.mul_nonneg (by omega) (by decide)
  have hmin_lo : (0 : Int) ≤ (min : Int) * 60000000 := Int.mul_nonneg (by omega) (by decide)
  omega

def validShiftedDayMax (yib sm : Nat) : Nat :=
  if sm == 11 then (if isLeapNat (yib + 1) then 29 else 28)
  else if sm == 1 || sm == 3 || sm == 6 || sm == 8 then 30
  else 31

def shiftedMonthStart (sm : Nat) : Nat := (153 * sm + 2) / 5

theorem shiftedMonth_step (sm : Nat) (hsm : sm < 11) :
    shiftedMonthStart sm + validShiftedDayMax 0 sm ≤ shiftedMonthStart (sm + 1) := by
  have : sm = 0 ∨ sm = 1 ∨ sm = 2 ∨ sm = 3 ∨ sm = 4 ∨ sm = 5 ∨
         sm = 6 ∨ sm = 7 ∨ sm = 8 ∨ sm = 9 ∨ sm = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem shiftedDay_valid_to_max {y m d : Nat} (hv : ValidCalendarDate y m d) :
    let sy400 := if m ≤ 2 then y + 399 else y + 400
    let yib := sy400 % 400
    let sm := if m > 2 then m - 3 else m + 9
    sm < 12 ∧ 1 ≤ d ∧ d ≤ validShiftedDayMax yib sm := by
  rcases hv with ⟨hm1, hm2, hd1, hd2⟩
  have hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
            m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [validShiftedDayMax]; simp [daysInMonth] at hd2; omega
  · simp only [Nat.reduceLeDiff, ↓reduceIte, gt_iff_lt, Nat.lt_irrefl, Nat.reduceAdd,
      Nat.reduceLT, true_and, hd1]
    simp only [daysInMonth, isLeapYear_ofNat] at hd2
    have hleap : isLeapNat ((y + 399) % 400 + 1) = isLeapNat y := by
      have hmod : ((y + 399) % 400 + 1) % 4 = (y + 400) % 4 := by omega
      have hmod100 : ((y + 399) % 400 + 1) % 100 = (y + 400) % 100 := by omega
      have hmod400 : ((y + 399) % 400 + 1) % 400 = (y + 400) % 400 := by omega
      simp only [isLeapNat, hmod, hmod100, hmod400]
      exact isLeapNat_add_400 y
    simp only [validShiftedDayMax, beq_self_eq_true, ↓reduceIte, hleap]
    split at hd2 <;> split <;> simp_all <;> omega
  all_goals
    simp [validShiftedDayMax]; simp [daysInMonth] at hd2; omega

theorem doy_lt_year_days (yib sm d : Nat) (hsm : sm < 12) (hd1 : 1 ≤ d)
    (hd2 : d ≤ validShiftedDayMax yib sm) :
    shiftedMonthStart sm + d - 1 < 365 + (if isLeapNat (yib + 1) then 1 else 0) := by
  have hsms : sm = 0 ∨ sm = 1 ∨ sm = 2 ∨ sm = 3 ∨ sm = 4 ∨ sm = 5 ∨
              sm = 6 ∨ sm = 7 ∨ sm = 8 ∨ sm = 9 ∨ sm = 10 ∨ sm = 11 := by omega
  rcases hsms with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have : validShiftedDayMax yib 0 = 31 := rfl; have : shiftedMonthStart 0 = 0 := rfl; omega
  · have : validShiftedDayMax yib 1 = 30 := rfl; have : shiftedMonthStart 1 = 31 := rfl; omega
  · have : validShiftedDayMax yib 2 = 31 := rfl; have : shiftedMonthStart 2 = 61 := rfl; omega
  · have : validShiftedDayMax yib 3 = 30 := rfl; have : shiftedMonthStart 3 = 92 := rfl; omega
  · have : validShiftedDayMax yib 4 = 31 := rfl; have : shiftedMonthStart 4 = 122 := rfl; omega
  · have : validShiftedDayMax yib 5 = 31 := rfl; have : shiftedMonthStart 5 = 153 := rfl; omega
  · have : validShiftedDayMax yib 6 = 30 := rfl; have : shiftedMonthStart 6 = 184 := rfl; omega
  · have : validShiftedDayMax yib 7 = 31 := rfl; have : shiftedMonthStart 7 = 214 := rfl; omega
  · have : validShiftedDayMax yib 8 = 30 := rfl; have : shiftedMonthStart 8 = 245 := rfl; omega
  · have : validShiftedDayMax yib 9 = 31 := rfl; have : shiftedMonthStart 9 = 275 := rfl; omega
  · have : validShiftedDayMax yib 10 = 31 := rfl; have : shiftedMonthStart 10 = 306 := rfl; omega
  · simp only [validShiftedDayMax, beq_self_eq_true, ↓reduceIte] at hd2
    have : shiftedMonthStart 11 = 337 := rfl
    split at hd2 <;> split <;> simp_all <;> omega

theorem doy_inj {yib sm1 sm2 d1 d2 : Nat}
    (hsm1 : sm1 < 12) (hsm2 : sm2 < 12)
    (hd1a : 1 ≤ d1) (hd1b : d1 ≤ validShiftedDayMax yib sm1)
    (hd2a : 1 ≤ d2) (hd2b : d2 ≤ validShiftedDayMax yib sm2)
    (heq : shiftedMonthStart sm1 + d1 - 1 = shiftedMonthStart sm2 + d2 - 1) :
    sm1 = sm2 ∧ d1 = d2 := by
  have step_le : ∀ a b, a ≤ b → b < 12 → shiftedMonthStart a ≤ shiftedMonthStart b := by
    intro a b hab hb
    induction b with
    | zero =>
      have h0 : a = 0 := by omega
      subst h0
      exact Nat.le_refl _
    | succ b ih =>
      by_cases hlt : a ≤ b
      · have h1 := ih hlt (by omega)
        have h2 := shiftedMonth_step b (by omega)
        have hpos : 1 ≤ validShiftedDayMax 0 b := by
          have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨
                 b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        omega
      · have hsucc : a = b + 1 := by omega
        subst hsucc
        exact Nat.le_refl _
  have lt_of_sm_lt : ∀ a b da db, a < b → b < 12 → 1 ≤ da → da ≤ validShiftedDayMax yib a → 1 ≤ db →
      shiftedMonthStart a + da - 1 < shiftedMonthStart b + db - 1 := by
    intro a b da db hab hb hda1 hda2 hdb1
    have ha11 : a < 11 := by omega
    have hstep := shiftedMonth_step a ha11
    have hmax_eq : validShiftedDayMax yib a ≤ validShiftedDayMax 0 a := by
      have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨
             a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [validShiftedDayMax]
    have hmono := step_le (a + 1) b (by omega) hb
    omega
  by_cases hcmp : sm1 < sm2
  · have := lt_of_sm_lt sm1 sm2 d1 d2 hcmp hsm2 hd1a hd1b hd2a
    omega
  · by_cases hcmp2 : sm2 < sm1
    · have := lt_of_sm_lt sm2 sm1 d2 d1 hcmp2 hsm1 hd2a hd2b hd1a
      omega
    · have hsm : sm1 = sm2 := by omega
      subst hsm
      exact ⟨rfl, by omega⟩

theorem year_step_days {yib : Nat} (hyib : yib < 399) :
    (yib + 1) * 365 + (yib + 1) / 4 - (yib + 1) / 100 =
      yib * 365 + yib / 4 - yib / 100 + 365 + (if isLeapNat (yib + 1) then 1 else 0) := by
  have h400 : ¬ ((yib + 1) % 400 = 0) := by omega
  have h400b : ((yib + 1) % 400 == 0) = false := beq_false_of_ne h400
  simp only [isLeapNat, h400b, Bool.or_false]
  by_cases h4 : (yib + 1) % 4 = 0
  · by_cases h100 : (yib + 1) % 100 = 0
    · have hd4 : (yib + 1) / 4 = yib / 4 + 1 := by omega
      have hd100 : (yib + 1) / 100 = yib / 100 + 1 := by omega
      have h4b : ((yib + 1) % 4 == 0) = true := beq_iff_eq.mpr h4
      have h100b : ((yib + 1) % 100 != 0) = false := by simp [h100]
      simp only [h4b, h100b, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      omega
    · have hd4 : (yib + 1) / 4 = yib / 4 + 1 := by omega
      have hd100 : (yib + 1) / 100 = yib / 100 := by omega
      have h4b : ((yib + 1) % 4 == 0) = true := beq_iff_eq.mpr h4
      have h100b : ((yib + 1) % 100 != 0) = true := by simp [h100]
      simp only [h4b, h100b, Bool.and_true, ↓reduceIte]
      omega
  · have hd4 : (yib + 1) / 4 = yib / 4 := by omega
    have hd100 : (yib + 1) / 100 = yib / 100 := by omega
    have h4b : ((yib + 1) % 4 == 0) = false := beq_false_of_ne h4
    simp only [h4b, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    omega

theorem sub_mono_add {x1 y1 x2 y2 : Nat} (hy1 : y1 ≤ x1) (hy2 : y2 ≤ x2)
    (h : x1 + y2 ≤ x2 + y1) : x1 - y1 ≤ x2 - y2 := by omega

theorem step_base_le_lin (x q4 q4' q100 q100' : Nat)
    (hq : q100 ≤ q4) (h4 : q4 ≤ q4') (h100 : q100' ≤ q100 + 1) :
    x + q4 - q100 ≤ (x + 365) + q4' - q100' := by
  by_cases hx : q100' ≤ (x + 365) + q4'
  · exact sub_mono_add (by omega) hx (by omega)
  · have hq0 : q100' ≤ q100 + 1 := h100
    omega

theorem year_base_mono {a b : Nat} (hab : a ≤ b) (_hb : b < 400) :
    a * 365 + a / 4 - a / 100 ≤ b * 365 + b / 4 - b / 100 := by
  induction b with
  | zero =>
    have h0 : a = 0 := by omega
    subst h0
    exact Nat.le_refl _
  | succ b ih =>
    by_cases hle : a ≤ b
    · have h1 := ih hle (by omega)
      have h4 : b / 4 ≤ (b + 1) / 4 := by omega
      have h100 : (b + 1) / 100 ≤ b / 100 + 1 := by omega
      have hb4 : b / 100 ≤ b / 4 := by omega
      have h365 : (b + 1) * 365 = b * 365 + 365 := by omega
      have hsub : b * 365 + b / 4 - b / 100 ≤ (b + 1) * 365 + (b + 1) / 4 - (b + 1) / 100 := by
        rw [h365]
        exact step_base_le_lin (b * 365) (b / 4) ((b + 1) / 4) (b / 100) ((b + 1) / 100) hb4 h4 h100
      exact Nat.le_trans h1 hsub
    · have hsucc : a = b + 1 := by omega
      subst hsucc
      exact Nat.le_refl _

theorem dib_lt_146097 {yib doy : Nat} (hy : yib ≤ 399) (hd : doy ≤ 365) :
    yib * 365 + yib / 4 - yib / 100 + doy < 146097 := by
  by_cases h399 : yib = 399
  · subst h399
    have hbase : 399 * 365 + 399 / 4 - 399 / 100 = 145731 := by decide
    omega
  · have hlt399 : yib ≤ 398 := by omega
    have hbase := year_base_mono hlt399 (by decide)
    have h398 : 398 * 365 + 398 / 4 - 398 / 100 = 145366 := by decide
    omega

theorem daysSinceMinus400_inj {y1 m1 d1 y2 m2 d2 : Nat}
    (hv1 : ValidCalendarDate y1 m1 d1) (hv2 : ValidCalendarDate y2 m2 d2)
    (heq : daysSinceMinus400 y1 m1 d1 = daysSinceMinus400 y2 m2 d2) :
    y1 = y2 ∧ m1 = m2 ∧ d1 = d2 := by
  have hs1 := shiftedDay_valid_to_max hv1
  have hs2 := shiftedDay_valid_to_max hv2
  simp only [] at hs1 hs2
  rcases hs1 with ⟨hsm1, hd1a, hd1b⟩
  rcases hs2 with ⟨hsm2, hd2a, hd2b⟩
  let sy1 := if m1 ≤ 2 then y1 + 399 else y1 + 400
  let sy2 := if m2 ≤ 2 then y2 + 399 else y2 + 400
  let blk1 := sy1 / 400
  let blk2 := sy2 / 400
  let yib1 := sy1 % 400
  let yib2 := sy2 % 400
  let sm1 := if m1 > 2 then m1 - 3 else m1 + 9
  let sm2 := if m2 > 2 then m2 - 3 else m2 + 9
  let doy1 := shiftedMonthStart sm1 + d1 - 1
  let doy2 := shiftedMonthStart sm2 + d2 - 1
  let dib1 := yib1 * 365 + yib1 / 4 - yib1 / 100 + doy1
  let dib2 := yib2 * 365 + yib2 / 4 - yib2 / 100 + doy2
  have hdoy1 : doy1 < 365 + (if isLeapNat (yib1 + 1) then 1 else 0) :=
    doy_lt_year_days yib1 sm1 d1 hsm1 hd1a hd1b
  have hdoy2 : doy2 < 365 + (if isLeapNat (yib2 + 1) then 1 else 0) :=
    doy_lt_year_days yib2 sm2 d2 hsm2 hd2a hd2b
  have hdoy1' : doy1 ≤ 365 := by
    have hleap1 : (if isLeapNat (yib1 + 1) then 1 else 0) ≤ 1 := by split <;> omega
    omega
  have hdoy2' : doy2 ≤ 365 := by
    have hleap2 : (if isLeapNat (yib2 + 1) then 1 else 0) ≤ 1 := by split <;> omega
    omega
  have hdib1_lt : dib1 < 146097 := dib_lt_146097 (by omega) hdoy1'
  have hdib2_lt : dib2 < 146097 := dib_lt_146097 (by omega) hdoy2'
  have heq' : blk1 * 146097 + dib1 = blk2 * 146097 + dib2 := by
    simpa [daysSinceMinus400, shiftedMonthStart, blk1, blk2, yib1, yib2, sy1, sy2, sm1, sm2,
      doy1, doy2, dib1, dib2] using heq
  have hblk_eq : blk1 = blk2 := by omega
  have hdib_eq : dib1 = dib2 := by omega
  have hyib_eq : yib1 = yib2 := by
    by_cases h1 : yib1 < yib2
    · have hstep := year_step_days (yib := yib1) (by omega)
      have hmono := year_base_mono (a := yib1 + 1) (b := yib2) (by omega) (by omega)
      dsimp only [dib1, dib2] at hdib_eq
      omega
    · by_cases h2 : yib2 < yib1
      · have hstep := year_step_days (yib := yib2) (by omega)
        have hmono := year_base_mono (a := yib2 + 1) (b := yib1) (by omega) (by omega)
        dsimp only [dib1, dib2] at hdib_eq
        omega
      · omega
  have hdoy_eq : doy1 = doy2 := by
    dsimp only [dib1, dib2] at hdib_eq
    rw [hyib_eq] at hdib_eq
    omega
  have hd1b' : d1 ≤ validShiftedDayMax yib2 sm1 := by
    dsimp only [yib2, sm1]
    dsimp only [yib1, yib2] at hyib_eq
    rw [← hyib_eq]
    exact hd1b
  have hsm_d := doy_inj hsm1 hsm2 hd1a hd1b' hd2a hd2b hdoy_eq
  rcases hsm_d with ⟨hsm_eq, hd_eq⟩
  have hm_eq : m1 = m2 := by
    rcases hv1 with ⟨hm1a, hm1b, _⟩
    rcases hv2 with ⟨hm2a, hm2b, _⟩
    split at hsm_eq <;> split at hsm_eq <;> omega
  have hsy_eq : sy1 = sy2 := by
    have : sy1 = blk1 * 400 + yib1 := (Nat.div_add_mod' sy1 400).symm
    have : sy2 = blk2 * 400 + yib2 := (Nat.div_add_mod' sy2 400).symm
    omega
  have hy_eq : y1 = y2 := by
    simp only [sy1, sy2, hm_eq] at hsy_eq
    split at hsy_eq <;> omega
  exact ⟨hy_eq, hm_eq, hd_eq⟩

theorem countDaysSinceEpoch_inj {y1 m1 d1 y2 m2 d2 : Nat}
    (hv1 : ValidCalendarDate y1 m1 d1) (hv2 : ValidCalendarDate y2 m2 d2)
    (heq : countDaysSinceEpoch (y1 : Int) (m1 : Int) (d1 : Int) =
           countDaysSinceEpoch (y2 : Int) (m2 : Int) (d2 : Int)) :
    y1 = y2 ∧ m1 = m2 ∧ d1 = d2 := by
  have hm1a := hv1.1; have hd1a := hv1.2.2.1
  have hm2a := hv2.1; have hd2a := hv2.2.2.1
  rw [countDaysSinceEpoch_eq_daysSinceMinus400 y1 m1 d1 hm1a hd1a,
      countDaysSinceEpoch_eq_daysSinceMinus400 y2 m2 d2 hm2a hd2a] at heq
  have hnat : daysSinceMinus400 y1 m1 d1 = daysSinceMinus400 y2 m2 d2 := by omega
  exact daysSinceMinus400_inj hv1 hv2 hnat

-- ---- Bridge Lemmas for RFC 3339 ----

theorem readStampDigits_iff (bs : List UInt8) (v : Nat) (rest : List UInt8) :
    readStampDigits bs = some ((v : Int), rest) ↔ GreedyFieldSpec bs v rest := by
  simp only [readStampDigits, GreedyFieldSpec]
  have hspec := takeWhileDigits_spec bs
  cases hprod : takeWhileDigits bs with
  | mk ds rest' =>
    dsimp only at *
    rw [hprod] at hspec
    rcases hspec with ⟨happ, hdig, hnot⟩
    constructor
    · intro h
      cases hemp : ds.isEmpty with
      | true =>
        simp only [hemp, ↓reduceIte] at h
        cases h
      | false =>
        simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
        rw [parseDigitsLong_iff ds hdig] at h
        simp only [hemp, Bool.not_false, Bool.true_and] at h
        have hne : ds ≠ [] := fun hnil => by subst hnil; simp at hemp
        by_cases hle : (DecimalVal ds : Int) ≤ c3LongMax
        · simp only [hle, decide_true, ↓reduceIte] at h
          cases h
          exact ⟨ds, happ, hne, hdig, hnot, rfl, hle⟩
        · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte] at h
          cases h
    · rintro ⟨ds', happ', hne', hdig', hnot', hval', hfit'⟩
      have huniq := takeWhileDigits_unique happ' hdig' hnot'
      rw [hprod] at huniq
      cases huniq
      have hemp : ds.isEmpty = false := by
        cases ds with | nil => exact False.elim (hne' rfl) | cons _ _ => rfl
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rw [parseDigitsLong_iff ds hdig]
      have hcond : (!ds.isEmpty && decide ((DecimalVal ds : Int) ≤ c3LongMax)) = true := by
        simp [hemp, hfit']
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      dsimp only
      rw [hval']

theorem readStampDigits_nonneg {bs : List UInt8} {v : Int} {rest : List UInt8}
    (h : readStampDigits bs = some (v, rest)) : ∃ n : Nat, v = (n : Int) := by
  simp only [readStampDigits] at h
  have hspec := takeWhileDigits_spec bs
  cases hprod : takeWhileDigits bs with
  | mk ds rest' =>
    dsimp only at *
    rw [hprod] at h hspec
    rcases hspec with ⟨_, hdig, _⟩
    cases hemp : ds.isEmpty with
    | true =>
      simp only [hemp, ↓reduceIte] at h
      cases h
    | false =>
      simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
      rw [parseDigitsLong_iff ds hdig] at h
      by_cases hfit : !ds.isEmpty && decide ((DecimalVal ds : Int) ≤ c3LongMax)
      · simp only [hfit, ↓reduceIte] at h; cases h; exact ⟨DecimalVal ds, rfl⟩
      · simp only [hfit, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem readYearStampDigits_nonneg {bs : List UInt8} {v : Int} {rest : List UInt8}
    (h : readYearStampDigits bs = some (v, rest)) : ∃ n : Nat, v = (n : Int) := by
  simp only [readYearStampDigits] at h
  have hspec := takeWhileDigits_spec bs
  cases hprod : takeWhileDigits bs with
  | mk ds rest' =>
    dsimp only at *
    rw [hprod] at h hspec
    rcases hspec with ⟨_, hdig, _⟩
    cases hemp : ds.isEmpty with
    | true =>
      simp only [hemp, ↓reduceIte] at h
      cases h
    | false =>
      simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
      rw [parseDigitsLong_iff ds hdig] at h
      by_cases hfit : !ds.isEmpty && decide ((DecimalVal ds : Int) ≤ c3LongMax)
      · simp only [hfit, ↓reduceIte] at h
        split at h
        · cases h
        · cases h; exact ⟨DecimalVal ds, rfl⟩
      · simp only [hfit, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem readYearStampDigits_iff (bs : List UInt8) (v : Nat) (rest : List UInt8) :
    readYearStampDigits bs = some ((v : Int), rest) ↔
      ∃ yDs, bs = yDs ++ rest ∧ yDs ≠ [] ∧ AllDigits yDs ∧ NotStartsDigit rest ∧
        yDs.length ≤ jsonMaximumYearDigitCount ∧ DecimalVal yDs = v := by
  simp only [readYearStampDigits]
  have hspec := takeWhileDigits_spec bs
  cases hprod : takeWhileDigits bs with
  | mk ds rest' =>
    dsimp only at *
    rw [hprod] at hspec
    rcases hspec with ⟨happ, hdig, hnot⟩
    constructor
    · intro h
      cases hemp : ds.isEmpty with
      | true =>
        simp only [hemp, ↓reduceIte] at h
        cases h
      | false =>
        simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
        rw [parseDigitsLong_iff ds hdig] at h
        have hne : ds ≠ [] := fun hnil => by subst hnil; simp at hemp
        by_cases hfit : !ds.isEmpty && decide ((DecimalVal ds : Int) ≤ c3LongMax)
        · simp only [hfit, ↓reduceIte] at h
          split at h
          · cases h
          · cases h
            rename_i hnotgt
            exact ⟨ds, happ, hne, hdig, hnot, by omega, rfl⟩
        · simp only [hfit, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · rintro ⟨yDs, happ', hne', hdig', hnot', hlen', hval'⟩
      have huniq := takeWhileDigits_unique happ' hdig' hnot'
      rw [hprod] at huniq
      cases huniq
      have hemp : ds.isEmpty = false := by
        cases ds with | nil => exact False.elim (hne' rfl) | cons _ _ => rfl
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rw [parseDigitsLong_iff ds hdig]
      have hpow : DecimalVal ds < pow10Nat ds.length := decimalVal_lt_pow10 ds hdig
      have hle9999 : DecimalVal ds ≤ 9999 := by
        have hp : pow10Nat ds.length ≤ pow10Nat 4 := by
          have : ds.length = 0 ∨ ds.length = 1 ∨ ds.length = 2 ∨ ds.length = 3 ∨ ds.length = 4 := by
            simp only [jsonMaximumYearDigitCount] at hlen'; omega
          rcases this with h | h | h | h | h <;> rw [h] <;> decide
        have : pow10Nat 4 = 10000 := by decide
        omega
      have hfit : (DecimalVal ds : Int) ≤ c3LongMax := by
        simp only [c3LongMax]; omega
      have hnotgt : ¬ (ds.length > jsonMaximumYearDigitCount) := by omega
      have hcond : (!ds.isEmpty && decide ((DecimalVal ds : Int) ≤ c3LongMax)) = true := by
        simp [hemp, hfit]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      dsimp only
      simp [hnotgt, hval']

theorem readYearFieldAndSep_iff (bs : List UInt8) (y : Nat) (r1 : List UInt8) :
    readYearFieldAndSep bs = some ((y : Int), r1) ↔
      ∃ yDs, bs = yDs ++ 45 :: r1 ∧ yDs ≠ [] ∧ AllDigits yDs ∧ NotStartsDigit (45 :: r1) ∧
        yDs.length ≤ jsonMaximumYearDigitCount ∧ DecimalVal yDs = y := by
  simp only [readYearFieldAndSep]
  constructor
  · intro h
    cases hy : readYearStampDigits bs with
    | none => rw [hy] at h; cases h
    | some py =>
      rw [hy] at h; dsimp only at h
      rcases py with ⟨yv, rest⟩
      rcases readYearStampDigits_nonneg hy with ⟨yn, rfl⟩
      cases rest with
      | nil => cases h
      | cons b rest' =>
        by_cases hb : b = 45
        · subst hb
          cases h
          exact (readYearStampDigits_iff bs y (45 :: r1)).mp hy
        · split at h
          · next heq =>
            simp only at heq
            injection heq with hb45
            exact False.elim (hb hb45)
          · cases h
  · intro h
    rw [(readYearStampDigits_iff bs y (45 :: r1)).mpr h]
    rfl

theorem readFieldAndSep_iff (sep : UInt8) (bs : List UInt8) (v : Nat) (rest : List UInt8) :
    readFieldAndSep sep bs = some ((v : Int), rest) ↔ GreedyFieldSpec bs v (sep :: rest) := by
  simp only [readFieldAndSep]
  constructor
  · intro h
    cases hr : readStampDigits bs with
    | none => rw [hr] at h; cases h
    | some pr =>
      rw [hr] at h; dsimp only at h
      rcases pr with ⟨vv, r⟩
      rcases readStampDigits_nonneg hr with ⟨vn, rfl⟩
      cases r with
      | nil => cases h
      | cons b r' =>
        by_cases hb : b == sep
        · have hbeq : b = sep := beq_iff_eq.mp hb
          subst b
          simp only [hb, ↓reduceIte] at h
          cases h
          exact (readStampDigits_iff bs v (sep :: rest)).mp hr
        · simp [hb] at h
  · intro h
    rw [(readStampDigits_iff bs v (sep :: rest)).mpr h]
    simp

theorem parseRfcTimePart_iff (hasTime : Bool) (r3 : List UInt8) (h m s : Nat) (r4 : List UInt8) :
    parseRfcTimePart r3 = some (hasTime, (h : Int), (m : Int), (s : Int), r4) ↔
      RfcTimePartSpec hasTime r3 h m s r4 := by
  cases r3 with
  | nil =>
    simp only [parseRfcTimePart, RfcTimePartSpec, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨ht, h1, h2, h3, h4⟩; exact ⟨ht.symm, by omega, by omega, by omega, h4.symm⟩
    · rintro ⟨rfl, h1, h2, h3, rfl⟩; simp [h1, h2, h3]
  | cons b rest =>
    simp only [parseRfcTimePart, RfcTimePartSpec]
    by_cases hsep : (b == 84 || b == 32) = true
    · simp only [hsep, ↓reduceIte]
      constructor
      · intro hp
        cases hr1 : readStampDigits rest with
        | none => rw [hr1] at hp; cases hp
        | some p1 =>
          rw [hr1] at hp; dsimp only at hp
          rcases p1 with ⟨hv, r3a⟩
          rcases readStampDigits_nonneg hr1 with ⟨hn, rfl⟩
          cases r3a with
          | nil => cases hp
          | cons c rest2 =>
            by_cases hc : c = 58
            · subst hc
              simp only [beq_self_eq_true, ↓reduceIte] at hp
              cases hr2 : readStampDigits rest2 with
              | none => rw [hr2] at hp; cases hp
              | some p2 =>
                rw [hr2] at hp; dsimp only at hp
                rcases p2 with ⟨mv, r3b⟩
                rcases readStampDigits_nonneg hr2 with ⟨mn, rfl⟩
                cases r3b with
                | nil =>
                  cases hp
                  exact ⟨rfl, rest2, [], (readStampDigits_iff _ _ _).mp hr1, (readStampDigits_iff _ _ _).mp hr2, by simp, by simp⟩
                | cons d rest3 =>
                  by_cases hd : d = 58
                  · subst hd
                    simp only [beq_self_eq_true, ↓reduceIte] at hp
                    cases hr3 : readStampDigits rest3 with
                    | none => rw [hr3] at hp; cases hp
                    | some p3 =>
                      rw [hr3] at hp; dsimp only at hp
                      rcases p3 with ⟨sv, r3c⟩
                      rcases readStampDigits_nonneg hr3 with ⟨sn, rfl⟩
                      cases hp
                      refine ⟨rfl, rest2, 58 :: rest3, (readStampDigits_iff _ _ _).mp hr1,
                        (readStampDigits_iff _ _ _).mp hr2, ?_⟩
                      simp only [beq_self_eq_true, ↓reduceIte]
                      exact (readStampDigits_iff _ _ _).mp hr3
                  · have hdn : (d == 58) = false := beq_false_of_ne hd
                    simp only [hdn, Bool.false_eq_true, ↓reduceIte] at hp
                    cases hp
                    refine ⟨rfl, rest2, d :: rest3, (readStampDigits_iff _ _ _).mp hr1,
                      (readStampDigits_iff _ _ _).mp hr2, ?_⟩
                    simp only [hdn, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨by simp, by simp⟩
            · have hcn : (c == 58) = false := beq_false_of_ne hc
              simp only [hcn, Bool.false_eq_true, ↓reduceIte] at hp
              cases hp
      · rintro ⟨rfl, r3a, r3b, hh, hm, hs⟩
        have hh' := (readStampDigits_iff rest h (58 :: r3a)).mpr hh
        have hm' := (readStampDigits_iff r3a m r3b).mpr hm
        rw [hh']
        dsimp only
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [hm']
        dsimp only
        cases r3b with
        | nil =>
          rcases hs with ⟨rfl, rfl⟩
          rfl
        | cons d rest3 =>
          by_cases hd : d = 58
          · subst hd
            simp only [beq_self_eq_true, ↓reduceIte] at hs ⊢
            rw [(readStampDigits_iff rest3 s r4).mpr hs]
          · have hdn : (d == 58) = false := beq_false_of_ne hd
            simp only [hdn, Bool.false_eq_true, ↓reduceIte] at hs ⊢
            rcases hs with ⟨rfl, rfl⟩
            rfl
    · simp only [Bool.not_eq_true] at hsep
      simp only [hsep, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨ht, h1, h2, h3, h4⟩; exact ⟨ht.symm, by omega, by omega, by omega, h4.symm⟩
      · rintro ⟨rfl, h1, h2, h3, rfl⟩; simp [h1, h2, h3]

theorem parseRfcTimePart_nonneg {r3 : List UInt8} {hasTime : Bool} {h m s : Int} {r4 : List UInt8}
    (hp : parseRfcTimePart r3 = some (hasTime, h, m, s, r4)) :
    ∃ hn mn sn : Nat, h = (hn : Int) ∧ m = (mn : Int) ∧ s = (sn : Int) := by
  cases r3 with
  | nil => simp only [parseRfcTimePart, Option.some.injEq, Prod.mk.injEq] at hp; rcases hp with ⟨_, rfl, rfl, rfl, _⟩; exact ⟨0, 0, 0, rfl, rfl, rfl⟩
  | cons b rest =>
    simp only [parseRfcTimePart] at hp
    by_cases hsep : (b == 84 || b == 32) = true
    · simp only [hsep, ↓reduceIte] at hp
      cases hr1 : readStampDigits rest with
      | none => rw [hr1] at hp; cases hp
      | some p1 =>
        rw [hr1] at hp; dsimp only at hp
        rcases p1 with ⟨hv, r3a⟩
        rcases readStampDigits_nonneg hr1 with ⟨hn, rfl⟩
        cases r3a with
        | nil => cases hp
        | cons c rest2 =>
          by_cases hc : c = 58
          · subst hc
            simp only [beq_self_eq_true, ↓reduceIte] at hp
            cases hr2 : readStampDigits rest2 with
            | none => rw [hr2] at hp; cases hp
            | some p2 =>
              rw [hr2] at hp; dsimp only at hp
              rcases p2 with ⟨mv, r3b⟩
              rcases readStampDigits_nonneg hr2 with ⟨mn, rfl⟩
              cases r3b with
              | nil => cases hp; exact ⟨hn, mn, 0, rfl, rfl, rfl⟩
              | cons d rest3 =>
                by_cases hd : d = 58
                · subst hd
                  simp only [beq_self_eq_true, ↓reduceIte] at hp
                  cases hr3 : readStampDigits rest3 with
                  | none => rw [hr3] at hp; cases hp
                  | some p3 =>
                    rw [hr3] at hp; dsimp only at hp
                    rcases p3 with ⟨sv, r3c⟩
                    rcases readStampDigits_nonneg hr3 with ⟨sn, rfl⟩
                    cases hp; exact ⟨hn, mn, sn, rfl, rfl, rfl⟩
                · have hdn : (d == 58) = false := beq_false_of_ne hd
                  simp only [hdn, Bool.false_eq_true, ↓reduceIte] at hp
                  cases hp; exact ⟨hn, mn, 0, rfl, rfl, rfl⟩
          · have hcn : (c == 58) = false := beq_false_of_ne hc
            simp only [hcn, Bool.false_eq_true, ↓reduceIte] at hp
            cases hp
    · simp only [hsep, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hp
      rcases hp with ⟨_, rfl, rfl, rfl, _⟩; exact ⟨0, 0, 0, rfl, rfl, rfl⟩

theorem parseRfcFractionPart_iff (hasTime : Bool) (r4 : List UInt8) (fracUs : Nat) (r5 : List UInt8) :
    parseRfcFractionPart hasTime r4 = some ((fracUs : Int), r5) ↔ RfcFracPartSpec hasTime r4 fracUs r5 := by
  cases r4 with
  | nil =>
    simp only [parseRfcFractionPart, RfcFracPartSpec, Option.some.injEq, Prod.mk.injEq]
    constructor <;> intro h <;> rcases h with ⟨h1, h2⟩ <;> exact ⟨by omega, h2.symm⟩
  | cons b rest =>
    simp only [parseRfcFractionPart, RfcFracPartSpec]
    by_cases hb : b = 46
    · subst hb
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases ht : hasTime = true
      · subst ht
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hspec := takeWhileDigits_spec rest
        cases hprod : takeWhileDigits rest with
        | mk fds r4a =>
          dsimp only
          rw [hprod] at hspec
          rcases hspec with ⟨happ, hdig, hnot⟩
          constructor
          · intro h
            cases hemp : (fds.take 6).isEmpty with
            | true =>
              simp only [hemp, ↓reduceIte] at h
              cases h
            | false =>
              simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
              cases h
              have hne : fds ≠ [] := fun hnil => by subst hnil; simp at hemp
              rw [parseDigitsNat_eq_decimalVal, List.length_take, Nat.min_comm]
              exact ⟨True.intro, fds, happ, hne, hdig, hnot, rfl⟩
          · rintro ⟨_, fds', happ', hne', hdig', hnot', hfrac'⟩
            have huniq := takeWhileDigits_unique happ' hdig' hnot'
            rw [hprod] at huniq
            cases huniq
            have hemp : (fds.take 6).isEmpty = false := by
              cases fds with | nil => exact False.elim (hne' rfl) | cons _ _ => rfl
            simp only [hemp, Bool.false_eq_true, ↓reduceIte]
            rw [parseDigitsNat_eq_decimalVal, List.length_take, Nat.min_comm, hfrac']
      · have htf : hasTime = false := Bool.eq_false_iff.mpr ht
        subst htf
        simp
    · have hbn : (b == 46) = false := beq_false_of_ne hb
      simp only [hbn, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      constructor <;> intro h <;> rcases h with ⟨h1, h2⟩ <;> exact ⟨by omega, h2.symm⟩

theorem parseRfcFractionPart_nonneg (hasTime : Bool) (r4 : List UInt8) {fracV : Int} {r5 : List UInt8}
    (h : parseRfcFractionPart hasTime r4 = some (fracV, r5)) :
    ∃ fn : Nat, fracV = (fn : Int) ∧ fn < 1000000 := by
  cases r4 with
  | nil => simp only [parseRfcFractionPart, Option.some.injEq, Prod.mk.injEq] at h; cases h.1; exact ⟨0, rfl, by decide⟩
  | cons b rest =>
    simp only [parseRfcFractionPart] at h
    by_cases hb : b = 46
    · subst hb
      simp only [beq_self_eq_true, ↓reduceIte] at h
      by_cases ht : hasTime = true
      · subst ht
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hspec := takeWhileDigits_spec rest
        cases hprod : takeWhileDigits rest with
        | mk fds r4a =>
          rw [hprod] at hspec h
          dsimp only at *
          rcases hspec with ⟨_, hdig, _⟩
          cases hemp : (fds.take 6).isEmpty with
          | true => simp [hemp] at h
          | false =>
            simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
            cases h
            have hdig6 : AllDigits (fds.take 6) := fun x hx => hdig x (List.mem_of_mem_take hx)
            have hlen6 : (fds.take 6).length ≤ 6 := by
              rw [List.length_take]; exact Nat.min_le_left 6 fds.length
            have hlt := scaleToMicros_lt_of_le6 (DecimalVal (fds.take 6)) (fds.take 6).length
              hlen6 (decimalVal_lt_pow10 _ hdig6)
            rw [parseDigitsNat_eq_decimalVal]
            exact ⟨_, rfl, hlt⟩
      · have htf : hasTime = false := Bool.eq_false_iff.mpr ht
        subst htf; simp at h
    · have hbn : (b == 46) = false := beq_false_of_ne hb
      simp only [hbn, Bool.false_eq_true, ↓reduceIte] at h
      cases h; exact ⟨0, rfl, by decide⟩

theorem parseRfcZonePart_iff (r5 : List UInt8) (offsetSec : Int) :
    parseRfcZonePart r5 = some (offsetSec, []) ↔ RfcZonePartSpec r5 offsetSec := by
  cases r5 with
  | nil =>
    simp only [parseRfcZonePart, RfcZonePartSpec, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, _⟩; exact h1.symm
    · intro h1; exact ⟨h1.symm, trivial⟩
  | cons b rest =>
    simp only [parseRfcZonePart, RfcZonePartSpec]
    by_cases hz : b = 90
    · subst hz
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2.symm, h1⟩
    · have hzn : (b == 90) = false := beq_false_of_ne hz
      simp only [hzn, Bool.false_eq_true, ↓reduceIte]
      by_cases hsign : (b == 43 || b == 45) = true
      · simp only [hsign, ↓reduceIte]
        constructor
        · intro hp
          cases hr1 : readStampDigits rest with
          | none => rw [hr1] at hp; cases hp
          | some p1 =>
            rw [hr1] at hp; dsimp only at hp
            rcases p1 with ⟨oh, r5a⟩
            rcases readStampDigits_nonneg hr1 with ⟨ohn, rfl⟩
            cases r5a with
            | nil =>
              dsimp only at hp
              by_cases hbad : (ohn : Int) > 23 || (0 : Int) > 59
              · simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
                simp at hp; omega
              · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbad
                have hbadf : ((ohn : Int) > 23 || (0 : Int) > 59) = false := by
                  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
                simp only [hbadf, Bool.false_eq_true, ↓reduceIte] at hp
                cases hp
                exact ⟨ohn, 0, [], (readStampDigits_iff _ _ _).mp hr1, rfl, ⟨by omega, by omega⟩, by simp⟩
            | cons c r =>
              by_cases hc : c = 58
              · subst hc
                simp only [beq_self_eq_true, ↓reduceIte] at hp
                cases hr2 : readStampDigits r with
                | none => rw [hr2] at hp; cases hp
                | some p2 =>
                  rw [hr2] at hp; dsimp only at hp
                  rcases p2 with ⟨om, r5c⟩
                  rcases readStampDigits_nonneg hr2 with ⟨omn, rfl⟩
                  by_cases hbad : (ohn : Int) > 23 || (omn : Int) > 59
                  · simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
                    simp at hp; omega
                  · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbad
                    have hbadf : ((ohn : Int) > 23 || (omn : Int) > 59) = false := by
                      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
                    simp only [hbadf, Bool.false_eq_true, ↓reduceIte] at hp
                    cases hp
                    exact ⟨ohn, omn, 58 :: r, (readStampDigits_iff _ _ _).mp hr1,
                      by simp only [beq_self_eq_true, ↓reduceIte]; exact (readStampDigits_iff _ _ _).mp hr2,
                      ⟨by omega, by omega⟩, rfl⟩
              · have hcf : (c == 58) = false := beq_false_of_ne hc
                simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hp
                cases hd : isDigit c with
                | true =>
                  simp only [hd, ↓reduceIte] at hp
                  cases hr2 : readStampDigits (c :: r) with
                  | none => rw [hr2] at hp; cases hp
                  | some p2 =>
                    rw [hr2] at hp; dsimp only at hp
                    rcases p2 with ⟨om, r5c⟩
                    rcases readStampDigits_nonneg hr2 with ⟨omn, rfl⟩
                    by_cases hbad : (ohn : Int) > 23 || (omn : Int) > 59
                    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
                      simp at hp; omega
                    · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbad
                      have hbadf : ((ohn : Int) > 23 || (omn : Int) > 59) = false := by
                        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
                      simp only [hbadf, Bool.false_eq_true, ↓reduceIte] at hp
                      cases hp
                      refine ⟨ohn, omn, c :: r, (readStampDigits_iff _ _ _).mp hr1,
                        by simp only [hcf, Bool.false_eq_true, ↓reduceIte, hd, ↓reduceIte]; exact (readStampDigits_iff _ _ _).mp hr2,
                        ⟨by omega, by omega⟩, rfl⟩
                | false =>
                  simp only [hd, Bool.false_eq_true, ↓reduceIte] at hp
                  split at hp <;> cases hp
        · rintro ⟨oh, om, r5a, hoh, hom, hval, hoff⟩
          have hr1 := (readStampDigits_iff rest oh r5a).mpr hoh
          rw [hr1]; dsimp only
          rcases hval with ⟨hoh23, hom59⟩
          cases r5a with
          | nil =>
            dsimp only at *; subst hom
            simp only [hoff]
            split
            · next hbd => simp only [Bool.or_eq_true, decide_eq_true_eq] at hbd; omega
            · simp
          | cons c r =>
            by_cases hc : c = 58
            · subst hc
              simp only [beq_self_eq_true, ↓reduceIte] at hom ⊢
              have hr2 := (readStampDigits_iff r om []).mpr hom
              rw [hr2, hoff]
              dsimp only
              split
              · next hbd => simp only [Bool.or_eq_true, decide_eq_true_eq] at hbd; omega
              · rfl
            · have hcf : (c == 58) = false := beq_false_of_ne hc
              simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hom ⊢
              cases hd : isDigit c with
              | true =>
                simp only [hd, ↓reduceIte] at hom ⊢
                have hr2 := (readStampDigits_iff (c :: r) om []).mpr hom
                rw [hr2, hoff]
                dsimp only
                split
                · next hbd => simp only [Bool.or_eq_true, decide_eq_true_eq] at hbd; omega
                · rfl
              | false =>
                simp only [hd, Bool.false_eq_true, ↓reduceIte] at hom
      · have hsignf : (b == 43 || b == 45) = false := Bool.eq_false_iff.mpr hsign
        simp only [hsignf, Bool.false_eq_true, ↓reduceIte]
        constructor <;> intro hp <;> cases hp

-- ---- Main Theorems for `parseStampTextAsTime` ----

theorem parseStampTextAsTime_sound {bs : List UInt8} {t : Int}
    (h : parseStampTextAsTime bs = some t) : RfcDeclarativeSpec bs t := by
  simp only [parseStampTextAsTime] at h
  cases hemp : bs.isEmpty with
  | true => simp [hemp] at h
  | false =>
    simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
    have hne : bs ≠ [] := fun hnil => by subst hnil; simp at hemp
    cases hy : readYearFieldAndSep bs with
    | none => rw [hy] at h; cases h
    | some py =>
      rw [hy] at h; dsimp only at h; rcases py with ⟨yv, r1⟩
      have hy_nonneg : ∃ yn : Nat, yv = (yn : Int) := by
        simp only [readYearFieldAndSep] at hy
        cases hy0 : readYearStampDigits bs with
        | none => rw [hy0] at hy; cases hy
        | some py0 =>
          rw [hy0] at hy; dsimp only at hy; rcases py0 with ⟨yv0, ry0⟩
          rcases readYearStampDigits_nonneg hy0 with ⟨yn, rfl⟩
          cases ry0 with
          | nil => cases hy
          | cons b rb =>
            split at hy
            · cases hy; exact ⟨yn, rfl⟩
            · cases hy
      rcases hy_nonneg with ⟨y, rfl⟩
      cases hm : readFieldAndSep 45 r1 with
      | none => rw [hm] at h; dsimp only at h; cases h
      | some pm =>
        rw [hm] at h; dsimp only at h; rcases pm with ⟨mv, r2⟩
        have hm_nonneg : ∃ mn : Nat, mv = (mn : Int) := by
          simp only [readFieldAndSep] at hm
          cases hm0 : readStampDigits r1 with
          | none => rw [hm0] at hm; cases hm
          | some pm0 =>
            rw [hm0] at hm; dsimp only at hm; rcases pm0 with ⟨mv0, rm0⟩
            rcases readStampDigits_nonneg hm0 with ⟨mn, rfl⟩
            cases rm0 with
            | nil => cases hm
            | cons b rb =>
              by_cases hb : b == 45
              · simp [hb] at hm; exact ⟨mn, hm.1.symm⟩
              · simp [hb] at hm
        rcases hm_nonneg with ⟨m, rfl⟩
        cases hd : readStampDigits r2 with
        | none => rw [hd] at h; dsimp only at h; cases h
        | some pd =>
          rw [hd] at h; dsimp only at h; rcases pd with ⟨dv, r3⟩
          rcases readStampDigits_nonneg hd with ⟨d, rfl⟩
          cases htime : parseRfcTimePart r3 with
          | none => rw [htime] at h; dsimp only at h; cases h
          | some pt =>
            rw [htime] at h; dsimp only at h; rcases pt with ⟨hasTime, hv, minv, sv, r4⟩
            rcases parseRfcTimePart_nonneg htime with ⟨hh, hmin, hs, rfl, rfl, rfl⟩
            cases hfrac : parseRfcFractionPart hasTime r4 with
            | none => rw [hfrac] at h; dsimp only at h; cases h
            | some pf =>
              rw [hfrac] at h; dsimp only at h; rcases pf with ⟨fracV, r5⟩
              rcases parseRfcFractionPart_nonneg hasTime r4 hfrac with ⟨fracUs, hfracEq, _⟩
              subst hfracEq
              cases hzone : parseRfcZonePart r5 with
              | none => rw [hzone] at h; dsimp only at h; cases h
              | some pz =>
                rw [hzone] at h; dsimp only at h; rcases pz with ⟨offsetSec, r6⟩
                cases hr6 : r6.isEmpty with
                | false => simp [hr6] at h
                | true =>
                  have hr6nil : r6 = [] := List.isEmpty_iff.mp hr6
                  subst hr6nil
                  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                  split at h
                  · cases h
                  · split at h
                    · cases h
                    · cases h
                      rename_i hbad_cal hbad_clk
                      simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbad_cal hbad_clk
                      refine ⟨hne, hasTime, y, m, d, hh, hmin, hs, fracUs, offsetSec, r1, r2, r3, r4, r5,
                        (readYearFieldAndSep_iff _ _ _).mp hy,
                        (readFieldAndSep_iff _ _ _ _).mp hm,
                        (readStampDigits_iff _ _ _).mp hd,
                        (parseRfcTimePart_iff _ _ _ _ _ _).mp htime,
                        (parseRfcFractionPart_iff _ _ _ _).mp hfrac,
                        (parseRfcZonePart_iff _ _).mp hzone,
                        ⟨by omega, by omega, by omega, by omega⟩,
                        ⟨by omega, by omega, by omega⟩,
                        rfl⟩

theorem parseStampTextAsTime_complete {bs : List UInt8} {t : Int}
    (hs : RfcDeclarativeSpec bs t) : parseStampTextAsTime bs = some t := by
  rcases hs with ⟨hne, hasTime, y, m, d, h, min, s, fracUs, offsetSec, r1, r2, r3, r4, r5,
    hy, hm, hd, htime, hfrac, hzone, hcal, hclk, ht⟩
  have hemp : bs.isEmpty = false := by cases bs with | nil => exact False.elim (hne rfl) | cons _ _ => rfl
  simp only [parseStampTextAsTime, hemp, Bool.false_eq_true, ↓reduceIte]
  rw [(readYearFieldAndSep_iff bs y r1).mpr hy]; dsimp only
  rw [(readFieldAndSep_iff 45 r1 m r2).mpr hm]; dsimp only
  rw [(readStampDigits_iff r2 d r3).mpr hd]; dsimp only
  rw [(parseRfcTimePart_iff hasTime r3 h min s r4).mpr htime]; dsimp only
  rw [(parseRfcFractionPart_iff hasTime r4 fracUs r5).mpr hfrac]; dsimp only
  rw [(parseRfcZonePart_iff r5 offsetSec).mpr hzone]; dsimp only
  rcases hcal with ⟨hm1, hm2, hd1, hd2⟩
  rcases hclk with ⟨hh23, hmin59, hs60⟩
  have hnotcal : ((m : Int) < 1 || (m : Int) > 12 || (d : Int) < 1 ||
      (d : Int) > daysInMonth (y : Int) (m : Int)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hnotclk : ((h : Int) > 23 || (min : Int) > 59 || (s : Int) > 60) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp [hnotcal, hnotclk, ht, rfcSemanticTime]

theorem parseStampTextAsTime_strict_rfc_sound {bs : List UInt8} {f : StrictRfcFields}
    (hs : StrictRfc3339 bs f) :
    parseStampTextAsTime bs = some (strictRfcTime f) := by
  rcases hs with ⟨hy9999, hcal, hclk, hfracDig, hoff, hbs⟩
  rcases hcal with ⟨hm1, hm2, hd1, hd2⟩
  rcases hclk with ⟨hh23, hmin59, hs60⟩
  rcases hoff with ⟨hoh23, hom59⟩
  apply parseStampTextAsTime_complete
  have hne : bs ≠ [] := by
    rw [hbs]
    simp [fourDigitBytes]
  let fracUs := scaleToMicros (DecimalVal (f.fracDigits.take 6)) (min f.fracDigits.length 6)
  let off := (f.offsetHour : Int) * 3600 + (f.offsetMin : Int) * 60
  let offsetSec := if f.hasExplicitZ then (0 : Int) else if f.offsetNeg then -off else off
  let r5 := if f.hasExplicitZ then [90]
            else (if f.offsetNeg then [45] else [43]) ++ twoDigitBytes f.offsetHour ++ [58] ++ twoDigitBytes f.offsetMin
  let fracBytes := if f.fracDigits.isEmpty then [] else 46 :: f.fracDigits
  let r4 := fracBytes ++ r5
  let r3 := [84] ++ twoDigitBytes f.hour ++ [58] ++ twoDigitBytes f.minute ++ [58] ++ twoDigitBytes f.second ++ r4
  let r2 := twoDigitBytes f.day ++ r3
  let r1 := twoDigitBytes f.month ++ [45] ++ r2
  have hd31 : f.day ≤ 31 := by
    have := (daysInMonth_bounds (f.year : Int) (f.month : Int) (by omega) (by omega)).2
    omega
  refine ⟨hne, true, f.year, f.month, f.day, f.hour, f.minute, f.second, fracUs, offsetSec,
    r1, r2, r3, r4, r5, ?_, ?_, ?_, ?_, ?_, ?_, ⟨hm1, hm2, hd1, hd2⟩, ⟨hh23, hmin59, hs60⟩, rfl⟩
  · refine ⟨fourDigitBytes f.year, ?_, by simp [fourDigitBytes], fourDigitBytes_allDigits hy9999,
      by simp [NotStartsDigit, isDigit], by simp [fourDigitBytes, jsonMaximumYearDigitCount],
      decimalVal_fourDigitBytes hy9999⟩
    rw [hbs]
    simp [r1, r2, r3, r4, r5, fracBytes, List.append_assoc]
  · refine ⟨twoDigitBytes f.month, by simp [r1, List.append_assoc], by simp [twoDigitBytes],
      twoDigitBytes_allDigits (by omega),
      by simp [NotStartsDigit, isDigit], decimalVal_twoDigitBytes (by omega),
      by rw [decimalVal_twoDigitBytes (by omega)]; simp only [c3LongMax]; omega⟩
  · refine ⟨twoDigitBytes f.day, by simp [r2], by simp [twoDigitBytes],
      twoDigitBytes_allDigits (by omega),
      by simp [NotStartsDigit, r3, isDigit], decimalVal_twoDigitBytes (by omega),
      by rw [decimalVal_twoDigitBytes (by omega)]; simp only [c3LongMax]; omega⟩
  · simp only [RfcTimePartSpec, r3, List.singleton_append]
    refine ⟨True.intro, twoDigitBytes f.minute ++ [58] ++ twoDigitBytes f.second ++ r4,
            58 :: twoDigitBytes f.second ++ r4, ?_, ?_, ?_⟩
    · refine ⟨twoDigitBytes f.hour, by simp [List.append_assoc], by simp [twoDigitBytes],
        twoDigitBytes_allDigits (by omega),
        by simp [NotStartsDigit, isDigit], decimalVal_twoDigitBytes (by omega),
        by rw [decimalVal_twoDigitBytes (by omega)]; simp only [c3LongMax]; omega⟩
    · refine ⟨twoDigitBytes f.minute, by simp [List.append_assoc], by simp [twoDigitBytes],
        twoDigitBytes_allDigits (by omega),
        by simp [NotStartsDigit, isDigit], decimalVal_twoDigitBytes (by omega),
        by rw [decimalVal_twoDigitBytes (by omega)]; simp only [c3LongMax]; omega⟩
    · simp only [List.cons_append, beq_self_eq_true, ↓reduceIte]
      refine ⟨twoDigitBytes f.second, by simp, by simp [twoDigitBytes],
        twoDigitBytes_allDigits (by omega), ?_,
        decimalVal_twoDigitBytes (by omega),
        by rw [decimalVal_twoDigitBytes (by omega)]; simp only [c3LongMax]; omega⟩
      cases hfd : f.fracDigits with
      | nil =>
        simp only [fracBytes, hfd, List.isEmpty_nil, ↓reduceIte, List.nil_append, r4]
        by_cases hz : f.hasExplicitZ
        · simp [r5, hz, NotStartsDigit, isDigit]
        · cases hneg : f.offsetNeg <;> simp [r5, hz, hneg, NotStartsDigit, isDigit] <;> decide
      | cons _ _ =>
        simp [r4, fracBytes, hfd, NotStartsDigit, isDigit]
  · cases hfd : f.fracDigits with
    | nil =>
      simp only [RfcFracPartSpec, r4, fracBytes, hfd, List.isEmpty_nil, ↓reduceIte, List.nil_append, fracUs,
        List.take_nil, DecimalVal, List.length_nil, scaleToMicros]
      by_cases hz : f.hasExplicitZ
      · simp only [r5, hz, ↓reduceIte]
        have h90 : ((90 : UInt8) == 46) = false := by decide
        simp [h90]
      · cases hneg : f.offsetNeg <;> simp only [r5, hz, hneg, Bool.false_eq_true, ↓reduceIte, List.cons_append]
        · have h43 : ((43 : UInt8) == 46) = false := by decide
          simp [h43]
        · have h45 : ((45 : UInt8) == 46) = false := by decide
          simp [h45]
    | cons fd fds =>
      simp only [r4, fracBytes, hfd, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.cons_append, RfcFracPartSpec, fracUs, beq_self_eq_true]
      refine ⟨True.intro, fd :: fds, rfl, by simp, hfd ▸ hfracDig, ?_, rfl⟩
      by_cases hz : f.hasExplicitZ
      · simp [r5, hz, NotStartsDigit, isDigit]
      · cases hneg : f.offsetNeg <;> simp [r5, hz, hneg, NotStartsDigit, isDigit] <;> decide
  · by_cases hz : f.hasExplicitZ
    · simp only [RfcZonePartSpec, r5, hz, ↓reduceIte, beq_self_eq_true, offsetSec]
      simp
    · cases hneg : f.offsetNeg <;>
        simp only [RfcZonePartSpec, r5, hz, hneg, Bool.false_eq_true, ↓reduceIte, List.cons_append, offsetSec]
      · have hnotZ : ((43 : UInt8) == 90) = false := by decide
        have hsign : ((43 : UInt8) == 43 || (43 : UInt8) == 45) = true := by decide
        simp only [hnotZ, Bool.false_eq_true, ↓reduceIte, hsign]
        refine ⟨f.offsetHour, f.offsetMin, [58] ++ twoDigitBytes f.offsetMin,
          ?_, ?_, ⟨hoh23, hom59⟩, ?_⟩
        · refine ⟨twoDigitBytes f.offsetHour,
            by simp [List.append_assoc], by simp [twoDigitBytes],
            twoDigitBytes_allDigits (by omega),
            by simp [NotStartsDigit, isDigit], decimalVal_twoDigitBytes (by omega),
            by rw [decimalVal_twoDigitBytes (by omega)]; simp only [c3LongMax]; omega⟩
        · refine ⟨twoDigitBytes f.offsetMin, by simp [twoDigitBytes], by simp [twoDigitBytes],
            twoDigitBytes_allDigits (by omega), trivial,
            decimalVal_twoDigitBytes (by omega),
            by rw [decimalVal_twoDigitBytes (by omega)]; simp only [c3LongMax]; omega⟩
        · simp [off]
      · have hnotZ : ((45 : UInt8) == 90) = false := by decide
        have hsign : ((45 : UInt8) == 43 || (45 : UInt8) == 45) = true := by decide
        simp only [hnotZ, Bool.false_eq_true, ↓reduceIte, hsign]
        refine ⟨f.offsetHour, f.offsetMin, [58] ++ twoDigitBytes f.offsetMin,
          ?_, ?_, ⟨hoh23, hom59⟩, ?_⟩
        · refine ⟨twoDigitBytes f.offsetHour,
            by simp [List.append_assoc], by simp [twoDigitBytes],
            twoDigitBytes_allDigits (by omega),
            by simp [NotStartsDigit, isDigit], decimalVal_twoDigitBytes (by omega),
            by rw [decimalVal_twoDigitBytes (by omega)]; simp only [c3LongMax]; omega⟩
        · refine ⟨twoDigitBytes f.offsetMin, by simp [twoDigitBytes], by simp [twoDigitBytes],
            twoDigitBytes_allDigits (by omega), trivial,
            decimalVal_twoDigitBytes (by omega),
            by rw [decimalVal_twoDigitBytes (by omega)]; simp only [c3LongMax]; omega⟩
        · simp [off]

theorem parseStampTextAsTime_output_bounds {bs : List UInt8} {t : Int}
    (h : parseStampTextAsTime bs = some t) :
    -62167305600000000 ≤ t ∧ t ≤ 253408348740000000 ∧ c3LongMin ≤ t ∧ t ≤ c3LongMax := by
  have hs := parseStampTextAsTime_sound h
  rcases hs with ⟨_, _, y, m, d, hh, hmin, hs, fracUs, offsetSec, r1, r2, r3, r4, r5,
    hy, _, _, _, hfrac, hzone, hcal, hclk, ht⟩
  rcases hy with ⟨yDs, _, _, hyDig, _, hyLen, hyVal⟩
  have hyBound : y ≤ 9999 := by
    have hp := decimalVal_lt_pow10 yDs hyDig
    have hpow : pow10Nat yDs.length ≤ 10000 := by
      have : yDs.length = 0 ∨ yDs.length = 1 ∨ yDs.length = 2 ∨ yDs.length = 3 ∨ yDs.length = 4 := by
        simp only [jsonMaximumYearDigitCount] at hyLen; omega
      rcases this with h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> decide
    omega
  rcases hcal with ⟨hm1, hm2, hd1, hd2⟩
  have hd31 : d ≤ 31 := by
    have := (daysInMonth_bounds (y : Int) (m : Int) (by omega) (by omega)).2
    omega
  rcases hclk with ⟨hh23, hmin59, hs60⟩
  have hfracBound : fracUs < 1000000 := by
    cases r4 with
    | nil => simp [RfcFracPartSpec] at hfrac; omega
    | cons b rest =>
      simp only [RfcFracPartSpec] at hfrac
      by_cases hb : b = 46
      · subst hb
        simp only [beq_self_eq_true, ↓reduceIte] at hfrac
        rcases hfrac with ⟨_, fds, _, _, hfDig, _, hfrEq⟩
        rw [hfrEq]
        have hdig6 : AllDigits (fds.take 6) := fun x hx => hfDig x (List.mem_of_mem_take hx)
        have hlen6 : (fds.take 6).length ≤ 6 := by
          rw [List.length_take]; exact Nat.min_le_left 6 fds.length
        rw [Nat.min_comm, ← List.length_take]
        exact scaleToMicros_lt_of_le6 _ _ hlen6 (decimalVal_lt_pow10 _ hdig6)
      · have hbn : (b == 46) = false := beq_false_of_ne hb
        simp only [hbn, Bool.false_eq_true, ↓reduceIte] at hfrac
        omega
  have hoffBound : -86340 ≤ offsetSec ∧ offsetSec ≤ 86340 := by
    cases r5 with
    | nil => simp [RfcZonePartSpec] at hzone; omega
    | cons b rest =>
      simp only [RfcZonePartSpec] at hzone
      by_cases hz : b = 90
      · subst hz
        simp only [beq_self_eq_true, ↓reduceIte] at hzone
        omega
      · have hzn : (b == 90) = false := beq_false_of_ne hz
        simp only [hzn, Bool.false_eq_true, ↓reduceIte] at hzone
        by_cases hsign : (b == 43 || b == 45) = true
        · simp only [hsign, ↓reduceIte] at hzone
          rcases hzone with ⟨oh, om, _, _, _, ⟨hoh23, hom59⟩, hoffEq⟩
          rw [hoffEq]
          split <;> omega
        · have hsignf : (b == 43 || b == 45) = false := Bool.eq_false_iff.mpr hsign
          simp only [hsignf, Bool.false_eq_true, ↓reduceIte] at hzone
  have htight := rfcSemanticTime_tight_bounds y m d hh hmin hs fracUs offsetSec hyBound hm1 hm2 hd1 hd31 hh23 hmin59 hs60 hfracBound hoffBound.1 hoffBound.2
  rw [ht]
  have hwide := rfcSemanticTime_bounds y m d hh hmin hs fracUs offsetSec hyBound hm1 hm2 hd1 hd31 hh23 hmin59 hs60 hfracBound hoffBound.1 hoffBound.2
  exact ⟨htight.1, htight.2, hwide.1, hwide.2⟩

/-- Intermediate `std::time` overflow freedom for `src/json_from.c3:830-837`: every
    `time::day`, `time::hour`, `time::min`, `time::sec(s - off)`, `time::us` term and
    every left-to-right partial sum stays strictly within signed 64-bit `long`. -/
theorem parseStampTextAsTime_intermediate_overflow_free {bs : List UInt8} {t : Int}
    (h : parseStampTextAsTime bs = some t) :
    ∃ (dayCount : Int) (hour min sec fracUs : Nat) (offsetSec : Int),
      let tDay := dayCount * usPerDay
      let tHour := (hour : Int) * usPerHour
      let tMin := (min : Int) * usPerMin
      let tSec := ((sec : Int) - offsetSec) * usPerSec
      let tFrac := (fracUs : Int)
      (c3LongMin ≤ tDay ∧ tDay ≤ c3LongMax) ∧
      (c3LongMin ≤ tHour ∧ tHour ≤ c3LongMax) ∧
      (c3LongMin ≤ tMin ∧ tMin ≤ c3LongMax) ∧
      (c3LongMin ≤ tSec ∧ tSec ≤ c3LongMax) ∧
      (c3LongMin ≤ tDay + tHour ∧ tDay + tHour ≤ c3LongMax) ∧
      (c3LongMin ≤ tDay + tHour + tMin ∧ tDay + tHour + tMin ≤ c3LongMax) ∧
      (c3LongMin ≤ tDay + tHour + tMin + tSec ∧ tDay + tHour + tMin + tSec ≤ c3LongMax) ∧
      t = tDay + tHour + tMin + tSec + tFrac := by
  have hs := parseStampTextAsTime_sound h
  rcases hs with ⟨_, _, y, m, d, hh, hmin, hs, fracUs, offsetSec, r1, r2, r3, r4, r5,
    hy, _, _, _, hfrac, hzone, hcal, hclk, ht⟩
  rcases hy with ⟨yDs, _, _, hyDig, _, hyLen, _⟩
  have hyBound : y ≤ 9999 := by
    have hp := decimalVal_lt_pow10 yDs hyDig
    have hpow : pow10Nat yDs.length ≤ 10000 := by
      have : yDs.length = 0 ∨ yDs.length = 1 ∨ yDs.length = 2 ∨ yDs.length = 3 ∨ yDs.length = 4 := by
        simp only [jsonMaximumYearDigitCount] at hyLen; omega
      rcases this with h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> decide
    omega
  rcases hcal with ⟨hm1, hm2, hd1, _⟩
  have hd31 : d ≤ 31 := by
    have := (daysInMonth_bounds (y : Int) (m : Int) (by omega) (by omega)).2
    omega
  rcases hclk with ⟨hh23, hmin59, hs60⟩
  have hfracBound : fracUs < 1000000 := by
    cases r4 with
    | nil => simp [RfcFracPartSpec] at hfrac; omega
    | cons b rest =>
      simp only [RfcFracPartSpec] at hfrac
      by_cases hb : b = 46
      · subst hb; simp only [beq_self_eq_true, ↓reduceIte] at hfrac
        rcases hfrac with ⟨_, fds, _, _, hfDig, _, hfrEq⟩
        rw [hfrEq]
        have hdig6 : AllDigits (fds.take 6) := fun x hx => hfDig x (List.mem_of_mem_take hx)
        have hlen6 : (fds.take 6).length ≤ 6 := by rw [List.length_take]; exact Nat.min_le_left 6 fds.length
        rw [Nat.min_comm, ← List.length_take]
        exact scaleToMicros_lt_of_le6 _ _ hlen6 (decimalVal_lt_pow10 _ hdig6)
      · simp only [beq_false_of_ne hb, Bool.false_eq_true, ↓reduceIte] at hfrac; omega
  have hoffBound : -86340 ≤ offsetSec ∧ offsetSec ≤ 86340 := by
    cases r5 with
    | nil => simp [RfcZonePartSpec] at hzone; omega
    | cons b rest =>
      simp only [RfcZonePartSpec] at hzone
      by_cases hz : b = 90
      · subst hz; simp only [beq_self_eq_true, ↓reduceIte] at hzone; omega
      · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte] at hzone
        by_cases hsign : (b == 43 || b == 45) = true
        · simp only [hsign, ↓reduceIte] at hzone
          rcases hzone with ⟨oh, om, _, _, _, ⟨hoh23, hom59⟩, hoffEq⟩
          rw [hoffEq]; split <;> omega
        · simp only [Bool.eq_false_iff.mpr hsign, Bool.false_eq_true, ↓reduceIte] at hzone
  have hc := countDaysSinceEpoch_bounds y m d hyBound hm1 hm2 hd1 hd31
  refine ⟨countDaysSinceEpoch (y : Int) (m : Int) (d : Int), hh, hmin, hs, fracUs, offsetSec, ?_⟩
  simp only [usPerDay, usPerHour, usPerMin, usPerSec, c3LongMin, c3LongMax]
  have hday_lo := Int.mul_le_mul_of_nonneg_right hc.1 (by decide : (0 : Int) ≤ 86400000000)
  have hday_hi := Int.mul_le_mul_of_nonneg_right hc.2 (by decide : (0 : Int) ≤ 86400000000)
  have hh_hi := Int.mul_le_mul_of_nonneg_right (by omega : (hh : Int) ≤ 23) (by decide : (0 : Int) ≤ 3600000000)
  have hmin_hi := Int.mul_le_mul_of_nonneg_right (by omega : (hmin : Int) ≤ 59) (by decide : (0 : Int) ≤ 60000000)
  have hsec_lo := Int.mul_le_mul_of_nonneg_right (by omega : (-86340 : Int) ≤ (hs : Int) - offsetSec) (by decide : (0 : Int) ≤ 1000000)
  have hsec_hi := Int.mul_le_mul_of_nonneg_right (by omega : (hs : Int) - offsetSec ≤ 86400) (by decide : (0 : Int) ≤ 1000000)
  have hh_lo : (0 : Int) ≤ (hh : Int) * 3600000000 := Int.mul_nonneg (by omega) (by decide)
  have hmin_lo : (0 : Int) ≤ (hmin : Int) * 60000000 := Int.mul_nonneg (by omega) (by decide)
  simp only [rfcSemanticTime, usPerDay, usPerHour, usPerMin, usPerSec] at ht
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by simpa using ht⟩

theorem parseStampTextAsTime_rejects_oversize_year {yDs rest : List UInt8}
    (hdig : AllDigits yDs) (hlen : yDs.length > jsonMaximumYearDigitCount) (hnot : NotStartsDigit rest) :
    parseStampTextAsTime (yDs ++ rest) = none := by
  have hne : (yDs ++ rest).isEmpty = false := by
    cases yDs with
    | nil => simp [jsonMaximumYearDigitCount] at hlen
    | cons _ _ => rfl
  simp only [parseStampTextAsTime, hne, Bool.false_eq_true, ↓reduceIte]
  have hy : readYearFieldAndSep (yDs ++ rest) = none := by
    simp only [readYearFieldAndSep, readYearStampDigits]
    rw [takeWhileDigits_unique rfl hdig hnot]
    have hemp : yDs.isEmpty = false := by
      cases yDs with
      | nil => simp [jsonMaximumYearDigitCount] at hlen
      | cons _ _ => rfl
    simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    cases parseDigitsLong yDs <;> simp [hlen]
  rw [hy]

theorem parseStampTextAsTime_rejects_overflow_month {yDs mDs rest : List UInt8}
    (hyDig : AllDigits yDs) (hmDig : AllDigits mDs) (hnot : NotStartsDigit rest)
    (hmOver : (DecimalVal mDs : Int) > c3LongMax) :
    parseStampTextAsTime (yDs ++ [45] ++ mDs ++ rest) = none := by
  have hemp : (yDs ++ [45] ++ mDs ++ rest).isEmpty = false := by
    cases yDs <;> simp
  simp only [parseStampTextAsTime, hemp, Bool.false_eq_true, ↓reduceIte]
  cases hy : readYearFieldAndSep (yDs ++ [45] ++ mDs ++ rest) with
  | none => rfl
  | some py =>
    rcases py with ⟨yv, r1⟩
    dsimp only
    have hr1 : r1 = mDs ++ rest := by
      simp only [readYearFieldAndSep, readYearStampDigits] at hy
      have hu := takeWhileDigits_unique (bs := yDs ++ 45 :: (mDs ++ rest))
        (ds := yDs) (rest := 45 :: (mDs ++ rest)) rfl hyDig
        (by simp [NotStartsDigit, isDigit])
      simp only [List.append_assoc, List.singleton_append] at hy
      have hy' : (match
          if (takeWhileDigits (yDs ++ 45 :: (mDs ++ rest))).1.isEmpty then
            none
          else
            match parseDigitsLong (takeWhileDigits (yDs ++ 45 :: (mDs ++ rest))).1 with
            | none => none
            | some v =>
              if (takeWhileDigits (yDs ++ 45 :: (mDs ++ rest))).1.length > jsonMaximumYearDigitCount then none
              else some (v, (takeWhileDigits (yDs ++ 45 :: (mDs ++ rest))).2) with
          | none => none
          | some (y, rest) => match rest with | 45 :: rest' => some (y, rest') | _ => none) = some (yv, r1) := hy
      rw [hu] at hy'
      dsimp only at hy'
      cases hyds : yDs.isEmpty with
      | true =>
        simp only [hyds, ↓reduceIte] at hy'
        cases hy'
      | false =>
        simp only [hyds, Bool.false_eq_true, ↓reduceIte] at hy'
        cases hp : parseDigitsLong yDs with
        | none => rw [hp] at hy'; cases hy'
        | some _ =>
          rw [hp] at hy'; dsimp only at hy'
          by_cases hgt : yDs.length > jsonMaximumYearDigitCount
          · simp [hgt] at hy'
          · simp [hgt] at hy'
            exact hy'.2.symm
    subst hr1
    have hm : readFieldAndSep 45 (mDs ++ rest) = none := by
      simp only [readFieldAndSep, readStampDigits]
      rw [takeWhileDigits_unique rfl hmDig hnot]
      have hmne : mDs.isEmpty = false := by
        cases mDs with
        | nil => simp [DecimalVal, c3LongMax] at hmOver
        | cons _ _ => rfl
      simp only [hmne, Bool.false_eq_true, ↓reduceIte]
      rw [parseDigitsLong_iff mDs hmDig]
      have hnotle : ¬ ((DecimalVal mDs : Int) ≤ c3LongMax) := by omega
      simp [hmne, hnotle]
    simp [hm]

theorem parseStampTextAsTime_rejects_nonleap_feb29 {yDs dDs rest : List UInt8}
    (hyDig : AllDigits yDs) (hyLen : yDs.length ≤ 4) (hnleap : isLeapYear (DecimalVal yDs : Int) = false)
    (hdDig : AllDigits dDs) (hdVal : DecimalVal dDs = 29) (hnot : NotStartsDigit rest) :
    parseStampTextAsTime (yDs ++ [45, 48, 50, 45] ++ dDs ++ rest) = none := by
  have hyNe : yDs ≠ [] := by
    intro hnil; subst hnil
    simp [DecimalVal, isLeapYear, Int.tmod] at hnleap
  have hdNe : dDs ≠ [] := by
    intro hnil; subst hnil
    simp [DecimalVal] at hdVal
  have hemp : (yDs ++ [45, 48, 50, 45] ++ dDs ++ rest).isEmpty = false := by
    cases yDs <;> simp
  simp only [parseStampTextAsTime, hemp, Bool.false_eq_true, ↓reduceIte]
  have hyr : readYearFieldAndSep (yDs ++ [45, 48, 50, 45] ++ dDs ++ rest) =
      some ((DecimalVal yDs : Int), [48, 50, 45] ++ dDs ++ rest) := by
    rw [readYearFieldAndSep_iff]
    exact ⟨yDs, by simp [List.append_assoc], hyNe, hyDig, by simp [NotStartsDigit, isDigit], hyLen, rfl⟩
  rw [hyr]; dsimp only
  have hmr : readFieldAndSep 45 ([48, 50, 45] ++ dDs ++ rest) = some (((2 : Nat) : Int), dDs ++ rest) := by
    rw [readFieldAndSep_iff]
    refine ⟨[48, 50], rfl, by simp, ?_, by simp [NotStartsDigit, isDigit], by decide, by decide⟩
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  rw [hmr]; dsimp only
  have hdr : readStampDigits (dDs ++ rest) = some (((29 : Nat) : Int), rest) := by
    rw [readStampDigits_iff]
    exact ⟨dDs, rfl, hdNe, hdDig, hnot, hdVal, by rw [hdVal]; decide⟩
  rw [hdr]; dsimp only
  cases htime : parseRfcTimePart rest with
  | none => rfl
  | some pt =>
    dsimp only
    rcases pt with ⟨hasTime, h, m, s, r4⟩
    cases hfrac : parseRfcFractionPart hasTime r4 with
    | none => rfl
    | some pf =>
      rcases pf with ⟨fu, r5⟩
      dsimp only
      cases hzone : parseRfcZonePart r5 with
      | none => rfl
      | some pz =>
        dsimp only
        rcases pz with ⟨os, r6⟩
        cases hr6 : r6.isEmpty with
        | false => simp
        | true =>
          have h2 : ((2 : Nat) : Int) = 2 := rfl
          have h29 : daysInMonth (DecimalVal yDs : Int) 2 = 28 := by
            simp [daysInMonth, hnleap]
          simp [h2, h29]

theorem parseStampTextAsTime_utc_injective {f1 f2 : StrictRfcFields}
    (hz1 : f1.hasExplicitZ = true) (hz2 : f2.hasExplicitZ = true)
    (hs1 : f1.second ≤ 59) (hs2 : f2.second ≤ 59)
    (hfl1 : f1.fracDigits.length = 6) (hfl2 : f2.fracDigits.length = 6)
    (b1 b2 : List UInt8)
    (hr1 : StrictRfc3339 b1 f1) (hr2 : StrictRfc3339 b2 f2)
    (heq : parseStampTextAsTime b1 = parseStampTextAsTime b2) :
    b1 = b2 := by
  rw [parseStampTextAsTime_strict_rfc_sound hr1, parseStampTextAsTime_strict_rfc_sound hr2] at heq
  injection heq with heq
  rcases hr1 with ⟨hy1, hcal1, hclk1, hfd1, _, hb1⟩
  rcases hr2 with ⟨hy2, hcal2, hclk2, hfd2, _, hb2⟩
  have hf1z : f1.hasExplicitZ = true := hz1
  have hf2z : f2.hasExplicitZ = true := hz2
  simp only [strictRfcTime, hf1z, hf2z, ↓reduceIte, rfcSemanticTime, Int.sub_zero] at heq
  have hlt1 : scaleToMicros (DecimalVal (f1.fracDigits.take 6)) (min f1.fracDigits.length 6) < 1000000 := by
    rw [hfl1]
    exact scaleToMicros_lt_of_le6 _ 6 (by decide) (by
      have htake : f1.fracDigits.take 6 = f1.fracDigits := List.take_of_length_le (by omega)
      rw [htake]
      have hp := decimalVal_lt_pow10 f1.fracDigits hfd1
      rw [hfl1] at hp; exact hp)
  have hlt2 : scaleToMicros (DecimalVal (f2.fracDigits.take 6)) (min f2.fracDigits.length 6) < 1000000 := by
    rw [hfl2]
    exact scaleToMicros_lt_of_le6 _ 6 (by decide) (by
      have htake : f2.fracDigits.take 6 = f2.fracDigits := List.take_of_length_le (by omega)
      rw [htake]
      have hp := decimalVal_lt_pow10 f2.fracDigits hfd2
      rw [hfl2] at hp; exact hp)
  have hfrac_eq : scaleToMicros (DecimalVal (f1.fracDigits.take 6)) (min f1.fracDigits.length 6) =
                  scaleToMicros (DecimalVal (f2.fracDigits.take 6)) (min f2.fracDigits.length 6) := by
    simp only [usPerDay, usPerHour, usPerMin, usPerSec] at heq
    omega
  have hsec_eq : f1.second = f2.second := by
    simp only [usPerDay, usPerHour, usPerMin, usPerSec] at heq
    omega
  have hmin_eq : f1.minute = f2.minute := by
    rcases hclk1 with ⟨_, _, _⟩
    rcases hclk2 with ⟨_, _, _⟩
    simp only [usPerDay, usPerHour, usPerMin, usPerSec] at heq
    omega
  have hhour_eq : f1.hour = f2.hour := by
    rcases hclk1 with ⟨_, _, _⟩
    rcases hclk2 with ⟨_, _, _⟩
    simp only [usPerDay, usPerHour, usPerMin, usPerSec] at heq
    omega
  have hday_eq : countDaysSinceEpoch (f1.year : Int) (f1.month : Int) (f1.day : Int) =
                 countDaysSinceEpoch (f2.year : Int) (f2.month : Int) (f2.day : Int) := by
    simp only [usPerDay, usPerHour, usPerMin, usPerSec] at heq
    omega
  have hcal_eq := countDaysSinceEpoch_inj hcal1 hcal2 hday_eq
  rcases hcal_eq with ⟨hy_eq, hm_eq, hd_eq⟩
  have hfd_val_eq : DecimalVal f1.fracDigits = DecimalVal f2.fracDigits := by
    rw [hfl1, hfl2] at hfrac_eq
    have ht1 : f1.fracDigits.take 6 = f1.fracDigits := List.take_of_length_le (by omega)
    have ht2 : f2.fracDigits.take 6 = f2.fracDigits := List.take_of_length_le (by omega)
    rw [ht1, ht2] at hfrac_eq
    have hmin6 : min 6 6 = 6 := rfl
    rw [hmin6] at hfrac_eq
    exact scaleToMicros_inj6 hfrac_eq
  have hfd_eq : f1.fracDigits = f2.fracDigits :=
    decimalVal_inj_same_len hfd1 hfd2 (by omega) hfd_val_eq
  rw [hb1, hb2, hy_eq, hm_eq, hd_eq, hhour_eq, hmin_eq, hsec_eq, hfd_eq, hf1z, hf2z]; simp

-- ---- Bridge & Main Theorems for `readDayFirstStampTime` ----

theorem readDayFirstNumber_iff {k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (bs : List UInt8)
    (v : Nat) (rest : List UInt8) :
    readDayFirstNumber k bs = some ((v : Int), rest) ↔ DayFirstChunk k bs v rest := by
  simp only [readDayFirstNumber, DayFirstChunk]
  rcases skipDayFirstBlanks_spec bs with ⟨bks, hbks, hhapp, _⟩
  have hk0 : (k == 0) = false := beq_false_of_ne (by omega)
  simp only [hk0, Bool.or_false]
  constructor
  · intro h
    cases hemp : (skipDayFirstBlanks bs).isEmpty with
    | true => simp [hemp] at h
    | false =>
      simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
      have hspec := takeAtMostDigits_spec k (skipDayFirstBlanks bs)
      cases hprod : takeAtMostDigits k (skipDayFirstBlanks bs) with
      | mk ds rest' =>
        rw [hprod] at hspec h
        dsimp only at hspec h
        rcases hspec with ⟨happ2, hlen2, hdig2, hstop2⟩
        cases hds_empty : ds.isEmpty with
        | true => simp [hds_empty] at h
        | false =>
          simp only [hds_empty, Bool.false_eq_true, ↓reduceIte] at h
          rw [parseDigitsLong_iff ds hdig2] at h
          have hds_pos : 1 ≤ ds.length := by
            cases ds with
            | nil => simp at hds_empty
            | cons _ _ => simp
          have hlt10k : DecimalVal ds < pow10Nat ds.length := decimalVal_lt_pow10 ds hdig2
          have hfit : (DecimalVal ds : Int) ≤ c3LongMax := by
            have hp : pow10Nat ds.length ≤ 10000 := by
              have : ds.length = 1 ∨ ds.length = 2 ∨ ds.length = 3 ∨ ds.length = 4 := by omega
              rcases this with h1 | h1 | h1 | h1 <;> rw [h1] <;> decide
            simp only [c3LongMax]; omega
          have hne_ds : (!ds.isEmpty && decide ((DecimalVal ds : Int) ≤ c3LongMax)) = true := by
            simp [hds_empty, hfit]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hne_ds)] at h
          dsimp only at h
          cases h
          refine ⟨bks, ds, hbks, ?_, hds_pos, hlen2, hdig2, rfl, hstop2⟩
          rw [hhapp, happ2]; simp [List.append_assoc]
  · rintro ⟨bks', ds', hbks', happ', hds1, hlen', hdig', hval', hstop'⟩
    have hds_nonempty : ds' ≠ [] := by intro hnil; subst hnil; simp at hds1
    have hnot_blank_start : NotStartsBlank (ds' ++ rest) := by
      cases ds' with
      | nil => simp at hds1
      | cons d ds'' =>
        exact isDigit_not_blank (hdig' d (by simp))
    have happ'' : bs = bks' ++ (ds' ++ rest) := by rw [happ', List.append_assoc]
    have huniq_bks := skipDayFirstBlanks_unique hbks' happ'' hnot_blank_start
    rw [huniq_bks]
    have hrem_ne : (ds' ++ rest).isEmpty = false := by
      cases ds' with
      | nil => simp at hds1
      | cons _ _ => rfl
    simp only [hrem_ne, Bool.false_eq_true, ↓reduceIte]
    rw [takeAtMostDigits_unique rfl hlen' hdig' hstop']
    have hds_empty : ds'.isEmpty = false := by
      cases ds' with | nil => exact False.elim (hds_nonempty rfl) | cons _ _ => rfl
    simp only [hds_empty, Bool.false_eq_true, ↓reduceIte]
    rw [parseDigitsLong_iff ds' hdig']
    have hlt10k : DecimalVal ds' < pow10Nat ds'.length := decimalVal_lt_pow10 ds' hdig'
    have hfit : (DecimalVal ds' : Int) ≤ c3LongMax := by
      have hp : pow10Nat ds'.length ≤ 10000 := by
        have : ds'.length = 1 ∨ ds'.length = 2 ∨ ds'.length = 3 ∨ ds'.length = 4 := by omega
        rcases this with h1 | h1 | h1 | h1 <;> rw [h1] <;> decide
      simp only [c3LongMax]; omega
    have hcond : (!ds'.isEmpty && decide ((DecimalVal ds' : Int) ≤ c3LongMax)) = true := by
      simp [hds_empty, hfit]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    dsimp only
    rw [hval']

theorem readDayFirstNumber_nonneg {k : Nat} (_hk1 : 1 ≤ k) (_hk4 : k ≤ 4) {bs : List UInt8}
    {v : Int} {rest : List UInt8} (h : readDayFirstNumber k bs = some (v, rest)) :
    ∃ n : Nat, v = (n : Int) := by
  simp only [readDayFirstNumber] at h
  split at h
  · cases h
  · cases hprod : takeAtMostDigits k (skipDayFirstBlanks bs) with
    | mk ds rest' =>
      rw [hprod] at h
      dsimp only at h
      cases hemp : ds.isEmpty with
      | true => simp [hemp] at h
      | false =>
        simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
        have hdig := takeAtMostDigits_spec k (skipDayFirstBlanks bs)
        rw [hprod] at hdig
        rw [parseDigitsLong_iff ds hdig.2.2.1] at h
        by_cases hfit : !ds.isEmpty && decide ((DecimalVal ds : Int) ≤ c3LongMax)
        · simp only [hfit, ↓reduceIte] at h; cases h; exact ⟨DecimalVal ds, rfl⟩
        · simp only [hfit, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem readDayFirstStampTime_sound {bs : List UInt8} {t : Int}
    (h : readDayFirstStampTime bs = some t) : DayFirstDeclarativeSpec bs t := by
  simp only [readDayFirstStampTime] at h
  cases hemp : bs.isEmpty with
  | true => simp [hemp] at h
  | false =>
    simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
    have hne : bs ≠ [] := fun hnil => by subst hnil; simp at hemp
    rcases trimCharset_spec bs with ⟨pre, post, hpre, hpost, hbs_trim, hstart, hend⟩
    rcases stripSuffixZ_spec (trimCharset bs) with ⟨zOpt, hzOpt, hcore_strip, hnotZ⟩
    cases hd : readDayFirstNumber 2 (stripSuffixZ (trimCharset bs)) with
    | none => rw [hd] at h; cases h
    | some pd =>
      rw [hd] at h; dsimp only at h; rcases pd with ⟨dv, r1⟩
      rcases readDayFirstNumber_nonneg (by decide) (by decide) hd with ⟨d, rfl⟩
      cases hs1 : readDayFirstSep 47 r1 with
      | none => rw [hs1] at h; dsimp only at h; cases h
      | some r2 =>
        rw [hs1] at h; dsimp only at h
        have hr1_eq : r1 = 47 :: r2 := by
          cases r1 with
          | nil => cases hs1
          | cons b rb =>
            simp only [readDayFirstSep] at hs1
            by_cases hb : b == 47
            · simp [hb] at hs1; subst hs1; have := beq_iff_eq.mp hb; subst this; rfl
            · simp [hb] at hs1
        cases hm : readDayFirstNumber 2 r2 with
        | none => rw [hm] at h; dsimp only at h; cases h
        | some pm =>
          rw [hm] at h; dsimp only at h; rcases pm with ⟨mv, r3⟩
          rcases readDayFirstNumber_nonneg (by decide) (by decide) hm with ⟨m, rfl⟩
          cases hs2 : readDayFirstSep 47 r3 with
          | none => rw [hs2] at h; dsimp only at h; cases h
          | some r4 =>
            rw [hs2] at h; dsimp only at h
            have hr3_eq : r3 = 47 :: r4 := by
              cases r3 with
              | nil => cases hs2
              | cons b rb =>
                simp only [readDayFirstSep] at hs2
                by_cases hb : b == 47
                · simp [hb] at hs2; subst hs2; have := beq_iff_eq.mp hb; subst this; rfl
                · simp [hb] at hs2
            cases hy : readDayFirstNumber 4 r4 with
            | none => rw [hy] at h; dsimp only at h; cases h
            | some py =>
              rw [hy] at h; dsimp only at h; rcases py with ⟨yv, r5⟩
              rcases readDayFirstNumber_nonneg (by decide) (by decide) hy with ⟨y, rfl⟩
              rcases skipDayFirstBlanks_spec r5 with ⟨r5b, hr5b, hr5_eq, _⟩
              by_cases hnoBlank : ((skipDayFirstBlanks r5).length == r5.length) = true
              · simp [hnoBlank] at h
              · simp only [hnoBlank, Bool.false_eq_true, ↓reduceIte] at h
                have hr5b_ne : r5b ≠ [] := by
                  intro hnil; subst hnil
                  simp only [List.nil_append] at hr5_eq
                  rw [← hr5_eq] at hnoBlank
                  simp at hnoBlank
                cases hh : readDayFirstNumber 2 (skipDayFirstBlanks r5) with
                | none => rw [hh] at h; dsimp only at h; cases h
                | some ph =>
                  rw [hh] at h; dsimp only at h; rcases ph with ⟨hv, r7⟩
                  rcases readDayFirstNumber_nonneg (by decide) (by decide) hh with ⟨hr, rfl⟩
                  cases hs3 : readDayFirstSep 58 r7 with
                  | none => rw [hs3] at h; dsimp only at h; cases h
                  | some r8 =>
                    rw [hs3] at h; dsimp only at h
                    have hr7_eq : r7 = 58 :: r8 := by
                      cases r7 with
                      | nil => cases hs3
                      | cons b rb =>
                        simp only [readDayFirstSep] at hs3
                        by_cases hb : b == 58
                        · simp [hb] at hs3; subst hs3; have := beq_iff_eq.mp hb; subst this; rfl
                        · simp [hb] at hs3
                    cases hmin : readDayFirstNumber 2 r8 with
                    | none => rw [hmin] at h; dsimp only at h; cases h
                    | some pmin =>
                      rw [hmin] at h; dsimp only at h; rcases pmin with ⟨minv, r9⟩
                      rcases readDayFirstNumber_nonneg (by decide) (by decide) hmin with ⟨mn, rfl⟩
                      rcases skipDayFirstBlanks_spec r9 with ⟨bEnd, hbEnd, hr9_eq, _⟩
                      by_cases hbad : !(skipDayFirstBlanks r9).isEmpty ||
                          !checkDayFirstNumbers (d : Int) (m : Int) (y : Int) (hr : Int) (mn : Int) 0
                      · simp [hbad] at h
                      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
                        cases h
                        simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at hbad
                        rcases hbad with ⟨hr9_nil, hchk⟩
                        rw [hr9_nil, List.append_nil] at hr9_eq
                        simp only [checkDayFirstNumbers] at hchk
                        split at hchk
                        · cases hchk
                        · split at hchk
                          · cases hchk
                          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
                            rename_i hm_ok hh_ok
                            simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hm_ok hh_ok
                            refine ⟨hne, pre, trimCharset bs, post, stripSuffixZ (trimCharset bs), zOpt, bEnd,
                              d, m, y, hr, mn, r2, r4, r5, r5b, skipDayFirstBlanks r5, r8,
                              hpre, hpost, hbs_trim, hstart, hend, hzOpt, hcore_strip, hnotZ,
                              (readDayFirstNumber_iff (by decide) (by decide) _ d (47 :: r2)).mp (hr1_eq ▸ hd),
                              (readDayFirstNumber_iff (by decide) (by decide) _ m (47 :: r4)).mp (hr3_eq ▸ hm),
                              (readDayFirstNumber_iff (by decide) (by decide) _ y r5).mp hy,
                              hr5b, hr5b_ne, hr5_eq,
                              (readDayFirstNumber_iff (by decide) (by decide) _ hr (58 :: r8)).mp (hr7_eq ▸ hh),
                              (readDayFirstNumber_iff (by decide) (by decide) _ mn bEnd).mp (hr9_eq ▸ hmin),
                              hbEnd, ⟨by omega, by omega, by omega, by omega⟩, by omega, by omega, rfl⟩

theorem readDayFirstStampTime_complete {bs : List UInt8} {t : Int}
    (hs : DayFirstDeclarativeSpec bs t) : readDayFirstStampTime bs = some t := by
  rcases hs with ⟨hne, pre, core, post, stamp, zOpt, bEnd, d, m, y, hr, mn, r1, r2, r3, r3', r4, r5,
    hpre, hpost, hbs, hstart, hend, hzOpt, hcore, hnotZ, hc1, hc2, hc3, hr3', hr3'_ne, hr3_eq, hc4, hc5,
    hbEnd, hcal, hhr, hmn, ht⟩
  have hemp : bs.isEmpty = false := by cases bs with | nil => exact False.elim (hne rfl) | cons _ _ => rfl
  simp only [readDayFirstStampTime, hemp, Bool.false_eq_true, ↓reduceIte]
  rw [trimCharset_unique hpre hpost hbs hstart hend]
  rw [stripSuffixZ_unique hzOpt hcore hnotZ]
  rw [(readDayFirstNumber_iff (by decide) (by decide) stamp d (47 :: r1)).mpr hc1]; dsimp only
  simp only [readDayFirstSep, beq_self_eq_true, ↓reduceIte]
  rw [(readDayFirstNumber_iff (by decide) (by decide) r1 m (47 :: r2)).mpr hc2]; dsimp only
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [(readDayFirstNumber_iff (by decide) (by decide) r2 y r3).mpr hc3]; dsimp only
  have hskip_r3 : skipDayFirstBlanks r3 = skipDayFirstBlanks r4 := by
    rw [hr3_eq]
    clear hr3_eq hr3'_ne hc1 hc2 hc3 hc4 hc5
    induction r3' with
    | nil => rfl
    | cons b bs ih =>
      have hb := hr3' b (by simp)
      simp only [List.cons_append, skipDayFirstBlanks, hb, ↓reduceIte]
      exact ih (fun x hx => hr3' x (by simp [hx]))
  have hskip_len_le : ∀ xs, (skipDayFirstBlanks xs).length ≤ xs.length := by
    intro xs
    rcases skipDayFirstBlanks_spec xs with ⟨bks, _, hhapp, _⟩
    conv => rhs; rw [hhapp]
    rw [List.length_append]
    omega
  have hr3_len : ((skipDayFirstBlanks r3).length == r3.length) = false := by
    have hlt : (skipDayFirstBlanks r3).length < r3.length := by
      rw [hskip_r3, hr3_eq, List.length_append]
      have hpos : 0 < r3'.length := by cases r3' with | nil => exact absurd rfl hr3'_ne | cons _ _ => simp
      have hle := hskip_len_le r4
      omega
    exact beq_false_of_ne (Nat.ne_of_lt hlt)
  simp only [hr3_len, Bool.false_eq_true, ↓reduceIte]
  have hskip_idem : ∀ xs, skipDayFirstBlanks (skipDayFirstBlanks xs) = skipDayFirstBlanks xs := by
    intro xs
    rcases skipDayFirstBlanks_spec xs with ⟨_, _, _, hnot⟩
    exact skipDayFirstBlanks_unique (bks := []) (fun _ h => by simp at h) rfl hnot
  have hr4_eq : readDayFirstNumber 2 (skipDayFirstBlanks r3) = readDayFirstNumber 2 r4 := by
    rw [hskip_r3]
    simp only [readDayFirstNumber, hskip_idem]
  rw [hr4_eq]
  rw [(readDayFirstNumber_iff (by decide) (by decide) r4 hr (58 :: r5)).mpr hc4]; dsimp only
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [(readDayFirstNumber_iff (by decide) (by decide) r5 mn bEnd).mpr hc5]; dsimp only
  have hbEnd_skip : skipDayFirstBlanks bEnd = [] := by
    clear hr3_eq hc1 hc2 hc3 hc4 hc5
    induction bEnd with
    | nil => rfl
    | cons b bs ih =>
      simp only [skipDayFirstBlanks, hbEnd b (by simp), ↓reduceIte,
        ih (fun x hx => hbEnd x (by simp [hx]))]
  rw [hbEnd_skip]
  rcases hcal with ⟨hm1, hm2, hd1, hd2⟩
  have hchk : checkDayFirstNumbers (d : Int) (m : Int) (y : Int) (hr : Int) (mn : Int) 0 = true := by
    simp only [checkDayFirstNumbers]
    have hm_bad : ((m : Int) < 1 || (m : Int) > 12) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hh_bad : ((hr : Int) > 23 || (mn : Int) > 59 || (0 : Int) > 60) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hm_bad, hh_bad, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, hd2⟩
  simp [hchk, ht]

theorem readDayFirstStampTime_output_bounds {bs : List UInt8} {t : Int}
    (h : readDayFirstStampTime bs = some t) :
    -62167219200000000 ≤ t ∧ t ≤ 253408348740000000 ∧ t % usPerMin = 0 := by
  have hs := readDayFirstStampTime_sound h
  rcases hs with ⟨_, _, _, _, _, _, _, d, m, y, hr, mn, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, hc3, _, _, _, _, _, _, hcal, hhr, hmn, ht⟩
  have hyBound : y ≤ 9999 := by
    rcases hc3 with ⟨_, yDs, _, _, _, hlen, hdig, _, _⟩
    have hp := decimalVal_lt_pow10 yDs hdig
    have hpow : pow10Nat yDs.length ≤ 10000 := by
      have : yDs.length = 1 ∨ yDs.length = 2 ∨ yDs.length = 3 ∨ yDs.length = 4 := by omega
      rcases this with h1 | h1 | h1 | h1 <;> rw [h1] <;> decide
    omega
  rcases hcal with ⟨hm1, hm2, hd1, hd2⟩
  have hd31 : d ≤ 31 := by
    have := (daysInMonth_bounds (y : Int) (m : Int) (by omega) (by omega)).2
    omega
  have hc := countDaysSinceEpoch_bounds y m d hyBound hm1 hm2 hd1 hd31
  have hday_lo := Int.mul_le_mul_of_nonneg_right hc.1 (by decide : (0 : Int) ≤ 86400000000)
  have hday_hi := Int.mul_le_mul_of_nonneg_right hc.2 (by decide : (0 : Int) ≤ 86400000000)
  have hh_lo : (0 : Int) ≤ (hr : Int) * 3600000000 := Int.mul_nonneg (by omega) (by decide)
  have hh_hi := Int.mul_le_mul_of_nonneg_right (by omega : (hr : Int) ≤ 23) (by decide : (0 : Int) ≤ 3600000000)
  have hm_lo : (0 : Int) ≤ (mn : Int) * 60000000 := Int.mul_nonneg (by omega) (by decide)
  have hm_hi := Int.mul_le_mul_of_nonneg_right (by omega : (mn : Int) ≤ 59) (by decide : (0 : Int) ≤ 60000000)
  rw [ht]
  refine ⟨?_, ?_, ?_⟩
  · simp only [usPerDay, usPerHour, usPerMin] at *; omega
  · simp only [usPerDay, usPerHour, usPerMin] at *; omega
  · simp only [usPerDay, usPerHour, usPerMin]
    have hmod : countDaysSinceEpoch (y : Int) (m : Int) (d : Int) * 86400000000 +
           (hr : Int) * 3600000000 + (mn : Int) * 60000000 =
           (countDaysSinceEpoch (y : Int) (m : Int) (d : Int) * 1440 +
            (hr : Int) * 60 + (mn : Int)) * 60000000 := by
      simp only [Int.add_mul, Int.mul_assoc]; rfl
    rw [hmod]
    omega

theorem readDayFirstStampTime_canonical_injective
    {d1 m1 y1 h1 mn1 d2 m2 y2 h2 mn2 : Nat}
    (hc1 : ValidCalendarDate y1 m1 d1) (hc2 : ValidCalendarDate y2 m2 d2)
    (hy1 : y1 ≤ 9999) (hy2 : y2 ≤ 9999)
    (hh1 : h1 ≤ 23) (hh2 : h2 ≤ 23) (hmn1 : mn1 ≤ 59) (hmn2 : mn2 ≤ 59)
    (heq : readDayFirstStampTime (twoDigitBytes d1 ++ [47] ++ twoDigitBytes m1 ++ [47] ++
             fourDigitBytes y1 ++ [32] ++ twoDigitBytes h1 ++ [58] ++ twoDigitBytes mn1) =
           readDayFirstStampTime (twoDigitBytes d2 ++ [47] ++ twoDigitBytes m2 ++ [47] ++
             fourDigitBytes y2 ++ [32] ++ twoDigitBytes h2 ++ [58] ++ twoDigitBytes mn2)) :
    d1 = d2 ∧ m1 = m2 ∧ y1 = y2 ∧ h1 = h2 ∧ mn1 = mn2 := by
  have eval_canon : ∀ d m y hr mn, ValidCalendarDate y m d → y ≤ 9999 → hr ≤ 23 → mn ≤ 59 →
      readDayFirstStampTime (twoDigitBytes d ++ [47] ++ twoDigitBytes m ++ [47] ++
        fourDigitBytes y ++ [32] ++ twoDigitBytes hr ++ [58] ++ twoDigitBytes mn) =
      some (countDaysSinceEpoch (y : Int) (m : Int) (d : Int) * usPerDay +
            (hr : Int) * usPerHour + (mn : Int) * usPerMin) := by
    intro d m y hr mn hcal hy hhr hmn
    rcases hcal with ⟨hm1, hm2, hd1, hd2⟩
    have hd31 : d ≤ 31 := by
      have := (daysInMonth_bounds (y : Int) (m : Int) (by omega) (by omega)).2
      omega
    apply readDayFirstStampTime_complete
    let core := twoDigitBytes d ++ [47] ++ twoDigitBytes m ++ [47] ++
      fourDigitBytes y ++ [32] ++ twoDigitBytes hr ++ [58] ++ twoDigitBytes mn
    have hcore_ne : core ≠ [] := by simp [core, twoDigitBytes]
    have hstart : NotStartsWs core := by
      simp [core, twoDigitBytes, NotStartsWs, not_ws_48_add_ofNat (n := d / 10) (by omega)]
    have hend : NotEndsWs core := by
      simp [core, twoDigitBytes, fourDigitBytes, NotEndsWs, not_ws_48_add_ofNat (n := mn % 10) (by omega)]
    have hnotZ : NotEndsZ core := by
      simp only [core, twoDigitBytes, fourDigitBytes, NotEndsZ, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.append_assoc, List.cons_append]
      dsimp only [List.head!]
      exact ne_90_ofNat (n := mn % 10) (by omega)
    refine ⟨hcore_ne, [], core, [], core, [], [], d, m, y, hr, mn,
      twoDigitBytes m ++ [47] ++ fourDigitBytes y ++ [32] ++ twoDigitBytes hr ++ [58] ++ twoDigitBytes mn,
      fourDigitBytes y ++ [32] ++ twoDigitBytes hr ++ [58] ++ twoDigitBytes mn,
      [32] ++ twoDigitBytes hr ++ [58] ++ twoDigitBytes mn,
      [32],
      twoDigitBytes hr ++ [58] ++ twoDigitBytes mn,
      twoDigitBytes mn,
      fun _ h => by simp at h, fun _ h => by simp at h, by simp [core],
      hstart, hend, Or.inl rfl, by simp, fun _ => hnotZ,
      ⟨[], twoDigitBytes d, fun _ h => by simp at h, by dsimp only [core]; simp [List.append_assoc],
        by simp [twoDigitBytes], by simp [twoDigitBytes], twoDigitBytes_allDigits (by omega),
        decimalVal_twoDigitBytes (by omega), Or.inl (by simp [twoDigitBytes])⟩,
      ⟨[], twoDigitBytes m, fun _ h => by simp at h, by simp [List.append_assoc],
        by simp [twoDigitBytes], by simp [twoDigitBytes], twoDigitBytes_allDigits (by omega),
        decimalVal_twoDigitBytes (by omega), Or.inl (by simp [twoDigitBytes])⟩,
      ⟨[], fourDigitBytes y, fun _ h => by simp at h, by simp [List.append_assoc],
        by simp [fourDigitBytes], by simp [fourDigitBytes], fourDigitBytes_allDigits hy,
        decimalVal_fourDigitBytes hy, Or.inl (by simp [fourDigitBytes])⟩,
      fun x hx => by simp at hx; subst hx; decide,
      by simp,
      rfl,
      ⟨[], twoDigitBytes hr, fun _ h => by simp at h, by simp [List.append_assoc],
        by simp [twoDigitBytes], by simp [twoDigitBytes], twoDigitBytes_allDigits (by omega),
        decimalVal_twoDigitBytes (by omega), Or.inl (by simp [twoDigitBytes])⟩,
      ⟨[], twoDigitBytes mn, fun _ h => by simp at h, by simp,
        by simp [twoDigitBytes], by simp [twoDigitBytes], twoDigitBytes_allDigits (by omega),
        decimalVal_twoDigitBytes (by omega), Or.inl (by simp [twoDigitBytes])⟩,
      fun _ h => by simp at h, ⟨hm1, hm2, hd1, hd2⟩, hhr, hmn, rfl⟩
  rw [eval_canon d1 m1 y1 h1 mn1 hc1 hy1 hh1 hmn1,
      eval_canon d2 m2 y2 h2 mn2 hc2 hy2 hh2 hmn2] at heq
  injection heq with heq
  have hmn_eq : mn1 = mn2 := by
    simp only [usPerDay, usPerHour, usPerMin] at *; omega
  have hh_eq : h1 = h2 := by
    simp only [usPerDay, usPerHour, usPerMin] at *; omega
  have hd_eq : countDaysSinceEpoch (y1 : Int) (m1 : Int) (d1 : Int) =
               countDaysSinceEpoch (y2 : Int) (m2 : Int) (d2 : Int) := by
    simp only [usPerDay, usPerHour, usPerMin] at *; omega
  rcases countDaysSinceEpoch_inj hc1 hc2 hd_eq with ⟨hy_eq, hm_eq, hday_eq⟩
  exact ⟨hday_eq, hm_eq, hy_eq, hh_eq, hmn_eq⟩

-- ---- Bridge & Main Theorems for `readClockStampTime` ----

theorem validClockPart_iff (p : List UInt8) :
    validClockPart p = true ↔ 1 ≤ p.length ∧ p.length ≤ 2 ∧ AllDigits p := by
  simp only [validClockPart, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, AllDigits]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

theorem validClockPart_parseLong {p : List UInt8} (hp : validClockPart p = true) :
    parseDigitsLong p = some (DecimalVal p : Int) ∧ DecimalVal p < 100 := by
  have hspec := (validClockPart_iff p).mp hp
  rcases hspec with ⟨h1, h2, hdig⟩
  have hlt := decimalVal_lt_pow10 p hdig
  have hpow : pow10Nat p.length ≤ 100 := by
    have : p.length = 1 ∨ p.length = 2 := by omega
    rcases this with h | h <;> rw [h] <;> decide
  have hfit : (DecimalVal p : Int) ≤ c3LongMax := by
    simp only [c3LongMax]; omega
  have hne : p.isEmpty = false := by
    cases p with
    | nil => simp at h1
    | cons _ _ => rfl
  rw [parseDigitsLong_iff p hdig]
  simp only [hne, Bool.not_false, hfit, decide_true, Bool.and_self, ↓reduceIte]
  exact ⟨trivial, by omega⟩

theorem readClockStampTime_sound {bs : List UInt8} {t : Int}
    (h : readClockStampTime bs = some t) : ClockDeclarativeSpec bs t := by
  simp only [readClockStampTime] at h
  cases hemp : bs.isEmpty with
  | true => simp [hemp] at h
  | false =>
    simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
    have hne : bs ≠ [] := fun hnil => by subst hnil; simp at hemp
    rcases trimCharset_spec bs with ⟨pre, post, hpre, hpost, hbs, hstart, hend⟩
    cases hparts : splitOnByte 58 (trimCharset bs) with
    | nil => rw [hparts] at h; cases h
    | cons p0 rest =>
      cases rest with
      | nil => rw [hparts] at h; cases h
      | cons p1 rest2 =>
        cases rest2 with
        | nil =>
          rw [hparts] at h; dsimp only at h
          by_cases hv : !validClockPart p0 || !validClockPart p1
          · simp [hv] at h
          · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
            simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at hv
            rcases hv with ⟨hv0, hv1⟩
            rcases validClockPart_parseLong hv0 with ⟨hp0, _⟩
            rcases validClockPart_parseLong hv1 with ⟨hp1, _⟩
            rw [hp0, hp1] at h
            simp only at h
            split at h
            · cases h
            · split at h
              · cases h
              · cases h
                rename_i hbad1 hbad2
                simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbad1
                simp only [Bool.not_eq_true, Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hbad2
                have h24 : DecimalVal p0 = 24 → DecimalVal p1 = 0 ∧ (0 : Nat) = 0 := by
                  intro h24'
                  rcases hbad2 with hnot | hm0
                  · exfalso; exact hnot (by omega)
                  · exact ⟨by omega, rfl⟩
                have happ := (splitOnByte_two_iff 58 (trimCharset bs) p0 p1).mp hparts
                refine ⟨hne, pre, trimCharset bs, post, p0, p1, DecimalVal p0, DecimalVal p1, 0,
                  hpre, hpost, hbs, hstart, hend,
                  ⟨((validClockPart_iff p0).mp hv0).1, ((validClockPart_iff p0).mp hv0).2.1,
                    ((validClockPart_iff p0).mp hv0).2.2, rfl⟩,
                  ⟨((validClockPart_iff p1).mp hv1).1, ((validClockPart_iff p1).mp hv1).2.1,
                    ((validClockPart_iff p1).mp hv1).2.2, rfl⟩,
                  Or.inl ⟨happ.2.2, rfl⟩, by omega, by omega, by omega, h24, by simp⟩
        | cons p2 rest3 =>
          cases rest3 with
          | nil =>
            rw [hparts] at h; dsimp only at h
            by_cases hv : !validClockPart p0 || !validClockPart p1 || !validClockPart p2
            · simp [hv] at h
            · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
              simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at hv
              rcases hv with ⟨⟨hv0, hv1⟩, hv2⟩
              rcases validClockPart_parseLong hv0 with ⟨hp0, _⟩
              rcases validClockPart_parseLong hv1 with ⟨hp1, _⟩
              rcases validClockPart_parseLong hv2 with ⟨hp2, _⟩
              rw [hp0, hp1, hp2] at h
              simp only at h
              split at h
              · cases h
              · split at h
                · cases h
                · cases h
                  rename_i hbad1 hbad2
                  simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbad1
                  have h24 : DecimalVal p0 = 24 → DecimalVal p1 = 0 ∧ DecimalVal p2 = 0 := by
                    intro h24'
                    simp only [Bool.not_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
                      beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hbad2
                    rcases hbad2 with hnot | ⟨hm0, hs0⟩
                    · exfalso; exact hnot (by omega)
                    · exact ⟨by omega, by omega⟩
                  have happ := (splitOnByte_three_iff 58 (trimCharset bs) p0 p1 p2).mp hparts
                  refine ⟨hne, pre, trimCharset bs, post, p0, p1, DecimalVal p0, DecimalVal p1, DecimalVal p2,
                    hpre, hpost, hbs, hstart, hend,
                    ⟨((validClockPart_iff p0).mp hv0).1, ((validClockPart_iff p0).mp hv0).2.1,
                      ((validClockPart_iff p0).mp hv0).2.2, rfl⟩,
                    ⟨((validClockPart_iff p1).mp hv1).1, ((validClockPart_iff p1).mp hv1).2.1,
                      ((validClockPart_iff p1).mp hv1).2.2, rfl⟩,
                    Or.inr ⟨p2, happ.2.2.2, ⟨((validClockPart_iff p2).mp hv2).1,
                      ((validClockPart_iff p2).mp hv2).2.1, ((validClockPart_iff p2).mp hv2).2.2, rfl⟩⟩,
                    by omega, by omega, by omega, h24, rfl⟩
          | cons _ _ => rw [hparts] at h; cases h

theorem readClockStampTime_complete {bs : List UInt8} {t : Int}
    (hs : ClockDeclarativeSpec bs t) : readClockStampTime bs = some t := by
  rcases hs with ⟨hne, pre, core, post, hDs, mDs, hr, mn, sc,
    hpre, hpost, hbs, hstart, hend, hhB, hmB, hparts, hhr, hmn, hsc, h24, ht⟩
  have hemp : bs.isEmpty = false := by cases bs with | nil => exact False.elim (hne rfl) | cons _ _ => rfl
  simp only [readClockStampTime, hemp, Bool.false_eq_true, ↓reduceIte]
  rw [trimCharset_unique hpre hpost hbs hstart hend]
  have hv0 : validClockPart hDs = true := (validClockPart_iff hDs).mpr ⟨hhB.1, hhB.2.1, hhB.2.2.1⟩
  have hv1 : validClockPart mDs = true := (validClockPart_iff mDs).mpr ⟨hmB.1, hmB.2.1, hmB.2.2.1⟩
  have hnc0 : ∀ x ∈ hDs, x ≠ 58 := fun x hx => isDigit_ne_colon (hhB.2.2.1 x hx)
  have hnc1 : ∀ x ∈ mDs, x ≠ 58 := fun x hx => isDigit_ne_colon (hmB.2.2.1 x hx)
  rcases hparts with ⟨hcore, rfl⟩ | ⟨sDs, hcore, hsB⟩
  · rw [(splitOnByte_two_iff 58 core hDs mDs).mpr ⟨hnc0, hnc1, hcore⟩]
    rcases validClockPart_parseLong hv0 with ⟨hp0, _⟩
    rcases validClockPart_parseLong hv1 with ⟨hp1, _⟩
    rw [hhB.2.2.2] at hp0
    rw [hmB.2.2.2] at hp1
    have hnotbad1 : ((hr : Int) > 24 || (mn : Int) > 59) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hnotbad2 : ((hr : Int) == 24 && (mn : Int) != 0) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
      by_cases h24eq : hr = 24
      · right; have := h24 h24eq; omega
      · left; omega
    simp [hv0, hv1, hp0, hp1, hnotbad1, hnotbad2, ht]
  · have hv2 : validClockPart sDs = true := (validClockPart_iff sDs).mpr ⟨hsB.1, hsB.2.1, hsB.2.2.1⟩
    have hnc2 : ∀ x ∈ sDs, x ≠ 58 := fun x hx => isDigit_ne_colon (hsB.2.2.1 x hx)
    rw [(splitOnByte_three_iff 58 core hDs mDs sDs).mpr ⟨hnc0, hnc1, hnc2, hcore⟩]
    rcases validClockPart_parseLong hv0 with ⟨hp0, _⟩
    rcases validClockPart_parseLong hv1 with ⟨hp1, _⟩
    rcases validClockPart_parseLong hv2 with ⟨hp2, _⟩
    rw [hhB.2.2.2] at hp0
    rw [hmB.2.2.2] at hp1
    rw [hsB.2.2.2] at hp2
    have hnotbad1 : ((hr : Int) > 24 || (mn : Int) > 59 || (sc : Int) > 59) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hnotbad2 : ((hr : Int) == 24 && ((mn : Int) != 0 || (sc : Int) != 0)) = false := by
      simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff,
        beq_eq_false_iff_ne, bne_eq_false_iff_eq]
      by_cases h24eq : hr = 24
      · right
        have := h24 h24eq
        exact ⟨by omega, by omega⟩
      · left; omega
    simp [hv0, hv1, hv2, hp0, hp1, hp2, hnotbad1, hnotbad2, ht]

theorem readClockStampTime_output_bounds {bs : List UInt8} {t : Int}
    (h : readClockStampTime bs = some t) :
    0 ≤ t ∧ t ≤ 86400000000 ∧ t % usPerSec = 0 := by
  have hs := readClockStampTime_sound h
  rcases hs with ⟨_, _, _, _, _, _, hr, mn, sc, _, _, _, _, _, _, _, _, hhr, hmn, hsc, h24, ht⟩
  rw [ht]
  simp only [usPerHour, usPerMin, usPerSec]
  refine ⟨by omega, ?_, ?_⟩
  · by_cases h24eq : hr = 24
    · rcases h24 h24eq with ⟨rfl, rfl⟩
      subst h24eq; decide
    · omega
  · have hmod : (hr : Int) * 3600000000 + (mn : Int) * 60000000 + (sc : Int) * 1000000 =
           ((hr : Int) * 3600 + (mn : Int) * 60 + (sc : Int)) * 1000000 := by
      simp only [Int.add_mul, Int.mul_assoc]; rfl
    rw [hmod]; omega

theorem readClockStampTime_rejects_24_nonzero {mn sc : Nat}
    (hmn : mn ≤ 59) (hsc : sc ≤ 59) (hnz : mn ≠ 0 ∨ sc ≠ 0) :
    readClockStampTime (twoDigitBytes 24 ++ [58] ++ twoDigitBytes mn ++ [58] ++ twoDigitBytes sc) = none := by
  by_cases hres : ∃ t, readClockStampTime (twoDigitBytes 24 ++ [58] ++ twoDigitBytes mn ++ [58] ++ twoDigitBytes sc) = some t
  · rcases hres with ⟨t, ht⟩
    have hs := readClockStampTime_sound ht
    rcases hs with ⟨_, pre, core, post, hDs, mDs, hr, mn', sc', hpre, hpost, hbs, hstart, hend,
      hhB, hmB, hparts, _, _, _, h24, _⟩
    have hcore_eq : core = twoDigitBytes 24 ++ [58] ++ twoDigitBytes mn ++ [58] ++ twoDigitBytes sc := by
      have hc0 : trimCharset (twoDigitBytes 24 ++ [58] ++ twoDigitBytes mn ++ [58] ++ twoDigitBytes sc) =
                 twoDigitBytes 24 ++ [58] ++ twoDigitBytes mn ++ [58] ++ twoDigitBytes sc := by
        apply trimCharset_unique (pre := []) (post := []) (fun _ h => by simp at h) (fun _ h => by simp at h)
          (by simp)
        · simp [twoDigitBytes, NotStartsWs]; decide
        · simp [twoDigitBytes, NotEndsWs, not_ws_48_add_ofNat (n := sc % 10) (by omega)]
      rw [← hc0]
      exact (trimCharset_unique hpre hpost hbs hstart hend).symm
    have hsplit : splitOnByte 58 core = [twoDigitBytes 24, twoDigitBytes mn, twoDigitBytes sc] := by
      rw [hcore_eq]
      rw [splitOnByte_three_iff]
      refine ⟨fun x hx => isDigit_ne_colon (twoDigitBytes_allDigits (by decide) x hx),
              fun x hx => isDigit_ne_colon (twoDigitBytes_allDigits (by omega) x hx),
              fun x hx => isDigit_ne_colon (twoDigitBytes_allDigits (by omega) x hx), rfl⟩
    rcases hparts with ⟨hc2, _⟩ | ⟨sDs, hc3, hsB⟩
    · have hs2 : splitOnByte 58 core = [hDs, mDs] :=
        (splitOnByte_two_iff 58 core hDs mDs).mpr
          ⟨fun x hx => isDigit_ne_colon (hhB.2.2.1 x hx),
           fun x hx => isDigit_ne_colon (hmB.2.2.1 x hx), hc2⟩
      rw [hsplit] at hs2; cases hs2
    · have hs3 : splitOnByte 58 core = [hDs, mDs, sDs] :=
        (splitOnByte_three_iff 58 core hDs mDs sDs).mpr
          ⟨fun x hx => isDigit_ne_colon (hhB.2.2.1 x hx),
           fun x hx => isDigit_ne_colon (hmB.2.2.1 x hx),
           fun x hx => isDigit_ne_colon (hsB.2.2.1 x hx), hc3⟩
      rw [hsplit] at hs3; cases hs3
      have hhr24 : hr = 24 := by rw [← hhB.2.2.2]; decide
      have hmn_eq : mn' = mn := by rw [← hmB.2.2.2]; exact decimalVal_twoDigitBytes (by omega)
      have hsc_eq : sc' = sc := by rw [← hsB.2.2.2]; exact decimalVal_twoDigitBytes (by omega)
      have h0 := h24 hhr24
      omega
  · cases hopt : readClockStampTime (twoDigitBytes 24 ++ [58] ++ twoDigitBytes mn ++ [58] ++ twoDigitBytes sc) with
    | none => rfl
    | some t => exfalso; exact hres ⟨t, hopt⟩

theorem readClockStampTime_canonical_injective
    {h1 m1 s1 h2 m2 s2 : Nat}
    (hb1 : h1 ≤ 24 ∧ m1 ≤ 59 ∧ s1 ≤ 59 ∧ (h1 = 24 → m1 = 0 ∧ s1 = 0))
    (hb2 : h2 ≤ 24 ∧ m2 ≤ 59 ∧ s2 ≤ 59 ∧ (h2 = 24 → m2 = 0 ∧ s2 = 0))
    (heq : readClockStampTime (twoDigitBytes h1 ++ [58] ++ twoDigitBytes m1 ++ [58] ++ twoDigitBytes s1) =
           readClockStampTime (twoDigitBytes h2 ++ [58] ++ twoDigitBytes m2 ++ [58] ++ twoDigitBytes s2)) :
    h1 = h2 ∧ m1 = m2 ∧ s1 = s2 := by
  have eval_canon : ∀ hr mn sc, (hr ≤ 24 ∧ mn ≤ 59 ∧ sc ≤ 59 ∧ (hr = 24 → mn = 0 ∧ sc = 0)) →
      readClockStampTime (twoDigitBytes hr ++ [58] ++ twoDigitBytes mn ++ [58] ++ twoDigitBytes sc) =
      some ((hr : Int) * usPerHour + (mn : Int) * usPerMin + (sc : Int) * usPerSec) := by
    intro hr mn sc ⟨hhr, hmn, hsc, h24⟩
    apply readClockStampTime_complete
    let core := twoDigitBytes hr ++ [58] ++ twoDigitBytes mn ++ [58] ++ twoDigitBytes sc
    refine ⟨by simp [twoDigitBytes], [], core, [], twoDigitBytes hr, twoDigitBytes mn, hr, mn, sc,
      fun _ h => by simp at h, fun _ h => by simp at h, by simp [core],
      by simp [core, twoDigitBytes, NotStartsWs, not_ws_48_add_ofNat (n := hr / 10) (by omega)],
      by simp [core, twoDigitBytes, NotEndsWs, not_ws_48_add_ofNat (n := sc % 10) (by omega)],
      ⟨by simp [twoDigitBytes], by simp [twoDigitBytes], twoDigitBytes_allDigits (by omega), decimalVal_twoDigitBytes (by omega)⟩,
      ⟨by simp [twoDigitBytes], by simp [twoDigitBytes], twoDigitBytes_allDigits (by omega), decimalVal_twoDigitBytes (by omega)⟩,
      Or.inr ⟨twoDigitBytes sc, rfl,
        ⟨by simp [twoDigitBytes], by simp [twoDigitBytes], twoDigitBytes_allDigits (by omega), decimalVal_twoDigitBytes (by omega)⟩⟩,
      hhr, hmn, hsc, h24, rfl⟩
  rw [eval_canon h1 m1 s1 hb1, eval_canon h2 m2 s2 hb2] at heq
  injection heq with heq
  simp only [usPerHour, usPerMin, usPerSec] at *
  omega

-- ---- Theorems for `parseAcceptedStampTime` ----

theorem allDigits_mem_ne {ds : List UInt8} (h : AllDigits ds) (b : UInt8) (hb : b ∈ ds) :
    b ≠ 47 ∧ b ≠ 45 :=
  ⟨isDigit_ne_slash (h b hb), isDigit_ne_dash (h b hb)⟩

theorem rfc_byte_mem_allowed {bs : List UInt8} {t : Int}
    (h : RfcDeclarativeSpec bs t) (x : UInt8) (hx : x ∈ bs) :
    isDigit x = true ∨ x = 45 ∨ x = 84 ∨ x = 32 ∨ x = 58 ∨ x = 46 ∨ x = 90 ∨ x = 43 := by
  rcases h with ⟨_, hasTime, y, m, d, hh, hmin, hs, fracUs, offsetSec, r1, r2, r3, r4, r5,
    ⟨yDs, hbs, _, hyDig, _⟩, ⟨mDs, hr1, _, hmDig, _⟩, ⟨dDs, hr2, _, hdDig, _⟩, htime, hfrac, hzone, _⟩
  have h_time : ∀ {r3'}, RfcTimePartSpec hasTime r3' hh hmin hs r4 → x ∈ r3' →
      isDigit x = true ∨ x = 58 ∨ x = 84 ∨ x = 32 ∨ x ∈ r4 := by
    intro r3'
    cases r3' with
    | nil =>
      intro _ hx3
      simp at hx3
    | cons b rest =>
      by_cases hsep : (b == 84 || b == 32) = true
      · simp only [RfcTimePartSpec, hsep, ↓reduceIte]
        rintro ⟨_, r3a, r3b, ⟨hDs, hr3a, _, hhDig, _⟩, ⟨mnDs, hr3b, _, hmDig', _⟩, hsec⟩ hmem
        have hbor : b = 84 ∨ b = 32 := by
          rcases Bool.or_eq_true _ _ |>.mp hsep with hT | hSp
          · left; exact beq_iff_eq.mp hT
          · right; exact beq_iff_eq.mp hSp
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · rcases hbor with rfl | rfl <;> simp
        · rw [hr3a] at hmem; simp only [List.mem_append, List.mem_cons] at hmem
          rcases hmem with h | h | h
          · exact Or.inl (hhDig x h)
          · subst h; simp
          · rw [hr3b] at h; simp only [List.mem_append] at h
            rcases h with h | h
            · exact Or.inl (hmDig' x h)
            · cases hr3b_eq : r3b with
              | nil => rw [hr3b_eq] at h; simp at h
              | cons c cs =>
                rw [hr3b_eq] at hsec h
                by_cases hc : c = 58
                · subst hc
                  simp only [beq_self_eq_true, ↓reduceIte] at hsec
                  rcases hsec with ⟨sDs, hcs, _, hsDig, _⟩
                  simp only [List.mem_cons] at h
                  rcases h with rfl | h
                  · simp
                  · rw [hcs] at h; simp only [List.mem_append] at h
                    rcases h with h | h
                    · exact Or.inl (hsDig x h)
                    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
                · have hcn : (c == 58) = false := beq_false_of_ne hc
                  simp only [hcn, Bool.false_eq_true, ↓reduceIte] at hsec
                  rw [hsec.2]
                  exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · simp only [RfcTimePartSpec, hsep, Bool.false_eq_true, ↓reduceIte]
        rintro ⟨_, _, _, _, rfl⟩ hmem; exact Or.inr (Or.inr (Or.inr (Or.inr hmem)))
  have h_frac : ∀ {r4'}, RfcFracPartSpec hasTime r4' fracUs r5 → x ∈ r4' → isDigit x = true ∨ x = 46 ∨ x ∈ r5 := by
    intro r4'
    cases r4' with
    | nil =>
      intro _ hmem
      simp at hmem
    | cons b rest =>
      by_cases hb : b = 46
      · subst hb
        simp only [RfcFracPartSpec, beq_self_eq_true, ↓reduceIte]
        rintro ⟨_, fds, hrest, _, hfDig, _⟩ hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · simp
        · rw [hrest] at hmem; simp only [List.mem_append] at hmem
          rcases hmem with h | h
          · exact Or.inl (hfDig x h)
          · exact Or.inr (Or.inr h)
      · have hbn : (b == 46) = false := beq_false_of_ne hb
        simp only [RfcFracPartSpec, hbn, Bool.false_eq_true, ↓reduceIte]
        rintro ⟨_, rfl⟩ hmem; exact Or.inr (Or.inr hmem)
  have h_zone : ∀ {r5'}, RfcZonePartSpec r5' offsetSec → x ∈ r5' → isDigit x = true ∨ x = 90 ∨ x = 43 ∨ x = 45 ∨ x = 58 := by
    intro r5'
    cases r5' with
    | nil => intro _ h; simp at h
    | cons b rest =>
      by_cases hz : b = 90
      · subst hz
        simp only [RfcZonePartSpec, beq_self_eq_true, ↓reduceIte]
        rintro ⟨rfl, _⟩ hmem
        simp only [List.mem_singleton] at hmem
        subst hmem; simp
      · have hzn : (b == 90) = false := beq_false_of_ne hz
        simp only [RfcZonePartSpec, hzn, Bool.false_eq_true, ↓reduceIte]
        by_cases hsign : (b == 43 || b == 45) = true
        · simp only [hsign, ↓reduceIte]
          rintro ⟨oh, om, r5a, ⟨ohDs, hoh, _, hohDig, _⟩, hom, _⟩ hmem
          have hbor : b = 43 ∨ b = 45 := by
            rcases Bool.or_eq_true _ _ |>.mp hsign with h43 | h45
            · left; exact beq_iff_eq.mp h43
            · right; exact beq_iff_eq.mp h45
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · rcases hbor with rfl | rfl <;> simp
          · rw [hoh] at hmem; simp only [List.mem_append] at hmem
            rcases hmem with h | h
            · exact Or.inl (hohDig x h)
            · cases hr5a_eq : r5a with
              | nil => rw [hr5a_eq] at h; simp at h
              | cons c cs =>
                rw [hr5a_eq] at h hom
                by_cases hc : c = 58
                · subst hc
                  simp only [beq_self_eq_true, ↓reduceIte] at hom
                  simp only [List.mem_cons] at h
                  rcases h with rfl | h
                  · simp
                  · rcases hom with ⟨omDs, homEq, _, homDig, _⟩
                    rw [homEq, List.append_nil] at h
                    exact Or.inl (homDig x h)
                · have hcf : (c == 58) = false := beq_false_of_ne hc
                  simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hom
                  cases hd : isDigit c with
                  | true =>
                    simp only [hd, ↓reduceIte] at hom
                    rcases hom with ⟨omDs, homEq, _, homDig, _⟩
                    rw [homEq, List.append_nil] at h
                    exact Or.inl (homDig x h)
                  | false =>
                    simp only [hd, Bool.false_eq_true, ↓reduceIte] at hom
        · simp only [Bool.eq_false_iff.mpr hsign, Bool.false_eq_true, ↓reduceIte]
          intro hf; exact False.elim hf
  rw [hbs] at hx; simp only [List.mem_append, List.mem_cons] at hx
  rcases hx with h1 | h1 | h1
  · exact Or.inl (hyDig x h1)
  · subst h1; simp
  · rw [hr1] at h1; simp only [List.mem_append, List.mem_cons] at h1
    rcases h1 with h2 | h2 | h2
    · exact Or.inl (hmDig x h2)
    · subst h2; simp
    · rw [hr2] at h2; simp only [List.mem_append] at h2
      rcases h2 with h3 | h3
      · exact Or.inl (hdDig x h3)
      · rcases h_time htime h3 with h4 | h4 | h4 | h4 | h4
        · exact Or.inl h4
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
        · exact Or.inr (Or.inr (Or.inl h4))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · rcases h_frac hfrac h4 with h5 | h5 | h5
          · exact Or.inl h5
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
          · rcases h_zone hzone h5 with h6 | h6 | h6 | h6 | h6
            · exact Or.inl h6
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))))
            · exact Or.inr (Or.inl h6)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))

theorem rfc_contains_dash_and_no_slash {bs : List UInt8} {t : Int}
    (h : RfcDeclarativeSpec bs t) : (45 : UInt8) ∈ bs ∧ (47 : UInt8) ∉ bs := by
  constructor
  · rcases h with ⟨_, _, _, _, _, _, _, _, _, _, r1, _, _, _, _, ⟨yDs, hbs, _⟩, _⟩
    rw [hbs]; simp
  · intro h47
    rcases rfc_byte_mem_allowed h 47 h47 with hd | h45 | h84 | h32 | h58 | h46 | h90 | h43
    · revert hd; decide
    · revert h45; decide
    · revert h84; decide
    · revert h32; decide
    · revert h58; decide
    · revert h46; decide
    · revert h90; decide
    · revert h43; decide

theorem dayFirst_contains_slash_no_dash {bs : List UInt8} {t : Int}
    (h : DayFirstDeclarativeSpec bs t) : (47 : UInt8) ∈ bs ∧ (45 : UInt8) ∉ bs := by
  rcases h with ⟨_, pre, core, post, stamp, zOpt, bEnd, d, m, y, hr, mn, r1, r2, r3, r3', r4, r5,
    hpre, hpost, hbs, _, _, hzOpt, hcore, _, hc1, hc2, hc3, hr3', _, hr3_eq, hc4, hc5, hbEnd, _⟩
  have hslash : (47 : UInt8) ∈ bs := by
    rcases hc1 with ⟨bks, ds, _, hstamp, _⟩
    rw [hbs, hcore, hstamp]; simp
  have hno_dash : (45 : UInt8) ∉ bs := by
    have hws_nd : ∀ xs, AllWs xs → (45 : UInt8) ∉ xs := fun xs hxs hm => by
      have := hxs 45 hm; revert this; decide
    have hbk_nd : ∀ xs, AllBlanks xs → (45 : UInt8) ∉ xs := fun xs hxs hm => by
      have := hxs 45 hm; revert this; decide
    have hdg_nd : ∀ xs, AllDigits xs → (45 : UInt8) ∉ xs := fun xs hxs hm =>
      (allDigits_mem_ne hxs 45 hm).2 rfl
    have hz_nd : (45 : UInt8) ∉ zOpt := by
      rcases hzOpt with rfl | rfl
      · simp
      · decide
    intro hm
    rw [hbs] at hm; simp only [List.append_assoc, List.mem_append] at hm
    rcases hm with h | h | h
    · exact hws_nd pre hpre h
    · rw [hcore] at h; simp only [List.mem_append] at h
      rcases h with h | h
      · rcases hc1 with ⟨b1, d1, hb1, hs1, _, _, hd1, _⟩
        rw [hs1] at h; simp only [List.append_assoc, List.mem_append, List.mem_cons] at h
        rcases h with h | h | h | h
        · exact hbk_nd b1 hb1 h
        · exact hdg_nd d1 hd1 h
        · exact (by decide : (45 : UInt8) ≠ 47) h
        · rcases hc2 with ⟨b2, d2, hb2, hs2, _, _, hd2, _⟩
          rw [hs2] at h; simp only [List.append_assoc, List.mem_append, List.mem_cons] at h
          rcases h with h | h | h | h
          · exact hbk_nd b2 hb2 h
          · exact hdg_nd d2 hd2 h
          · exact (by decide : (45 : UInt8) ≠ 47) h
          · rcases hc3 with ⟨b3, d3, hb3, hs3, _, _, hd3, _⟩
            rw [hs3] at h; simp only [List.append_assoc, List.mem_append] at h
            rcases h with h | h | h
            · exact hbk_nd b3 hb3 h
            · exact hdg_nd d3 hd3 h
            · rw [hr3_eq] at h; simp only [List.mem_append] at h
              rcases h with h | h
              · exact hbk_nd r3' hr3' h
              · rcases hc4 with ⟨b4, d4, hb4, hs4, _, _, hd4, _⟩
                rw [hs4] at h; simp only [List.append_assoc, List.mem_append, List.mem_cons] at h
                rcases h with h | h | h | h
                · exact hbk_nd b4 hb4 h
                · exact hdg_nd d4 hd4 h
                · exact (by decide : (45 : UInt8) ≠ 58) h
                · rcases hc5 with ⟨b5, d5, hb5, hs5, _, _, hd5, _⟩
                  rw [hs5] at h; simp only [List.append_assoc, List.mem_append] at h
                  rcases h with h | h | h
                  · exact hbk_nd b5 hb5 h
                  · exact hdg_nd d5 hd5 h
                  · exact hbk_nd bEnd hbEnd h
      · exact hz_nd h
    · exact hws_nd post hpost h
  exact ⟨hslash, hno_dash⟩

theorem clock_no_slash_no_dash {bs : List UInt8} {t : Int}
    (h : ClockDeclarativeSpec bs t) : (47 : UInt8) ∉ bs ∧ (45 : UInt8) ∉ bs := by
  rcases h with ⟨_, pre, core, post, hDs, mDs, hr, mn, sc, hpre, hpost, hbs, _, _,
    ⟨_, _, hhDig, _⟩, ⟨_, _, hmDig, _⟩, hparts, _⟩
  have hws_ok : ∀ xs, AllWs xs → (47 : UInt8) ∉ xs ∧ (45 : UInt8) ∉ xs := fun xs hxs =>
    ⟨fun hm => by have := hxs 47 hm; revert this; decide,
     fun hm => by have := hxs 45 hm; revert this; decide⟩
  have hdg_ok : ∀ xs, AllDigits xs → (47 : UInt8) ∉ xs ∧ (45 : UInt8) ∉ xs := fun xs hxs =>
    ⟨fun hm => (allDigits_mem_ne hxs 47 hm).1 rfl,
     fun hm => (allDigits_mem_ne hxs 45 hm).2 rfl⟩
  have hcore_ok : (47 : UInt8) ∉ core ∧ (45 : UInt8) ∉ core := by
    rcases hparts with ⟨hc, _⟩ | ⟨sDs, hc, ⟨_, _, hsDig, _⟩⟩
    · rw [hc]
      constructor <;> intro hm <;>
        simp only [List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm <;>
        rcases hm with h | h | h
      · exact (hdg_ok hDs hhDig).1 h
      · exact (by decide : (47 : UInt8) ≠ 58) h
      · exact (hdg_ok mDs hmDig).1 h
      · exact (hdg_ok hDs hhDig).2 h
      · exact (by decide : (45 : UInt8) ≠ 58) h
      · exact (hdg_ok mDs hmDig).2 h
    · rw [hc]
      constructor <;> intro hm <;>
        simp only [List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm <;>
        rcases hm with h | h | h | h | h
      · exact (hdg_ok hDs hhDig).1 h
      · exact (by decide : (47 : UInt8) ≠ 58) h
      · exact (hdg_ok mDs hmDig).1 h
      · exact (by decide : (47 : UInt8) ≠ 58) h
      · exact (hdg_ok sDs hsDig).1 h
      · exact (hdg_ok hDs hhDig).2 h
      · exact (by decide : (45 : UInt8) ≠ 58) h
      · exact (hdg_ok mDs hmDig).2 h
      · exact (by decide : (45 : UInt8) ≠ 58) h
      · exact (hdg_ok sDs hsDig).2 h
  constructor <;> intro hm <;> rw [hbs] at hm <;>
    simp only [List.append_assoc, List.mem_append] at hm <;> rcases hm with h | h | h
  · exact (hws_ok pre hpre).1 h
  · exact hcore_ok.1 h
  · exact (hws_ok post hpost).1 h
  · exact (hws_ok pre hpre).2 h
  · exact hcore_ok.2 h
  · exact (hws_ok post hpost).2 h

theorem parseAcceptedStampTime_disjoint_subparsers (bs : List UInt8) :
    (∀ t1 t2, readDayFirstStampTime bs = some t1 → parseStampTextAsTime bs = some t2 → False) ∧
    (∀ t1 t2, readDayFirstStampTime bs = some t1 → readClockStampTime bs = some t2 → False) ∧
    (∀ t1 t2, parseStampTextAsTime bs = some t1 → readClockStampTime bs = some t2 → False) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t1 t2 h1 h2
    have hdf := dayFirst_contains_slash_no_dash (readDayFirstStampTime_sound h1)
    have hrfc := rfc_contains_dash_and_no_slash (parseStampTextAsTime_sound h2)
    exact hrfc.2 hdf.1
  · intro t1 t2 h1 h2
    have hdf := dayFirst_contains_slash_no_dash (readDayFirstStampTime_sound h1)
    have hclk := clock_no_slash_no_dash (readClockStampTime_sound h2)
    exact hclk.1 hdf.1
  · intro t1 t2 h1 h2
    have hrfc := rfc_contains_dash_and_no_slash (parseStampTextAsTime_sound h1)
    have hclk := clock_no_slash_no_dash (readClockStampTime_sound h2)
    exact hclk.2 hrfc.1

theorem parseAcceptedStampTime_sound {bs : List UInt8} {t : Int}
    (h : parseAcceptedStampTime bs = some t) : AcceptedDeclarativeSpec bs t := by
  simp only [parseAcceptedStampTime] at h
  cases h1 : readDayFirstStampTime bs with
  | some t1 =>
    rw [h1] at h; cases h
    exact Or.inl (readDayFirstStampTime_sound h1)
  | none =>
    rw [h1] at h
    cases h2 : parseStampTextAsTime bs with
    | some t2 =>
      rw [h2] at h; cases h
      exact Or.inr (Or.inl (parseStampTextAsTime_sound h2))
    | none =>
      rw [h2] at h
      exact Or.inr (Or.inr (readClockStampTime_sound h))

theorem parseAcceptedStampTime_complete {bs : List UInt8} {t : Int}
    (hs : AcceptedDeclarativeSpec bs t) : parseAcceptedStampTime bs = some t := by
  have hdis := parseAcceptedStampTime_disjoint_subparsers bs
  simp only [parseAcceptedStampTime]
  rcases hs with hdf | hrfc | hclk
  · rw [readDayFirstStampTime_complete hdf]
  · have h1 : readDayFirstStampTime bs = none := by
      cases hopt : readDayFirstStampTime bs with
      | none => rfl
      | some t1 => exfalso; exact hdis.1 t1 t hopt (parseStampTextAsTime_complete hrfc)
    rw [h1, parseStampTextAsTime_complete hrfc]
  · have h1 : readDayFirstStampTime bs = none := by
      cases hopt : readDayFirstStampTime bs with
      | none => rfl
      | some t1 => exfalso; exact hdis.2.1 t1 t hopt (readClockStampTime_complete hclk)
    have h2 : parseStampTextAsTime bs = none := by
      cases hopt : parseStampTextAsTime bs with
      | none => rfl
      | some t2 => exfalso; exact hdis.2.2 t2 t hopt (readClockStampTime_complete hclk)
    rw [h1, h2, readClockStampTime_complete hclk]

theorem parseAcceptedStampTime_output_bounds {bs : List UInt8} {t : Int}
    (h : parseAcceptedStampTime bs = some t) :
    -62167305600000000 ≤ t ∧ t ≤ 253408348740000000 ∧ c3LongMin ≤ t ∧ t ≤ c3LongMax := by
  simp only [parseAcceptedStampTime] at h
  cases h1 : readDayFirstStampTime bs with
  | some t1 =>
    rw [h1] at h; cases h
    have hb := readDayFirstStampTime_output_bounds h1
    simp only [c3LongMin, c3LongMax] at *; omega
  | none =>
    rw [h1] at h
    cases h2 : parseStampTextAsTime bs with
    | some t2 =>
      rw [h2] at h; cases h
      exact parseStampTextAsTime_output_bounds h2
    | none =>
      rw [h2] at h
      have hb := readClockStampTime_output_bounds h
      simp only [c3LongMin, c3LongMax] at *; omega

/-- Ambiguity / silent-UTC property: timezone-less stamps (`"2024-01-01T12:00:00"`,
    `"2024-01-01"`) are silently interpreted as UTC (`+00:00` / `Z`). -/
theorem parseStampTextAsTime_timezone_less_is_silent_utc :
    parseStampTextAsTime [50,48,50,52,45,48,49,45,48,49,84,49,50,58,48,48,58,48,48] =
      parseStampTextAsTime [50,48,50,52,45,48,49,45,48,49,84,49,50,58,48,48,58,48,48,90] ∧
    parseStampTextAsTime [50,48,50,52,45,48,49,45,48,49] =
      parseStampTextAsTime [50,48,50,52,45,48,49,45,48,49,90] := by
  constructor <;> decide

/-- Day-first Z-indifference: `read_the_time_from_the_day_first_stamp_text` strips a single
    trailing `'Z'` before parsing and produces identical output with or without `'Z'`. -/
theorem readDayFirstStampTime_ignores_trailing_Z :
    readDayFirstStampTime [50,57,47,48,50,47,50,48,50,52,32,49,50,58,51,48,90] =
      readDayFirstStampTime [50,57,47,48,50,47,50,48,50,52,32,49,50,58,51,48] ∧
    readDayFirstStampTime [50,57,47,48,50,47,50,48,50,52,32,49,50,58,51,48,90] ≠ none := by
  constructor <;> decide

/-- Clock epoch-day collision: clock-only inputs (`"12:30:00"`) produce `1970-01-01`
    microseconds matching `"1970-01-01T12:30:00Z"`. -/
theorem readClockStampTime_collides_with_epoch_date :
    readClockStampTime [49,50,58,51,48,58,48,48] =
      parseStampTextAsTime [49,57,55,48,45,48,49,45,48,49,84,49,50,58,51,48,58,48,48,90] := by
  decide

/-- Non-injectivity witnesses across RFC parser laxities: leap seconds (`:60`), timezone
    offsets, omitted zone/seconds/space separator, >6-digit fractional truncation, and
    date-only with `'Z'`. -/
theorem parseStampTextAsTime_non_injective :
    parseStampTextAsTime [50,48,50,52,45,48,49,45,48,49,84,48,48,58,48,48,58,54,48,90] =
      parseStampTextAsTime [50,48,50,52,45,48,49,45,48,49,84,48,48,58,48,49,58,48,48,90] ∧
    parseStampTextAsTime [50,48,50,52,45,48,49,45,48,49,84,49,50,58,48,48,58,48,48,43,48,50,58,48,48] =
      parseStampTextAsTime [50,48,50,52,45,48,49,45,48,49,84,49,48,58,48,48,58,48,48,90] ∧
    parseStampTextAsTime [50,48,50,52,45,48,49,45,48,49,84,49,50,58,51,48] =
      parseStampTextAsTime [50,48,50,52,45,48,49,45,48,49,32,49,50,58,51,48,58,48,48,90] ∧
    parseStampTextAsTime [50,48,50,52,45,48,49,45,48,49,84,49,50,58,48,48,58,48,48,46,49,50,51,52,53,54,48,90] =
      parseStampTextAsTime [50,48,50,52,45,48,49,45,48,49,84,49,50,58,48,48,58,48,48,46,49,50,51,52,53,54,57,90] ∧
    parseStampTextAsTime [50,48,50,52,45,48,49,45,48,49,90] =
      parseStampTextAsTime [50,48,50,52,45,48,49,45,48,49,84,48,48,58,48,48,58,48,48,43,48,48,58,48,48] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem parseAcceptedStampTime_rejects_nul_byte {bs : List UInt8} (hnul : (0 : UInt8) ∈ bs) :
    parseAcceptedStampTime bs = none := by
  have hdig_nz : ∀ xs, AllDigits xs → (0 : UInt8) ∉ xs := fun xs hxs hm => by
    have := hxs 0 hm; revert this; decide
  have hws_nz : ∀ xs, AllWs xs → (0 : UInt8) ∉ xs := fun xs hxs hm => by
    have := hxs 0 hm; revert this; decide
  have hbk_nz : ∀ xs, AllBlanks xs → (0 : UInt8) ∉ xs := fun xs hxs hm => by
    have := hxs 0 hm; revert this; decide
  cases hres : parseAcceptedStampTime bs with
  | none => rfl
  | some t =>
    exfalso
    rcases parseAcceptedStampTime_sound hres with hdf | hrfc | hclk
    · rcases hdf with ⟨_, pre, core, post, stamp, zOpt, bEnd, d, m, y, hr, mn, r1, r2, r3, r3', r4, r5,
        hpre, hpost, hbs, _, _, hzOpt, hcore, _, hc1, hc2, hc3, hr3', _, hr3_eq, hc4, hc5, hbEnd, _⟩
      rw [hbs] at hnul; simp only [List.append_assoc, List.mem_append] at hnul
      rcases hnul with h | h | h
      · exact hws_nz pre hpre h
      · rw [hcore] at h; simp only [List.mem_append] at h
        rcases h with h | h
        · rcases hc1 with ⟨b1, d1, hb1, hs1, _, _, hd1, _⟩
          rw [hs1] at h; simp only [List.append_assoc, List.mem_append, List.mem_cons] at h
          rcases h with h | h | h | h
          · exact hbk_nz b1 hb1 h
          · exact hdig_nz d1 hd1 h
          · revert h; decide
          · rcases hc2 with ⟨b2, d2, hb2, hs2, _, _, hd2, _⟩
            rw [hs2] at h; simp only [List.append_assoc, List.mem_append, List.mem_cons] at h
            rcases h with h | h | h | h
            · exact hbk_nz b2 hb2 h
            · exact hdig_nz d2 hd2 h
            · revert h; decide
            · rcases hc3 with ⟨b3, d3, hb3, hs3, _, _, hd3, _⟩
              rw [hs3] at h; simp only [List.append_assoc, List.mem_append] at h
              rcases h with h | h | h
              · exact hbk_nz b3 hb3 h
              · exact hdig_nz d3 hd3 h
              · rw [hr3_eq] at h; simp only [List.mem_append] at h
                rcases h with h | h
                · exact hbk_nz r3' hr3' h
                · rcases hc4 with ⟨b4, d4, hb4, hs4, _, _, hd4, _⟩
                  rw [hs4] at h; simp only [List.append_assoc, List.mem_append, List.mem_cons] at h
                  rcases h with h | h | h | h
                  · exact hbk_nz b4 hb4 h
                  · exact hdig_nz d4 hd4 h
                  · revert h; decide
                  · rcases hc5 with ⟨b5, d5, hb5, hs5, _, _, hd5, _⟩
                    rw [hs5] at h; simp only [List.append_assoc, List.mem_append] at h
                    rcases h with h | h | h
                    · exact hbk_nz b5 hb5 h
                    · exact hdig_nz d5 hd5 h
                    · exact hbk_nz bEnd hbEnd h
        · rcases hzOpt with rfl | rfl
          · simp at h
          · simp at h
      · exact hws_nz post hpost h
    · have hmem := rfc_byte_mem_allowed hrfc 0 hnul
      rcases hmem with hd | h45 | h84 | h32 | h58 | h46 | h90 | h43
      · revert hd; decide
      · revert h45; decide
      · revert h84; decide
      · revert h32; decide
      · revert h58; decide
      · revert h46; decide
      · revert h90; decide
      · revert h43; decide
    · rcases hclk with ⟨_, pre, core, post, hDs, mDs, hr, mn, sc, hpre, hpost, hbs, _, _,
        ⟨_, _, hhDig, _⟩, ⟨_, _, hmDig, _⟩, hparts, _⟩
      rw [hbs] at hnul; simp only [List.append_assoc, List.mem_append] at hnul
      rcases hnul with h | h | h
      · exact hws_nz pre hpre h
      · rcases hparts with ⟨hc, _⟩ | ⟨sDs, hc, ⟨_, _, hsDig, _⟩⟩
        · rw [hc] at h; simp only [List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h
          · exact hdig_nz hDs hhDig h
          · revert h; decide
          · exact hdig_nz mDs hmDig h
        · rw [hc] at h; simp only [List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h | h | h
          · exact hdig_nz hDs hhDig h
          · revert h; decide
          · exact hdig_nz mDs hmDig h
          · revert h; decide
          · exact hdig_nz sDs hsDig h
      · exact hws_nz post hpost h

-- ============================================================================
-- 4. Vectors (curated adversarial + bounded exhaustive enumeration)
-- ============================================================================

structure StampVector where
  inputBytes : List UInt8
  expected : Option Int

def mkRfcVector (s : String) : StampVector :=
  let bs := bytesOf s
  { inputBytes := bs, expected := parseStampTextAsTime bs }

def mkDayFirstVector (s : String) : StampVector :=
  let bs := bytesOf s
  { inputBytes := bs, expected := readDayFirstStampTime bs }

def mkClockVector (s : String) : StampVector :=
  let bs := bytesOf s
  { inputBytes := bs, expected := readClockStampTime bs }

def mkAcceptedVector (s : String) : StampVector :=
  let bs := bytesOf s
  { inputBytes := bs, expected := parseAcceptedStampTime bs }

def curatedRfcInputs : List String :=
  [ "",
    "1970-01-01",
    "1970-01-01T00:00:00Z",
    "1970-01-01 00:00:00",
    "1969-12-31T23:59:59Z",
    "0000-01-01T00:00:00Z",
    "0000-02-29T00:00:00Z",
    "9999-12-31T23:59:59Z",
    "10000-01-01",
    "02024-01-01",
    "00000-01-01",
    "2024-02-29T12:30:45.123456Z",
    "2000-02-29T00:00:00Z",
    "1900-02-29T00:00:00Z",
    "2100-02-29T00:00:00Z",
    "2023-02-29T00:00:00Z",
    "2024-00-01",
    "2024-13-01",
    "2024-04-31",
    "2024-06-31",
    "2024-09-31",
    "2024-11-31",
    "2024-01-32",
    "2024-01-00",
    "2024-01-01T23:59:59Z",
    "2024-01-01T23:59:60Z",
    "2024-01-01T23:59:61Z",
    "2024-01-01T24:00:00Z",
    "2024-01-01T12:60:00Z",
    "2024-01-01T12:30",
    "2024-01-01T12:30Z",
    "2024-01-01T12:30+03:00",
    "2024-01-01T12:30:45.1Z",
    "2024-01-01T12:30:45.12Z",
    "2024-01-01T12:30:45.123Z",
    "2024-01-01T12:30:45.1234Z",
    "2024-01-01T12:30:45.12345Z",
    "2024-01-01T12:30:45.123456Z",
    "2024-01-01T12:30:45.1234569Z",
    "2024-01-01T12:30:45.000000Z",
    "2024-01-01T12:30:45.Z",
    "2024-01-01T12:30:45.",
    "2024-01-01.5",
    "2024-01-01Z",
    "2024-01-01+02:00",
    "2024-01-01-03:00",
    "2024-01-01T12:00:00+00:00",
    "2024-01-01T12:00:00-00:00",
    "2024-01-01T12:00:00+23:59",
    "2024-01-01T12:00:00-23:59",
    "2024-01-01T12:00:00+24:00",
    "2024-01-01T12:00:00-24:00",
    "2024-01-01T12:00:00+00:60",
    "2024-01-01T12:00:00-00:60",
    "2024-01-01T12:00:00+03",
    "2024-01-01T12:00:00-03",
    "2024-01-01T12:00:00+0230",
    "2024-01-01t12:00:00z",
    "2024-01-01T12:00:00z",
    "2024-99999999999999999999-01",
    "2024-01-99999999999999999999",
    "2024-01-01T99999999999999999999:00",
    "2024-01-01T00:99999999999999999999",
    "2024-01-01T00:00:99999999999999999999",
    "2024-01-01T00:00:00+99999999999999999999:00",
    "2024-01-01T00:00:00+00:99999999999999999999",
    "2024-9223372036854775808-01",
    "2024-00000000000000000001-01",
    "-01-01",
    "2024--01",
    "2024-01-",
    "2024-01-01T:00",
    "2024-01-01T12:",
    "2024-01-01T12:30:",
    "2024-01-01+",
    "2024-01-01-",
    "2024-01-01+:30",
    "2024-01-01+05:",
    "2024-01-01T00:00:00Z!",
    " 2024-01-01",
    "+2024-01-01",
    "-2024-01-01",
    "NaN",
    "Infinity",
    "0x7b-01-01",
    "24-1-1",
    "2024-1-2T3:4:5Z",
    "0000-01-01T00:00:00+23:59",
    "9999-12-31T23:59:59-23:59",
    "1970-01-01T00:00:00.000001-00:01",
    "2024-01-01T23:59:60.999999+23:59",
    "2024-01-01T12:30:45+03:0",
    "2024-01-01T12:30:45+03:",
    "2024-01-01T12:30:45+00:00Z",
    "2024-01-01T12:30:45Z+00:00",
    "2024-01-01T12:30:45.123.456Z",
    "2024-01-01T12:30:45.99999999999999999999999Z",
    "2024-01-9223372036854775808",
    "2024-01-01T9223372036854775808:00",
    "2024-01-01T00:9223372036854775808",
    "2024-01-01T00:00:9223372036854775808",
    "2024-01-01T00:00:00+9223372036854775808:00",
    "2024-01-01T00:00:00+00:9223372036854775808"
  ]

def rfcGridStrings : List String :=
  let dates := ["2024-02-29", "2023-02-29", "2024-04-30", "2024-04-31"]
  let times := ["", "T12:30", "T23:59:60", "T24:00:00"]
  let fracs := ["", ".5", ".1234567"]
  let zones := ["", "Z", "+03:00", "-23:59", "+24:00", "+00:60"]
  dates.flatMap fun d =>
    times.flatMap fun tm =>
      fracs.flatMap fun fr =>
        zones.map fun z => d ++ tm ++ fr ++ z

def curatedRfcVectors : List StampVector :=
  (curatedRfcInputs ++ rfcGridStrings).map mkRfcVector ++
  [ { inputBytes := bytesOf "2024-01-01" ++ [0], expected := parseStampTextAsTime (bytesOf "2024-01-01" ++ [0]) },
    { inputBytes := [0] ++ bytesOf "2024-01-01", expected := parseStampTextAsTime ([0] ++ bytesOf "2024-01-01") },
    { inputBytes := bytesOf "2024" ++ [0] ++ bytesOf "-01-01", expected := parseStampTextAsTime (bytesOf "2024" ++ [0] ++ bytesOf "-01-01") } ]

def curatedDayFirstInputs : List String :=
  [ "",
    " \t\n\r\x0b\x0c",
    "Z",
    "   Z   ",
    "01/01/1970 00:00",
    "29/02/2024 12:30",
    "29/02/2024 12:30Z",
    "  15/06/2025 09:05  ",
    "\t\n 01/02/2024\t 12:30Z\r\n",
    "01/02/202412:30",
    "01/ 02/ 2024 12: 30 Z",
    "1/2/2024 3:4",
    "01/02/24 12:30",
    "01/02/0000 00:00",
    "29/02/0000 00:00",
    "29/02/2000 23:59",
    "29/02/1900 12:00",
    "29/02/2023 12:30",
    "31/04/2024 12:30",
    "00/01/2024 12:30",
    "01/00/2024 12:30",
    "01/13/2024 12:30",
    "01/02/2024 24:00",
    "01/02/2024 12:60",
    "01/02/2024 12:30:00",
    "01/02/2024 12:30ZZ",
    "01/02/10000 12:30",
    "001/02/2024 12:30",
    "01/002/2024 12:30",
    "01/02/2024",
    "01-02-2024 12:30",
    "01/02/2024 12:30x",
    "01/02/2024\n12:30",
    "31/12/9999 23:59Z",
    "01/02/2024\x0b 12:30",
    "01/02/2024\x0c 12:30",
    "01/02/2024 12:30   Z",
    "01/02/2024 12:30Z   ",
    "01/02/2024 12:30+02:00",
    "01/02/2024 12:30.5"
  ]

def dayFirstGridStrings : List String :=
  let days := ["01", "29", "31"]
  let months := ["02", "04", "13"]
  let years := ["2024", "2023", "2000"]
  let seps := [" ", ""]
  let times := ["12:30", "24:00", "23:59"]
  let sufs := ["", "Z", "ZZ"]
  days.flatMap fun d =>
    months.flatMap fun m =>
      years.flatMap fun y =>
        seps.flatMap fun sp =>
          times.flatMap fun tm =>
            sufs.map fun sf => d ++ "/" ++ m ++ "/" ++ y ++ sp ++ tm ++ sf

def curatedDayFirstVectors : List StampVector :=
  (curatedDayFirstInputs ++ dayFirstGridStrings).map mkDayFirstVector ++
  [ { inputBytes := bytesOf "01/01/2024 12:00" ++ [0], expected := readDayFirstStampTime (bytesOf "01/01/2024 12:00" ++ [0]) } ]

def curatedClockInputs : List String :=
  [ "",
    "  \t\n ",
    "00:00",
    "00:00:00",
    "23:59",
    "23:59:59",
    "24:00",
    "24:00:00",
    "24:01",
    "24:00:01",
    "24:01:00",
    "25:00",
    "12:60",
    "12:00:60",
    "9:5",
    "9:5:1",
    "  08:30:15 \n",
    "12:30:45Z",
    "012:30",
    "12:030",
    "12:30:045",
    ":30",
    "12:",
    "12::30",
    "12:30:",
    "12:30:45:00",
    "12",
    "+12:30",
    "-12:30",
    "12: 30",
    "0x:00",
    "00:0b",
    "\x0b12:30\x0c",
    "24:0",
    "24:0:0",
    "23:59:60",
    "12 :30"
  ]

def clockGridStrings : List String :=
  let hours := ["00", "9", "23", "24", "25", "123", ""]
  let mins := ["00", "01", "59", "60"]
  let secs := ["", ":00", ":01", ":59", ":60", ":0a"]
  hours.flatMap fun h =>
    mins.flatMap fun m =>
      secs.map fun s => h ++ ":" ++ m ++ s

def curatedClockVectors : List StampVector :=
  (curatedClockInputs ++ clockGridStrings).map mkClockVector ++
  [ { inputBytes := bytesOf "12:00" ++ [0], expected := readClockStampTime (bytesOf "12:00" ++ [0]) } ]

def smallAlphabet : List UInt8 := [48, 45, 47, 58, 90, 32]

def exhaustive3ByteStrings : List (List UInt8) :=
  smallAlphabet.flatMap fun a =>
    smallAlphabet.flatMap fun b =>
      smallAlphabet.map fun c => [a, b, c]

def curatedAcceptedInputs : List String :=
  [ "",
    "1970-01-01T00:00:00Z",
    "2024-02-29T12:30:45.123456Z",
    "29/02/2024 12:30",
    "29/02/2024 12:30Z",
    "14:30",
    "14:30:59",
    "24:00",
    "24:00:00",
    "24:01",
    "2024/01/01 12:00",
    "bad",
    "2024-99999999999999999999-01",
    "10000-01-01",
    "01/02/2024 12:30:45",
    "12/31/2024 12:30",
    "01-02-2024 12:30",
    " 1970-01-01T00:00:00Z",
    "1970-01-01T00:00:00Z "
  ]

def curatedAcceptedVectors : List StampVector :=
  curatedAcceptedInputs.map mkAcceptedVector ++
  (exhaustive3ByteStrings.map fun bs => { inputBytes := bs, expected := parseAcceptedStampTime bs }) ++
  [ { inputBytes := bytesOf "12:30" ++ [0], expected := parseAcceptedStampTime (bytesOf "12:30" ++ [0]) },
    { inputBytes := bytesOf "2024-01-01" ++ [0], expected := parseAcceptedStampTime (bytesOf "2024-01-01" ++ [0]) } ]

-- ============================================================================
-- 5. Generated C3 Conformance Tests
-- ============================================================================

def emitVectorLiteral (v : StampVector) : String :=
  let ok := match v.expected with | some _ => true | none => false
  let tm := match v.expected with | some t => t | none => 0
  "{ .input_text = " ++ c3Bytes v.inputBytes ++
    ", .expected_ok = " ++ c3Bool ok ++
    ", .expected_time = " ++ c3Long tm ++ " }"

def emitVectorArray (name : String) (vs : List StampVector) : String :=
  "const LeanStampsVector[*] " ++ name ++ " = {\n\t" ++
    String.intercalate ",\n\t" (vs.map emitVectorLiteral) ++ "\n};\n"

def emitTestFn (fnName arrName c3Call tag : String) : String :=
  "fn void " ++ fnName ++ "() @test\n" ++
  "{\n" ++
  "\tforeach (idx, vec : " ++ arrName ++ ")\n" ++
  "\t{\n" ++
  "\t\tTime? actual = " ++ c3Call ++ "(vec.input_text);\n" ++
  "\t\tif (vec.expected_ok)\n" ++
  "\t\t{\n" ++
  "\t\t\tif (try actual_time = actual)\n" ++
  "\t\t\t{\n" ++
  "\t\t\t\tassert((long)actual_time == vec.expected_time, \"" ++ tag ++ " vector %d time mismatch\", idx);\n" ++
  "\t\t\t}\n" ++
  "\t\t\telse\n" ++
  "\t\t\t{\n" ++
  "\t\t\t\tassert(false, \"" ++ tag ++ " vector %d expected ok\", idx);\n" ++
  "\t\t\t}\n" ++
  "\t\t}\n" ++
  "\t\telse\n" ++
  "\t\t{\n" ++
  "\t\t\tassert(@catch(actual) == JSON_FIELD_NOT_FOUND, \"" ++ tag ++ " vector %d expected reject\", idx);\n" ++
  "\t\t}\n" ++
  "\t}\n" ++
  "}\n"

def generatedC3Source : String :=
  "module json_c3;\n\n" ++
  "import std::time;\n\n" ++
  "struct LeanStampsVector\n" ++
  "{\n" ++
  "\tString input_text;\n" ++
  "\tbool expected_ok;\n" ++
  "\tlong expected_time;\n" ++
  "}\n\n" ++
  emitVectorArray "LEAN_STAMPS_RFC_VECTORS" curatedRfcVectors ++ "\n" ++
  emitVectorArray "LEAN_STAMPS_DAY_FIRST_VECTORS" curatedDayFirstVectors ++ "\n" ++
  emitVectorArray "LEAN_STAMPS_CLOCK_VECTORS" curatedClockVectors ++ "\n" ++
  emitVectorArray "LEAN_STAMPS_ACCEPTED_VECTORS" curatedAcceptedVectors ++ "\n" ++
  emitTestFn "check_lean_stamps_rfc_vectors" "LEAN_STAMPS_RFC_VECTORS" "parse_the_stamp_text_as_time" "rfc" ++ "\n" ++
  emitTestFn "check_lean_stamps_day_first_vectors" "LEAN_STAMPS_DAY_FIRST_VECTORS" "read_the_time_from_the_day_first_stamp_text" "day_first" ++ "\n" ++
  emitTestFn "check_lean_stamps_clock_vectors" "LEAN_STAMPS_CLOCK_VECTORS" "read_the_time_from_the_clock_stamp_text" "clock" ++ "\n" ++
  emitTestFn "check_lean_stamps_accepted_vectors" "LEAN_STAMPS_ACCEPTED_VECTORS" "parse_the_stamp_text_as_accepted_time" "accepted"

def generated : List (String × String) :=
  [("lean_stamps_conformance_test.c3", generatedC3Source)]

end JsonSpec.Stamps
