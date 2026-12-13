import JsonSpec.Emit

namespace JsonSpec.Calendar

def int64Min : Int := -9223372036854775808
def int64Max : Int := 9223372036854775807

def fitsInt64 (x : Int) : Prop := int64Min ≤ x ∧ x ≤ int64Max

def c3Div (a b : Int) : Int := Int.tdiv a b
def c3Mod (a b : Int) : Int := Int.tmod a b

/-! ## 1. Executable Model (mirrors `src/json_from.c3`) -/

def isLeapYear (yearValue : Int) : Bool :=
  (c3Mod yearValue 4 == 0 && c3Mod yearValue 100 != 0) || c3Mod yearValue 400 == 0

structure StampMonthMeta where
  days : Int
  leap : Bool
  deriving DecidableEq, Repr

def stampMonthTable (ordinal : Nat) : Option StampMonthMeta :=
  match ordinal with
  | 0 => some { days := 31, leap := false }
  | 1 => some { days := 28, leap := true }
  | 2 => some { days := 31, leap := false }
  | 3 => some { days := 30, leap := false }
  | 4 => some { days := 31, leap := false }
  | 5 => some { days := 30, leap := false }
  | 6 => some { days := 31, leap := false }
  | 7 => some { days := 31, leap := false }
  | 8 => some { days := 30, leap := false }
  | 9 => some { days := 31, leap := false }
  | 10 => some { days := 30, leap := false }
  | 11 => some { days := 31, leap := false }
  | _ => none

def getTheDaysInTheStampMonth (yearValue monthValue : Int) : Option Int :=
  if monthValue < 1 || monthValue > 12 then
    none
  else
    match stampMonthTable (monthValue - 1).toNat with
    | none => none
    | some month =>
      if month.leap && isLeapYear yearValue then
        some 29
      else
        some month.days

def getTheDaysInTheStampMonthC3 (yearValue monthValue : Int) : Int :=
  (getTheDaysInTheStampMonth yearValue monthValue).getD 0

def isValidStampDate (yearValue monthValue dayValue : Int) : Bool :=
  match getTheDaysInTheStampMonth yearValue monthValue with
  | none => false
  | some maxDays => 1 ≤ dayValue && dayValue ≤ maxDays

def checkTheDayFirstStampNumbers (dayValue monthValue yearValue hourValue minuteValue secondValue : Int) : Bool :=
  if monthValue < 1 || monthValue > 12 then false
  else if hourValue < 0 || hourValue > 23 || minuteValue < 0 || minuteValue > 59 || secondValue < 0 || secondValue > 60 then false
  else isValidStampDate yearValue monthValue dayValue

def countTheDaysSinceTheUnixEpoch (yearValue monthValue dayValue : Int) : Int :=
  let shiftedYear := if monthValue ≤ 2 then yearValue - 1 else yearValue
  let blockNumerator := if shiftedYear < 0 then shiftedYear - 399 else shiftedYear
  let fourHundredYearBlockCount := c3Div blockNumerator 400
  let yearInsideTheBlock := shiftedYear - fourHundredYearBlockCount * 400
  let shiftedMonth := if monthValue > 2 then monthValue - 3 else monthValue + 9
  let dayOfTheYear := c3Div (153 * shiftedMonth + 2) 5 + dayValue - 1
  let dayInsideTheBlock :=
    yearInsideTheBlock * 365 + c3Div yearInsideTheBlock 4 - c3Div yearInsideTheBlock 100 + dayOfTheYear
  fourHundredYearBlockCount * 146097 + dayInsideTheBlock - 719468

def daysSinceEpochToCivil (z : Int) : Int × Int × Int :=
  let z' := z + 719468
  let era := z' / 146097
  let doe := z' - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let yFinal := if m ≤ 2 then y + 1 else y
  (yFinal, m, d)

/-! ## 2. Declarative Proleptic Gregorian Specification -/

def SpecLeapYear (y : Int) : Prop :=
  (400 ∣ y) ∨ ((4 ∣ y) ∧ ¬(100 ∣ y))

def specIsLeapYear (y : Int) : Bool :=
  y % 400 == 0 || (y % 4 == 0 && !(y % 100 == 0))

def specYearDays (y : Int) : Int :=
  if specIsLeapYear y then 366 else 365

def specDaysInMonth (y m : Int) : Option Int :=
  if m == 1 || m == 3 || m == 5 || m == 7 || m == 8 || m == 10 || m == 12 then
    some 31
  else if m == 4 || m == 6 || m == 9 || m == 11 then
    some 30
  else if m == 2 then
    some (if specIsLeapYear y then 29 else 28)
  else
    none

def specValidDate (y m d : Int) : Prop :=
  ∃ dm, specDaysInMonth y m = some dm ∧ 1 ≤ d ∧ d ≤ dm

def specIsValidDate (y m d : Int) : Bool :=
  match specDaysInMonth y m with
  | none => false
  | some dm => 1 ≤ d && d ≤ dm

def specDaysBeforeMonthNat (y : Int) : Nat → Int
  | 0 => 0
  | 1 => 0
  | k + 1 =>
    specDaysBeforeMonthNat y k +
      match specDaysInMonth y (k : Int) with
      | some d => d
      | none => 0

def specDaysBeforeMonth (y m : Int) : Int :=
  specDaysBeforeMonthNat y m.toNat

def specDaysInYearsPos : Nat → Int
  | 0 => 0
  | n + 1 => specDaysInYearsPos n + specYearDays (n : Int)

def specDaysInYearsNeg : Nat → Int
  | 0 => 0
  | n + 1 => specDaysInYearsNeg n + specYearDays (-((n + 1 : Nat) : Int))

def specDaysFromYearZero (y : Int) : Int :=
  if y ≥ 0 then
    specDaysInYearsPos y.toNat
  else
    -specDaysInYearsNeg (-y).toNat

def specDaysSinceUnixEpoch (y m d : Int) : Int :=
  specDaysFromYearZero y + specDaysBeforeMonth y m + (d - 1) - specDaysFromYearZero 1970

/-! ## 3. Algebraic Bridges and Theorems -/

private theorem c3Mod_eq_zero_iff (x d : Int) :
    c3Mod x d = 0 ↔ x % d = 0 := by
  unfold c3Mod
  constructor
  · intro h
    exact Int.emod_eq_zero_of_dvd (Int.dvd_of_tmod_eq_zero h)
  · intro h
    exact Int.tmod_eq_zero_of_dvd (Int.dvd_of_emod_eq_zero h)

private theorem c3Div_eq_ediv_of_nonneg (a b : Int) (ha : 0 ≤ a) :
    c3Div a b = a / b := by
  unfold c3Div
  exact Int.tdiv_eq_ediv_of_nonneg ha

private theorem hinnant_block_div_eq_ediv (s : Int) :
    c3Div (if s < 0 then s - 399 else s) 400 = s / 400 := by
  unfold c3Div
  by_cases hs : s < 0
  · simp only [hs, ↓reduceIte]
    have hpos : 0 ≤ -(s - 399) := by omega
    have h1 : Int.tdiv (s - 399) 400 = -Int.tdiv (-(s - 399)) 400 := by
      have hneg := Int.neg_tdiv (-(s - 399)) 400
      have hdouble : -(-(s - 399)) = s - 399 := by omega
      rw [hdouble] at hneg
      exact hneg
    have h2 : Int.tdiv (-(s - 399)) 400 = (-(s - 399)) / 400 :=
      Int.tdiv_eq_ediv_of_nonneg hpos
    rw [h1, h2]
    omega
  · simp only [hs, ↓reduceIte]
    have hnonneg : 0 ≤ s := by omega
    exact Int.tdiv_eq_ediv_of_nonneg hnonneg

theorem specIsLeapYear_iff_SpecLeapYear (y : Int) :
    specIsLeapYear y = true ↔ SpecLeapYear y := by
  unfold specIsLeapYear SpecLeapYear
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · intro h
    rcases h with h400 | ⟨h4, h100⟩
    · left; exact Int.dvd_of_emod_eq_zero h400
    · right
      refine ⟨Int.dvd_of_emod_eq_zero h4, fun hd => ?_⟩
      have hzero := Int.emod_eq_zero_of_dvd hd
      rw [hzero] at h100
      cases h100
  · intro h
    rcases h with h400 | ⟨h4, h100⟩
    · left; exact Int.emod_eq_zero_of_dvd h400
    · right
      refine ⟨Int.emod_eq_zero_of_dvd h4, ?_⟩
      by_cases hz : y % 100 = 0
      · exact False.elim (h100 (Int.dvd_of_emod_eq_zero hz))
      · exact beq_false_of_ne hz

theorem isLeapYear_eq_spec (y : Int) : isLeapYear y = specIsLeapYear y := by
  unfold isLeapYear specIsLeapYear
  have h4 : (c3Mod y 4 == 0) = (y % 4 == 0) := by
    by_cases hc : c3Mod y 4 = 0
    · have he := (c3Mod_eq_zero_iff y 4).mp hc
      simp [hc, he]
    · have he : y % 4 ≠ 0 := fun h => hc ((c3Mod_eq_zero_iff y 4).mpr h)
      have hb1 : (c3Mod y 4 == 0) = false := beq_false_of_ne hc
      have hb2 : (y % 4 == 0) = false := beq_false_of_ne he
      rw [hb1, hb2]
  have h100 : (c3Mod y 100 != 0) = !(y % 100 == 0) := by
    by_cases hc : c3Mod y 100 = 0
    · have he := (c3Mod_eq_zero_iff y 100).mp hc
      simp [hc, he]
    · have he : y % 100 ≠ 0 := fun h => hc ((c3Mod_eq_zero_iff y 100).mpr h)
      have hb1 : (c3Mod y 100 != 0) = true := bne_iff_ne.mpr hc
      have hb2 : (y % 100 == 0) = false := beq_false_of_ne he
      rw [hb1, hb2]
      rfl
  have h400 : (c3Mod y 400 == 0) = (y % 400 == 0) := by
    by_cases hc : c3Mod y 400 = 0
    · have he := (c3Mod_eq_zero_iff y 400).mp hc
      simp [hc, he]
    · have he : y % 400 ≠ 0 := fun h => hc ((c3Mod_eq_zero_iff y 400).mpr h)
      have hb1 : (c3Mod y 400 == 0) = false := beq_false_of_ne hc
      have hb2 : (y % 400 == 0) = false := beq_false_of_ne he
      rw [hb1, hb2]
  rw [h4, h100, h400]
  cases (y % 4 == 0) <;> cases (y % 100 == 0) <;> cases (y % 400 == 0) <;> rfl

theorem isLeapYear_iff_SpecLeapYear (y : Int) :
    isLeapYear y = true ↔ SpecLeapYear y := by
  rw [isLeapYear_eq_spec, specIsLeapYear_iff_SpecLeapYear]

theorem isLeapYear_periodic_400 (y : Int) : isLeapYear (y + 400) = isLeapYear y := by
  rw [isLeapYear_eq_spec, isLeapYear_eq_spec]
  unfold specIsLeapYear
  have h4 : (y + 400) % 4 = y % 4 := by omega
  have h100 : (y + 400) % 100 = y % 100 := by omega
  have h400 : (y + 400) % 400 = y % 400 := by omega
  rw [h4, h100, h400]

theorem isLeapYear_century_rules (y : Int) :
    ((400 ∣ y) → isLeapYear y = true) ∧
    ((100 ∣ y) → ¬(400 ∣ y) → isLeapYear y = false) ∧
    ((4 ∣ y) → ¬(100 ∣ y) → isLeapYear y = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h400
    exact (isLeapYear_iff_SpecLeapYear y).mpr (Or.inl h400)
  · intro h100 hn400
    cases h : isLeapYear y with
    | false => rfl
    | true =>
      have hs := (isLeapYear_iff_SpecLeapYear y).mp h
      rcases hs with h400 | ⟨_, hn100⟩
      · exact False.elim (hn400 h400)
      · exact False.elim (hn100 h100)
  · intro h4 hn100
    exact (isLeapYear_iff_SpecLeapYear y).mpr (Or.inr ⟨h4, hn100⟩)

theorem getTheDaysInTheStampMonth_eq_spec (y m : Int) :
    getTheDaysInTheStampMonth y m = specDaysInMonth y m := by
  unfold getTheDaysInTheStampMonth specDaysInMonth
  by_cases hm1 : m < 1
  · have hne : m ≠ 1 ∧ m ≠ 3 ∧ m ≠ 5 ∧ m ≠ 7 ∧ m ≠ 8 ∧ m ≠ 10 ∧ m ≠ 12 ∧
        m ≠ 4 ∧ m ≠ 6 ∧ m ≠ 9 ∧ m ≠ 11 ∧ m ≠ 2 := by omega
    simp [hm1, hne]
  · by_cases hm12 : m > 12
    · have hne : m ≠ 1 ∧ m ≠ 3 ∧ m ≠ 5 ∧ m ≠ 7 ∧ m ≠ 8 ∧ m ≠ 10 ∧ m ≠ 12 ∧
          m ≠ 4 ∧ m ≠ 6 ∧ m ≠ 9 ∧ m ≠ 11 ∧ m ≠ 2 := by omega
      simp [hm12, hne]
    · have hcases :
          m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
          m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp [stampMonthTable, isLeapYear_eq_spec]; try (cases specIsLeapYear y <;> rfl))

theorem getTheDaysInTheStampMonth_bounds (y m d : Int)
    (h : getTheDaysInTheStampMonth y m = some d) : 28 ≤ d ∧ d ≤ 31 := by
  rw [getTheDaysInTheStampMonth_eq_spec] at h
  unfold specDaysInMonth at h
  split at h
  · cases h; omega
  · split at h
    · cases h; omega
    · split at h
      · cases h
        cases specIsLeapYear y <;> simp <;> omega
      · cases h

theorem getTheDaysInTheStampMonth_feb_iff_leap (y : Int) :
    getTheDaysInTheStampMonth y 2 = some 29 ↔ SpecLeapYear y := by
  rw [getTheDaysInTheStampMonth_eq_spec, ← specIsLeapYear_iff_SpecLeapYear]
  unfold specDaysInMonth
  cases specIsLeapYear y <;> simp

theorem getTheDaysInTheStampMonth_rejects_invalid_month (y m : Int)
    (hm : m < 1 ∨ m > 12) : getTheDaysInTheStampMonth y m = none := by
  unfold getTheDaysInTheStampMonth
  rcases hm with h1 | h12
  · simp [h1]
  · simp [h12]

theorem getTheDaysInTheStampMonthC3_rejects_invalid_month (y m : Int)
    (hm : m < 1 ∨ m > 12) : getTheDaysInTheStampMonthC3 y m = 0 := by
  unfold getTheDaysInTheStampMonthC3
  rw [getTheDaysInTheStampMonth_rejects_invalid_month y m hm]
  rfl

theorem getTheDaysInTheStampMonthC3_bounds (y m : Int) :
    getTheDaysInTheStampMonthC3 y m = 0 ∨
    (28 ≤ getTheDaysInTheStampMonthC3 y m ∧ getTheDaysInTheStampMonthC3 y m ≤ 31) := by
  unfold getTheDaysInTheStampMonthC3
  cases h : getTheDaysInTheStampMonth y m with
  | none => left; rfl
  | some dm => right; exact getTheDaysInTheStampMonth_bounds y m dm h

theorem isValidStampDate_eq_spec (y m d : Int) :
    isValidStampDate y m d = specIsValidDate y m d := by
  unfold isValidStampDate specIsValidDate
  rw [getTheDaysInTheStampMonth_eq_spec]

theorem isValidStampDate_iff_specValidDate (y m d : Int) :
    isValidStampDate y m d = true ↔ specValidDate y m d := by
  rw [isValidStampDate_eq_spec]
  unfold specIsValidDate specValidDate
  cases h : specDaysInMonth y m with
  | none => simp
  | some dm => simp [Bool.and_eq_true, decide_eq_true_eq]

theorem isValidStampDate_rejects_attack_classes (y m d : Int) :
    ((m < 1 ∨ m > 12) → isValidStampDate y m d = false) ∧
    ((d < 1 ∨ d > 31) → isValidStampDate y m d = false) ∧
    (m = 2 → d = 29 → ¬SpecLeapYear y → isValidStampDate y m d = false) ∧
    (m = 2 → d ≥ 30 → isValidStampDate y m d = false) ∧
    ((m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11) → d ≥ 31 → isValidStampDate y m d = false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hm
    unfold isValidStampDate
    rw [getTheDaysInTheStampMonth_rejects_invalid_month y m hm]
  · intro hd
    unfold isValidStampDate
    cases h : getTheDaysInTheStampMonth y m with
    | none => rfl
    | some dm =>
      have hb := getTheDaysInTheStampMonth_bounds y m dm h
      have hfail : ¬(1 ≤ d ∧ d ≤ dm) := by omega
      simp [decide_eq_true_eq]
      omega
  · intro hm hd hnleap
    subst hm hd
    rw [isValidStampDate_eq_spec]
    unfold specIsValidDate specDaysInMonth
    have hfalse : specIsLeapYear y = false := by
      cases hs : specIsLeapYear y
      · rfl
      · exact False.elim (hnleap ((specIsLeapYear_iff_SpecLeapYear y).mp hs))
    simp [hfalse]
  · intro hm hd
    subst hm
    rw [isValidStampDate_eq_spec]
    unfold specIsValidDate specDaysInMonth
    cases specIsLeapYear y <;> simp <;> omega
  · intro hm hd
    rw [isValidStampDate_eq_spec]
    unfold specIsValidDate specDaysInMonth
    rcases hm with rfl | rfl | rfl | rfl <;> simp <;> omega

theorem checkTheDayFirstStampNumbers_iff (d m y h min sec : Int) :
    checkTheDayFirstStampNumbers d m y h min sec = true ↔
      isValidStampDate y m d = true ∧ 0 ≤ h ∧ h ≤ 23 ∧ 0 ≤ min ∧ min ≤ 59 ∧ 0 ≤ sec ∧ sec ≤ 60 := by
  unfold checkTheDayFirstStampNumbers
  by_cases hm : m < 1 || m > 12
  · have hm' : m < 1 ∨ m > 12 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hm; exact hm
    have hinv : isValidStampDate y m d = false := (isValidStampDate_rejects_attack_classes y m d).1 hm'
    simp [hm, hinv]
  · have hmFalse : (m < 1 || m > 12) = false := Bool.eq_false_iff.mpr hm
    rw [hmFalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hclk : h < 0 || h > 23 || min < 0 || min > 59 || sec < 0 || sec > 60
    · rw [hclk]
      simp only [↓reduceIte, Bool.false_eq_true, false_iff]
      intro hAnd
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hclk
      omega
    · have hclkFalse : (h < 0 || h > 23 || min < 0 || min > 59 || sec < 0 || sec > 60) = false :=
        Bool.eq_false_iff.mpr hclk
      rw [hclkFalse]
      simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hclk
      constructor
      · intro hv
        exact ⟨hv, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · intro hAnd
        exact hAnd.1

/-! ### Proleptic Gregorian Sum Equivalences -/

private theorem specYearDays_add_400 (y : Int) :
    specYearDays (y + 400) = specYearDays y := by
  unfold specYearDays
  rw [← isLeapYear_eq_spec, ← isLeapYear_eq_spec, isLeapYear_periodic_400]

private theorem specYearDays_sub_400 (y : Int) :
    specYearDays (y - 400) = specYearDays y := by
  have h := specYearDays_add_400 (y - 400)
  have hsub : y - 400 + 400 = y := by omega
  rw [hsub] at h
  exact h.symm

private theorem mod_4_of_mod_100 {x : Int} (h : x % 100 = 0) : x % 4 = 0 := by
  have hdvd : (100 : Int) ∣ x := Int.dvd_of_emod_eq_zero h
  exact Int.emod_eq_zero_of_dvd (Int.dvd_trans (by decide : (4 : Int) ∣ 100) hdvd)

private theorem div_4_step (r : Int) (_hr : 1 ≤ r) :
    r / 4 - (r - 1) / 4 = if r % 4 == 0 then 1 else 0 := by
  by_cases h0 : r % 4 = 0 <;> simp [h0] <;> omega

private theorem div_100_step (r : Int) (_hr : 1 ≤ r) :
    r / 100 - (r - 1) / 100 = if r % 100 == 0 then 1 else 0 := by
  by_cases h0 : r % 100 = 0 <;> simp [h0] <;> omega

private def posBlockDays (r : Nat) : Int :=
  (r : Int) * 365 + if r = 0 then 0 else 1 + ((r : Int) - 1) / 4 - ((r : Int) - 1) / 100

private theorem specDaysInYearsPos_lt_400 (r : Nat) (hr : r < 400) :
    specDaysInYearsPos r = posBlockDays r := by
  induction r with
  | zero => rfl
  | succ k ih =>
    have hlt : k < 400 := by omega
    rw [specDaysInYearsPos, ih hlt]
    unfold posBlockDays
    by_cases hk0 : k = 0
    · subst hk0
      decide
    · have hkpos : 1 ≤ (k : Int) := by omega
      have h4 := div_4_step (k : Int) hkpos
      have h100 := div_100_step (k : Int) hkpos
      have hn400 : (k : Int) % 400 ≠ 0 := by omega
      have hstep : specYearDays (k : Int) =
          365 + (if (k : Int) % 4 == 0 then 1 else 0) - (if (k : Int) % 100 == 0 then 1 else 0) := by
        unfold specYearDays specIsLeapYear
        have hb400 : ((k : Int) % 400 == 0) = false := beq_false_of_ne hn400
        rw [hb400]
        by_cases hc4 : (k : Int) % 4 = 0 <;> by_cases hc100 : (k : Int) % 100 = 0
        · simp [hc4, hc100]
        · simp [hc4, hc100]
        · exact False.elim (hc4 (mod_4_of_mod_100 hc100))
        · simp [hc4, hc100]
      have hsucc0 : k + 1 ≠ 0 := by omega
      have hk1 : (((k + 1 : Nat) : Int) - 1) = (k : Int) := by omega
      simp only [hk0, ↓reduceIte, hsucc0, hk1] at *
      rw [hstep]
      omega

private theorem specDaysInYearsPos_400_const : specDaysInYearsPos 400 = 146097 := by
  have h399 : specDaysInYearsPos 399 = posBlockDays 399 := specDaysInYearsPos_lt_400 399 (by omega)
  rw [specDaysInYearsPos, h399]
  decide

private theorem specDaysInYearsPos_add_400 (n : Nat) :
    specDaysInYearsPos (n + 400) = specDaysInYearsPos n + 146097 := by
  induction n with
  | zero =>
    rw [Nat.zero_add, specDaysInYearsPos_400_const]
    rfl
  | succ k ih =>
    have h1 : k + 1 + 400 = (k + 400) + 1 := by omega
    rw [h1]
    change specDaysInYearsPos (k + 400) + specYearDays ((k + 400 : Nat) : Int) =
      specDaysInYearsPos k + specYearDays (k : Int) + 146097
    rw [ih]
    have hy : ((k + 400 : Nat) : Int) = (k : Int) + 400 := by omega
    rw [hy, specYearDays_add_400]
    omega

private theorem specDaysInYearsNeg_lt_400 (r : Nat) (hr : r < 400) :
    specDaysInYearsNeg r = (r : Int) * 365 + (r : Int) / 4 - (r : Int) / 100 := by
  induction r with
  | zero => rfl
  | succ k ih =>
    have hlt : k < 400 := by omega
    rw [specDaysInYearsNeg, ih hlt]
    let m : Int := ((k + 1 : Nat) : Int)
    have hm_bounds : 1 ≤ m ∧ m ≤ 399 := by dsimp [m]; omega
    have h4 := div_4_step m hm_bounds.1
    have h100 := div_100_step m hm_bounds.1
    have hsub : m - 1 = (k : Int) := by dsimp [m]; omega
    rw [hsub] at h4 h100
    have hm_mod400 : (-m) % 400 ≠ 0 := by omega
    have hstep : specYearDays (-m) =
        365 + (if m % 4 == 0 then 1 else 0) - (if m % 100 == 0 then 1 else 0) := by
      unfold specYearDays specIsLeapYear
      have hb400 : ((-m) % 400 == 0) = false := beq_false_of_ne hm_mod400
      rw [hb400]
      have hm4_iff : (-m) % 4 = 0 ↔ m % 4 = 0 := by omega
      have hm100_iff : (-m) % 100 = 0 ↔ m % 100 = 0 := by omega
      by_cases hc4 : m % 4 = 0 <;> by_cases hc100 : m % 100 = 0
      · have hneg4 : (-m) % 4 = 0 := hm4_iff.mpr hc4
        have hneg100 : (-m) % 100 = 0 := hm100_iff.mpr hc100
        simp [hc4, hc100, hneg4, hneg100]
      · have hneg4 : (-m) % 4 = 0 := hm4_iff.mpr hc4
        have hneg100 : (-m) % 100 ≠ 0 := fun h => hc100 (hm100_iff.mp h)
        simp [hc4, hc100, hneg4, hneg100]
      · exact False.elim (hc4 (mod_4_of_mod_100 hc100))
      · have hneg4 : (-m) % 4 ≠ 0 := fun h => hc4 (hm4_iff.mp h)
        simp [hc4, hc100, hneg4]
    have hstep' : specYearDays (-((k + 1 : Nat) : Int)) =
        365 + (if m % 4 == 0 then 1 else 0) - (if m % 100 == 0 then 1 else 0) := hstep
    rw [hstep']
    omega

private theorem specDaysInYearsNeg_400_const : specDaysInYearsNeg 400 = 146097 := by
  have h399 := specDaysInYearsNeg_lt_400 399 (by omega)
  rw [specDaysInYearsNeg, h399]
  decide

private theorem specDaysInYearsNeg_add_400 (n : Nat) :
    specDaysInYearsNeg (n + 400) = specDaysInYearsNeg n + 146097 := by
  induction n with
  | zero =>
    rw [Nat.zero_add, specDaysInYearsNeg_400_const]
    rfl
  | succ k ih =>
    have h1 : k + 1 + 400 = (k + 400) + 1 := by omega
    rw [h1]
    change specDaysInYearsNeg (k + 400) + specYearDays (-((k + 400 + 1 : Nat) : Int)) =
      specDaysInYearsNeg k + specYearDays (-((k + 1 : Nat) : Int)) + 146097
    rw [ih]
    have hy : -(((k + 400 + 1 : Nat) : Int)) = -(((k + 1 : Nat) : Int)) - 400 := by omega
    rw [hy, specYearDays_sub_400]
    omega

private theorem specDaysInYearsPos_mul_400 (q r : Nat) (hr : r < 400) :
    specDaysInYearsPos (400 * q + r) = 146097 * (q : Int) + posBlockDays r := by
  induction q with
  | zero =>
    simp [specDaysInYearsPos_lt_400 r hr]
  | succ k ih =>
    have h1 : 400 * (k + 1) + r = (400 * k + r) + 400 := by omega
    rw [h1, specDaysInYearsPos_add_400, ih]
    omega

private theorem specDaysInYearsNeg_mul_400 (q r : Nat) (hr : r < 400) :
    specDaysInYearsNeg (400 * q + r) =
      146097 * (q : Int) + ((r : Int) * 365 + (r : Int) / 4 - (r : Int) / 100) := by
  induction q with
  | zero =>
    simp [specDaysInYearsNeg_lt_400 r hr]
  | succ k ih =>
    have h1 : 400 * (k + 1) + r = (400 * k + r) + 400 := by omega
    rw [h1, specDaysInYearsNeg_add_400, ih]
    omega

theorem specDaysFromYearZero_closed_form (y : Int) :
    specDaysFromYearZero y =
      146097 * (y / 400) +
        (y % 400) * 365 +
        (if y % 400 = 0 then 0 else 1 + (y % 400 - 1) / 4 - (y % 400 - 1) / 100) := by
  unfold specDaysFromYearZero
  have hr_nonneg : 0 ≤ y % 400 := Int.emod_nonneg y (by omega)
  have hr_lt : y % 400 < 400 := Int.emod_lt_of_pos y (by omega)
  by_cases hy : y ≥ 0
  · simp only [hy, ↓reduceIte]
    let q : Nat := (y / 400).toNat
    let r : Nat := (y % 400).toNat
    have hq_nonneg : 0 ≤ y / 400 := Int.ediv_nonneg hy (by omega)
    have hdecomp : y.toNat = 400 * q + r := by omega
    have hr400 : r < 400 := by omega
    rw [hdecomp, specDaysInYearsPos_mul_400 q r hr400]
    unfold posBlockDays
    have hq_eq : (q : Int) = y / 400 := by omega
    have hr_eq : (r : Int) = y % 400 := by omega
    have hr0_iff : r = 0 ↔ y % 400 = 0 := by omega
    by_cases hr0 : y % 400 = 0
    · have hrt0 : r = 0 := hr0_iff.mpr hr0
      simp [hr0, hrt0, hq_eq]
    · have hrt0 : r ≠ 0 := fun h => hr0 (hr0_iff.mp h)
      simp [hr0, hrt0, hq_eq, hr_eq]
      omega
  · simp only [hy, ↓reduceIte]
    have hyneg : y < 0 := by omega
    have hqneg : y / 400 < 0 := by omega
    by_cases hr0 : y % 400 = 0
    · let q : Nat := (-(y / 400)).toNat
      have hdecomp : (-y).toNat = 400 * q + 0 := by omega
      rw [hdecomp, specDaysInYearsNeg_mul_400 q 0 (by omega)]
      have hq_eq : (q : Int) = -(y / 400) := by omega
      simp [hr0, hq_eq]
      omega
    · have hrpos : 1 ≤ y % 400 := by omega
      let q : Nat := (-(y / 400) - 1).toNat
      let s : Nat := (400 - y % 400).toNat
      have hs_lt : s < 400 := by omega
      have hdecomp : (-y).toNat = 400 * q + s := by omega
      rw [hdecomp, specDaysInYearsNeg_mul_400 q s hs_lt]
      have hq_eq : (q : Int) = -(y / 400) - 1 := by omega
      have hs_eq : (s : Int) = 400 - y % 400 := by omega
      have hdiv4 : (400 - y % 400) / 4 = 99 - (y % 400 - 1) / 4 := by omega
      have hdiv100 : (400 - y % 400) / 100 = 3 - (y % 400 - 1) / 100 := by omega
      simp [hr0, hq_eq, hs_eq, hdiv4, hdiv100]
      omega

theorem specDaysFromYearZero_1970 : specDaysFromYearZero 1970 = 719528 := by
  rw [specDaysFromYearZero_closed_form 1970]
  decide

private theorem specDaysFromYearZero_succ (y : Int) :
    specDaysFromYearZero (y + 1) = specDaysFromYearZero y + specYearDays y := by
  unfold specDaysFromYearZero
  by_cases hy : y ≥ 0
  · have hy1 : y + 1 ≥ 0 := by omega
    simp only [hy1, ↓reduceIte, hy]
    have hsucc : (y + 1).toNat = y.toNat + 1 := by omega
    rw [hsucc, specDaysInYearsPos]
    have hycast : (y.toNat : Int) = y := by omega
    rw [hycast]
  · by_cases hym1 : y = -1
    · subst hym1
      decide
    · have hy1neg : ¬(y + 1 ≥ 0) := by omega
      simp only [hy1neg, ↓reduceIte, hy]
      have hsucc : (-y).toNat = (-(y + 1)).toNat + 1 := by omega
      rw [hsucc, specDaysInYearsNeg]
      have hycast : -(((((-(y + 1)).toNat + 1) : Nat) : Int)) = y := by omega
      rw [hycast]
      omega

private theorem specDaysBeforeMonth_value (y m : Int) (hm1 : 1 ≤ m) (hm12 : m ≤ 12) :
    specDaysBeforeMonth y m =
      (if m ≤ 2 then
        (m - 1) * 31
      else
        c3Div (153 * (m - 3) + 2) 5 + (if specIsLeapYear y then 60 else 59)) := by
  have hmcases :
      m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
      m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases hmcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · unfold specDaysBeforeMonth
      cases h : specIsLeapYear y <;>
        simp [specDaysBeforeMonthNat, specDaysInMonth, c3Div, h] <;> decide

private theorem block_leap_diff (r : Int) (hr1 : 1 ≤ r) (_hr400 : r < 400) :
    (r / 4 - r / 100) - ((r - 1) / 4 - (r - 1) / 100) =
      if (r % 4 == 0 && !(r % 100 == 0)) then 1 else 0 := by
  have h4 := div_4_step r hr1
  have h100 := div_100_step r hr1
  by_cases hc4 : r % 4 = 0 <;> by_cases hc100 : r % 100 = 0
  · simp [hc4, hc100] at h4 h100 ⊢; omega
  · simp [hc4, hc100] at h4 h100 ⊢; omega
  · exact False.elim (hc4 (mod_4_of_mod_100 hc100))
  · simp [hc4, hc100] at h4 h100 ⊢; omega

theorem countTheDaysSinceTheUnixEpoch_eq_spec (y m d : Int) (hm1 : 1 ≤ m) (hm12 : m ≤ 12) :
    countTheDaysSinceTheUnixEpoch y m d = specDaysSinceUnixEpoch y m d := by
  unfold countTheDaysSinceTheUnixEpoch specDaysSinceUnixEpoch
  rw [specDaysFromYearZero_1970, specDaysBeforeMonth_value y m hm1 hm12]
  by_cases hm2 : m ≤ 2
  · have hm_not_gt2 : ¬(m > 2) := by omega
    simp only [hm2, ↓reduceIte, hm_not_gt2]
    rw [hinnant_block_div_eq_ediv (y - 1)]
    have hshift : (153 * (m + 9) + 2 : Int) ≥ 0 := by omega
    rw [c3Div_eq_ediv_of_nonneg (153 * (m + 9) + 2) 5 hshift]
    have hyoe_eq : y - 1 - ((y - 1) / 400) * 400 = (y - 1) % 400 := by
      have := Int.emod_def (y - 1) 400
      omega
    have hyoe_nonneg : 0 ≤ y - 1 - ((y - 1) / 400) * 400 := by
      rw [hyoe_eq]
      exact Int.emod_nonneg (y - 1) (by omega)
    rw [c3Div_eq_ediv_of_nonneg _ 4 hyoe_nonneg,
        c3Div_eq_ediv_of_nonneg _ 100 hyoe_nonneg,
        hyoe_eq]
    have hsy : specDaysFromYearZero y = specDaysFromYearZero (y - 1) + specYearDays (y - 1) := by
      have h := specDaysFromYearZero_succ (y - 1)
      have hsub : y - 1 + 1 = y := by omega
      rwa [hsub] at h
    rw [hsy]
    rw [specDaysFromYearZero_closed_form (y - 1)]
    let r := (y - 1) % 400
    have hr_bounds : 0 ≤ r ∧ r < 400 :=
      ⟨Int.emod_nonneg (y - 1) (by omega), Int.emod_lt_of_pos (y - 1) (by omega)⟩
    have hm12_cases : m = 1 ∨ m = 2 := by omega
    have hm_off : (153 * (m + 9) + 2) / 5 = 306 + (m - 1) * 31 := by
      rcases hm12_cases with rfl | rfl <;> decide
    by_cases hr0 : r = 0
    · have hleap : specYearDays (y - 1) = 366 := by
        unfold specYearDays specIsLeapYear
        have h400 : (y - 1) % 400 = 0 := hr0
        simp [h400]
      change ((y - 1) / 400) * 146097 +
          (r * 365 + r / 4 - r / 100 + ((153 * (m + 9) + 2) / 5 + d - 1)) - 719468 =
        (146097 * ((y - 1) / 400) + r * 365 +
          (if r = 0 then 0 else 1 + (r - 1) / 4 - (r - 1) / 100)) +
          specYearDays (y - 1) + (m - 1) * 31 + (d - 1) - 719528
      rw [hr0, hleap, hm_off]
      simp
      omega
    · have hr1 : 1 ≤ r := by omega
      have hdiff := block_leap_diff r hr1 hr_bounds.2
      have hyear : specYearDays (y - 1) =
          365 + (if (r % 4 == 0 && !(r % 100 == 0)) then 1 else 0) := by
        unfold specYearDays specIsLeapYear
        have hmod400 : (y - 1) % 400 ≠ 0 := hr0
        have hmod4 : (y - 1) % 4 = r % 4 := by omega
        have hmod100 : (y - 1) % 100 = r % 100 := by omega
        have hb400 : ((y - 1) % 400 == 0) = false := beq_false_of_ne hmod400
        rw [hb400, hmod4, hmod100]
        cases (r % 4 == 0 && !(r % 100 == 0)) <;> rfl
      change ((y - 1) / 400) * 146097 +
          (r * 365 + r / 4 - r / 100 + ((153 * (m + 9) + 2) / 5 + d - 1)) - 719468 =
        (146097 * ((y - 1) / 400) + r * 365 +
          (if r = 0 then 0 else 1 + (r - 1) / 4 - (r - 1) / 100)) +
          specYearDays (y - 1) + (m - 1) * 31 + (d - 1) - 719528
      simp only [hr0, ↓reduceIte]
      rw [hyear, hm_off]
      omega
  · have hm_gt2 : m > 2 := by omega
    simp only [hm2, ↓reduceIte, hm_gt2]
    rw [hinnant_block_div_eq_ediv y]
    have hshift : (153 * (m - 3) + 2 : Int) ≥ 0 := by omega
    rw [c3Div_eq_ediv_of_nonneg (153 * (m - 3) + 2) 5 hshift]
    have hyoe_eq : y - (y / 400) * 400 = y % 400 := by
      have := Int.emod_def y 400
      omega
    have hyoe_nonneg : 0 ≤ y - (y / 400) * 400 := by
      rw [hyoe_eq]
      exact Int.emod_nonneg y (by omega)
    rw [c3Div_eq_ediv_of_nonneg _ 4 hyoe_nonneg,
        c3Div_eq_ediv_of_nonneg _ 100 hyoe_nonneg,
        hyoe_eq]
    rw [specDaysFromYearZero_closed_form y]
    let r := y % 400
    have hr_bounds : 0 ≤ r ∧ r < 400 :=
      ⟨Int.emod_nonneg y (by omega), Int.emod_lt_of_pos y (by omega)⟩
    by_cases hr0 : r = 0
    · have hleap : specIsLeapYear y = true := by
        unfold specIsLeapYear
        have : y % 400 = 0 := hr0
        simp [this]
      change (y / 400) * 146097 +
          (r * 365 + r / 4 - r / 100 + ((153 * (m - 3) + 2) / 5 + d - 1)) - 719468 =
        (146097 * (y / 400) + r * 365 +
          (if r = 0 then 0 else 1 + (r - 1) / 4 - (r - 1) / 100)) +
          ((153 * (m - 3) + 2) / 5 + (if specIsLeapYear y then 60 else 59)) + (d - 1) - 719528
      rw [hr0, hleap]
      simp
      omega
    · have hr1 : 1 ≤ r := by omega
      have hdiff := block_leap_diff r hr1 hr_bounds.2
      have hleap_eq : specIsLeapYear y = (r % 4 == 0 && !(r % 100 == 0)) := by
        unfold specIsLeapYear
        have hmod400 : y % 400 ≠ 0 := hr0
        have hmod4 : y % 4 = r % 4 := by omega
        have hmod100 : y % 100 = r % 100 := by omega
        simp [hmod400, hmod4, hmod100]
      change (y / 400) * 146097 +
          (r * 365 + r / 4 - r / 100 + ((153 * (m - 3) + 2) / 5 + d - 1)) - 719468 =
        (146097 * (y / 400) + r * 365 +
          (if r = 0 then 0 else 1 + (r - 1) / 4 - (r - 1) / 100)) +
          ((153 * (m - 3) + 2) / 5 + (if specIsLeapYear y then 60 else 59)) + (d - 1) - 719528
      rw [hleap_eq]
      simp only [hr0, ↓reduceIte]
      cases hcond : (r % 4 == 0 && !(r % 100 == 0)) <;> simp [hcond] at hdiff ⊢ <;> omega

/-! ### Consecutive-Day Continuity, Periodicity, Monotonicity, Injectivity, Overflow Freedom -/

theorem countTheDaysSinceTheUnixEpoch_next_day (y m d : Int)
    (hm1 : 1 ≤ m) (hm12 : m ≤ 12) :
    countTheDaysSinceTheUnixEpoch y m (d + 1) = countTheDaysSinceTheUnixEpoch y m d + 1 := by
  rw [countTheDaysSinceTheUnixEpoch_eq_spec y m (d + 1) hm1 hm12,
      countTheDaysSinceTheUnixEpoch_eq_spec y m d hm1 hm12]
  unfold specDaysSinceUnixEpoch
  omega

theorem countTheDaysSinceTheUnixEpoch_next_month (y m dm : Int)
    (hm1 : 1 ≤ m) (hm11 : m ≤ 11)
    (hdm : getTheDaysInTheStampMonth y m = some dm) :
    countTheDaysSinceTheUnixEpoch y (m + 1) 1 = countTheDaysSinceTheUnixEpoch y m dm + 1 := by
  rw [countTheDaysSinceTheUnixEpoch_eq_spec y (m + 1) 1 (by omega) (by omega),
      countTheDaysSinceTheUnixEpoch_eq_spec y m dm hm1 (by omega)]
  rw [getTheDaysInTheStampMonth_eq_spec] at hdm
  unfold specDaysSinceUnixEpoch specDaysBeforeMonth
  have htoNat : (m + 1).toNat = m.toNat + 1 := by omega
  rw [htoNat]
  have hm_pos : 1 ≤ m.toNat := by omega
  have h1 : specDaysBeforeMonthNat y (m.toNat + 1) =
      specDaysBeforeMonthNat y m.toNat + dm := by
    cases hnat : m.toNat with
    | zero => omega
    | succ k =>
      simp only [specDaysBeforeMonthNat]
      have hcast : ((k + 1 : Nat) : Int) = m := by omega
      rw [hcast, hdm]
  rw [h1]
  omega

theorem countTheDaysSinceTheUnixEpoch_next_year (y : Int) :
    countTheDaysSinceTheUnixEpoch (y + 1) 1 1 = countTheDaysSinceTheUnixEpoch y 12 31 + 1 := by
  rw [countTheDaysSinceTheUnixEpoch_eq_spec (y + 1) 1 1 (by omega) (by omega),
      countTheDaysSinceTheUnixEpoch_eq_spec y 12 31 (by omega) (by omega)]
  unfold specDaysSinceUnixEpoch
  rw [specDaysFromYearZero_succ y]
  have hjan : specDaysBeforeMonth (y + 1) 1 = 0 := by
    unfold specDaysBeforeMonth
    rfl
  have hdec : specDaysBeforeMonth y 12 = specYearDays y - 31 := by
    rw [specDaysBeforeMonth_value y 12 (by omega) (by omega)]
    unfold specYearDays
    have hdiv : c3Div (153 * (12 - 3) + 2) 5 = 275 := by decide
    rw [hdiv]
    cases specIsLeapYear y <;> simp <;> omega
  rw [hjan, hdec]
  omega

theorem countTheDaysSinceTheUnixEpoch_add_400 (y m d : Int) (hm1 : 1 ≤ m) (hm12 : m ≤ 12) :
    countTheDaysSinceTheUnixEpoch (y + 400) m d = countTheDaysSinceTheUnixEpoch y m d + 146097 := by
  rw [countTheDaysSinceTheUnixEpoch_eq_spec (y + 400) m d hm1 hm12,
      countTheDaysSinceTheUnixEpoch_eq_spec y m d hm1 hm12]
  unfold specDaysSinceUnixEpoch
  have hy400 : specDaysFromYearZero (y + 400) = specDaysFromYearZero y + 146097 := by
    rw [specDaysFromYearZero_closed_form (y + 400), specDaysFromYearZero_closed_form y]
    have hq : (y + 400) / 400 = y / 400 + 1 := by omega
    have hr : (y + 400) % 400 = y % 400 := by omega
    rw [hq, hr]
    omega
  have hm400 : specDaysBeforeMonth (y + 400) m = specDaysBeforeMonth y m := by
    rw [specDaysBeforeMonth_value (y + 400) m hm1 hm12,
        specDaysBeforeMonth_value y m hm1 hm12]
    have hleap : specIsLeapYear (y + 400) = specIsLeapYear y := by
      rw [← isLeapYear_eq_spec, ← isLeapYear_eq_spec, isLeapYear_periodic_400]
    rw [hleap]
  rw [hy400, hm400]
  omega

private theorem specDaysBeforeMonth_monotone (y m1 m2 : Int) (hm1 : 1 ≤ m1) (h12 : m1 < m2)
    (hm2 : m2 ≤ 12) (d1 : Int) (hd1 : getTheDaysInTheStampMonth y m1 = some d1) :
    specDaysBeforeMonth y m1 + d1 ≤ specDaysBeforeMonth y m2 := by
  rw [getTheDaysInTheStampMonth_eq_spec] at hd1
  rw [specDaysBeforeMonth_value y m1 hm1 (by omega),
      specDaysBeforeMonth_value y m2 (by omega) hm2]
  unfold specDaysInMonth at hd1
  have hm1_cases :
      m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 6 ∨
      m1 = 7 ∨ m1 = 8 ∨ m1 = 9 ∨ m1 = 10 ∨ m1 = 11 := by omega
  have hm2_cases :
      m2 = 2 ∨ m2 = 3 ∨ m2 = 4 ∨ m2 = 5 ∨ m2 = 6 ∨ m2 = 7 ∨
      m2 = 8 ∨ m2 = 9 ∨ m2 = 10 ∨ m2 = 11 ∨ m2 = 12 := by omega
  rcases hm1_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hm2_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | omega
    | (cases h : specIsLeapYear y <;> simp [h] at hd1 ⊢ <;> cases hd1 <;> decide)

private theorem specDaysBeforeMonth_lt_yearDays (y m dm : Int) (hm1 : 1 ≤ m) (hm12 : m ≤ 12)
    (hdm : getTheDaysInTheStampMonth y m = some dm) :
    specDaysBeforeMonth y m + dm ≤ specYearDays y := by
  rw [getTheDaysInTheStampMonth_eq_spec] at hdm
  rw [specDaysBeforeMonth_value y m hm1 hm12]
  unfold specYearDays
  unfold specDaysInMonth at hdm
  have hm_cases :
      m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
      m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (cases h : specIsLeapYear y <;> simp [h] at hdm ⊢ <;> cases hdm <;> decide)

private theorem specDaysBeforeMonth_nonneg (y m : Int) (hm1 : 1 ≤ m) (hm12 : m ≤ 12) :
    0 ≤ specDaysBeforeMonth y m := by
  rw [specDaysBeforeMonth_value y m hm1 hm12]
  have hm_cases :
      m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
      m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (cases specIsLeapYear y <;> simp <;> decide)

private theorem specDaysFromYearZero_mono_add (y1 y2 : Int) (h : y1 < y2) :
    specDaysFromYearZero y1 + specYearDays y1 ≤ specDaysFromYearZero y2 := by
  have hk : ∃ k : Nat, y2 = y1 + 1 + (k : Int) := ⟨(y2 - y1 - 1).toNat, by omega⟩
  rcases hk with ⟨k, rfl⟩
  induction k with
  | zero =>
    have h0 : y1 + 1 + (0 : Nat) = y1 + 1 := by omega
    rw [h0, specDaysFromYearZero_succ]
    omega
  | succ j ih =>
    have ih' := ih (by omega)
    have hnext : y1 + 1 + ((j + 1 : Nat) : Int) = (y1 + 1 + (j : Int)) + 1 := by omega
    rw [hnext, specDaysFromYearZero_succ]
    have hpos : specYearDays (y1 + 1 + (j : Int)) ≥ 365 := by
      unfold specYearDays
      cases specIsLeapYear (y1 + 1 + (j : Int)) <;> simp <;> omega
    omega

private theorem valid_month_bounds (y m : Int) (dm : Int)
    (hdm : getTheDaysInTheStampMonth y m = some dm) : 1 ≤ m ∧ m ≤ 12 := by
  by_cases hm1 : m < 1
  · exfalso
    rw [getTheDaysInTheStampMonth_rejects_invalid_month y m (Or.inl hm1)] at hdm
    cases hdm
  · by_cases hm12 : m > 12
    · exfalso
      rw [getTheDaysInTheStampMonth_rejects_invalid_month y m (Or.inr hm12)] at hdm
      cases hdm
    · omega

theorem countTheDaysSinceTheUnixEpoch_strict_mono
    (y1 m1 d1 y2 m2 d2 : Int)
    (hv1 : isValidStampDate y1 m1 d1 = true)
    (hv2 : isValidStampDate y2 m2 d2 = true)
    (hlt : y1 < y2 ∨ (y1 = y2 ∧ m1 < m2) ∨ (y1 = y2 ∧ m1 = m2 ∧ d1 < d2)) :
    countTheDaysSinceTheUnixEpoch y1 m1 d1 < countTheDaysSinceTheUnixEpoch y2 m2 d2 := by
  unfold isValidStampDate at hv1 hv2
  cases hdm1 : getTheDaysInTheStampMonth y1 m1 with
  | none => simp [hdm1] at hv1
  | some dm1 =>
    cases hdm2 : getTheDaysInTheStampMonth y2 m2 with
    | none => simp [hdm2] at hv2
    | some dm2 =>
      simp only [hdm1, Bool.and_eq_true, decide_eq_true_eq] at hv1
      simp only [hdm2, Bool.and_eq_true, decide_eq_true_eq] at hv2
      have hm1_bounds := valid_month_bounds y1 m1 dm1 hdm1
      have hm2_bounds := valid_month_bounds y2 m2 dm2 hdm2
      rw [countTheDaysSinceTheUnixEpoch_eq_spec y1 m1 d1 hm1_bounds.1 hm1_bounds.2,
          countTheDaysSinceTheUnixEpoch_eq_spec y2 m2 d2 hm2_bounds.1 hm2_bounds.2]
      unfold specDaysSinceUnixEpoch
      rcases hlt with hy | ⟨rfl, hm⟩ | ⟨rfl, rfl, hd⟩
      · have hyear := specDaysFromYearZero_mono_add y1 y2 hy
        have hdb1 := specDaysBeforeMonth_lt_yearDays y1 m1 dm1 hm1_bounds.1 hm1_bounds.2 hdm1
        have hdb2 := specDaysBeforeMonth_nonneg y2 m2 hm2_bounds.1 hm2_bounds.2
        omega
      · have hdb := specDaysBeforeMonth_monotone y1 m1 m2 hm1_bounds.1 hm hm2_bounds.2 dm1 hdm1
        omega
      · omega

theorem countTheDaysSinceTheUnixEpoch_injective
    (y1 m1 d1 y2 m2 d2 : Int)
    (hv1 : isValidStampDate y1 m1 d1 = true)
    (hv2 : isValidStampDate y2 m2 d2 = true)
    (heq : countTheDaysSinceTheUnixEpoch y1 m1 d1 = countTheDaysSinceTheUnixEpoch y2 m2 d2) :
    y1 = y2 ∧ m1 = m2 ∧ d1 = d2 := by
  by_cases hy : y1 < y2
  · exfalso
    have h := countTheDaysSinceTheUnixEpoch_strict_mono y1 m1 d1 y2 m2 d2 hv1 hv2 (Or.inl hy)
    omega
  · by_cases hy' : y2 < y1
    · exfalso
      have h := countTheDaysSinceTheUnixEpoch_strict_mono y2 m2 d2 y1 m1 d1 hv2 hv1 (Or.inl hy')
      omega
    · have hy_eq : y1 = y2 := by omega
      subst hy_eq
      by_cases hm : m1 < m2
      · exfalso
        have h := countTheDaysSinceTheUnixEpoch_strict_mono y1 m1 d1 y1 m2 d2 hv1 hv2 (Or.inr (Or.inl ⟨rfl, hm⟩))
        omega
      · by_cases hm' : m2 < m1
        · exfalso
          have h := countTheDaysSinceTheUnixEpoch_strict_mono y1 m2 d2 y1 m1 d1 hv2 hv1 (Or.inr (Or.inl ⟨rfl, hm'⟩))
          omega
        · have hm_eq : m1 = m2 := by omega
          subst hm_eq
          by_cases hd : d1 < d2
          · exfalso
            have h := countTheDaysSinceTheUnixEpoch_strict_mono y1 m1 d1 y1 m1 d2 hv1 hv2 (Or.inr (Or.inr ⟨rfl, rfl, hd⟩))
            omega
          · by_cases hd' : d2 < d1
            · exfalso
              have h := countTheDaysSinceTheUnixEpoch_strict_mono y1 m1 d2 y1 m1 d1 hv2 hv1 (Or.inr (Or.inr ⟨rfl, rfl, hd'⟩))
              omega
            · exact ⟨rfl, rfl, by omega⟩

private theorem overflow_arith_helper
    (yib d4 d100 doty blk : Int)
    (hyib : 0 ≤ yib ∧ yib < 400)
    (hd4 : 0 ≤ d4 ∧ d4 ≤ 99)
    (hd100 : 0 ≤ d100 ∧ d100 ≤ 3)
    (hdoty : 0 ≤ doty ∧ doty ≤ 367)
    (hblk : -2500000000001 ≤ blk ∧ blk ≤ 2500000000000) :
    let dib := yib * 365 + d4 - d100 + doty
    let res := blk * 146097 + dib - 719468
    fitsInt64 (yib * 365) ∧
    fitsInt64 dib ∧
    fitsInt64 (blk * 146097) ∧
    fitsInt64 res := by
  unfold fitsInt64 int64Min int64Max
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem countTheDaysSinceTheUnixEpoch_overflow_free
    (y m d : Int)
    (hy : -1000000000000000 ≤ y ∧ y ≤ 1000000000000000)
    (hm : 1 ≤ m ∧ m ≤ 12)
    (hd : 1 ≤ d ∧ d ≤ 31) :
    let shiftedYear := if m ≤ 2 then y - 1 else y
    let blockNumerator := if shiftedYear < 0 then shiftedYear - 399 else shiftedYear
    let fourHundredYearBlockCount := c3Div blockNumerator 400
    let yearInsideTheBlock := shiftedYear - fourHundredYearBlockCount * 400
    let shiftedMonth := if m > 2 then m - 3 else m + 9
    let dayOfTheYear := c3Div (153 * shiftedMonth + 2) 5 + d - 1
    let dayInsideTheBlock :=
      yearInsideTheBlock * 365 + c3Div yearInsideTheBlock 4 - c3Div yearInsideTheBlock 100 + dayOfTheYear
    let result := fourHundredYearBlockCount * 146097 + dayInsideTheBlock - 719468
    fitsInt64 shiftedYear ∧
    fitsInt64 blockNumerator ∧
    fitsInt64 fourHundredYearBlockCount ∧
    fitsInt64 yearInsideTheBlock ∧
    fitsInt64 shiftedMonth ∧
    fitsInt64 (153 * shiftedMonth + 2) ∧
    fitsInt64 dayOfTheYear ∧
    fitsInt64 (yearInsideTheBlock * 365) ∧
    fitsInt64 dayInsideTheBlock ∧
    fitsInt64 (fourHundredYearBlockCount * 146097) ∧
    fitsInt64 result := by
  intro shiftedYear blockNumerator fourHundredYearBlockCount yearInsideTheBlock
    shiftedMonth dayOfTheYear dayInsideTheBlock result
  have hsy : -1000000000000001 ≤ shiftedYear ∧ shiftedYear ≤ 1000000000000000 := by
    dsimp [shiftedYear]
    by_cases hm2 : m ≤ 2 <;> simp [hm2] <;> omega
  have hbn : -1000000000000400 ≤ blockNumerator ∧ blockNumerator ≤ 1000000000000000 := by
    dsimp [blockNumerator]
    by_cases hneg : shiftedYear < 0 <;> simp [hneg] <;> omega
  have hdiv_eq : fourHundredYearBlockCount = shiftedYear / 400 := by
    dsimp [fourHundredYearBlockCount, blockNumerator]
    exact hinnant_block_div_eq_ediv shiftedYear
  have hblk : -2500000000001 ≤ fourHundredYearBlockCount ∧ fourHundredYearBlockCount ≤ 2500000000000 := by
    rw [hdiv_eq]
    omega
  have hyib : 0 ≤ yearInsideTheBlock ∧ yearInsideTheBlock < 400 := by
    dsimp [yearInsideTheBlock]
    rw [hdiv_eq]
    have := Int.emod_def shiftedYear 400
    omega
  have hsm : 0 ≤ shiftedMonth ∧ shiftedMonth ≤ 11 := by
    dsimp [shiftedMonth]
    by_cases hm2 : m > 2 <;> simp [hm2] <;> omega
  have hdoty_div : 0 ≤ c3Div (153 * shiftedMonth + 2) 5 ∧ c3Div (153 * shiftedMonth + 2) 5 ≤ 337 := by
    have hnn : 0 ≤ 153 * shiftedMonth + 2 := by omega
    rw [c3Div_eq_ediv_of_nonneg _ 5 hnn]
    omega
  have hdoty : 0 ≤ dayOfTheYear ∧ dayOfTheYear ≤ 367 := by
    dsimp [dayOfTheYear]; omega
  have hd4 : 0 ≤ c3Div yearInsideTheBlock 4 ∧ c3Div yearInsideTheBlock 4 ≤ 99 := by
    rw [c3Div_eq_ediv_of_nonneg _ 4 hyib.1]; omega
  have hd100 : 0 ≤ c3Div yearInsideTheBlock 100 ∧ c3Div yearInsideTheBlock 100 ≤ 3 := by
    rw [c3Div_eq_ediv_of_nonneg _ 100 hyib.1]; omega
  have hhelper := overflow_arith_helper yearInsideTheBlock (c3Div yearInsideTheBlock 4)
    (c3Div yearInsideTheBlock 100) dayOfTheYear fourHundredYearBlockCount
    hyib hd4 hd100 hdoty hblk
  have hlow : fitsInt64 shiftedYear ∧ fitsInt64 blockNumerator ∧ fitsInt64 fourHundredYearBlockCount ∧
      fitsInt64 yearInsideTheBlock ∧ fitsInt64 shiftedMonth ∧ fitsInt64 (153 * shiftedMonth + 2) ∧
      fitsInt64 dayOfTheYear := by
    unfold fitsInt64 int64Min int64Max
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  exact ⟨hlow.1, hlow.2.1, hlow.2.2.1, hlow.2.2.2.1, hlow.2.2.2.2.1, hlow.2.2.2.2.2.1,
    hlow.2.2.2.2.2.2, hhelper.1, hhelper.2.1, hhelper.2.2.1, hhelper.2.2.2⟩

theorem countTheDaysSinceTheUnixEpoch_four_digit_bounds
    (y m d : Int)
    (hy : 0 ≤ y ∧ y ≤ 9999)
    (hv : isValidStampDate y m d = true) :
    -719528 ≤ countTheDaysSinceTheUnixEpoch y m d ∧
      countTheDaysSinceTheUnixEpoch y m d ≤ 2932896 := by
  have hv0 : isValidStampDate 0 1 1 = true := by decide
  have hvMax : isValidStampDate 9999 12 31 = true := by decide
  have hmin : countTheDaysSinceTheUnixEpoch 0 1 1 = -719528 := by decide
  have hmax : countTheDaysSinceTheUnixEpoch 9999 12 31 = 2932896 := by decide
  have hv_unpack : 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ 31 := by
    unfold isValidStampDate at hv
    cases hdm : getTheDaysInTheStampMonth y m with
    | none => simp [hdm] at hv
    | some dm =>
      have hm_b := valid_month_bounds y m dm hdm
      have hd_b := getTheDaysInTheStampMonth_bounds y m dm hdm
      simp [hdm, Bool.and_eq_true, decide_eq_true_eq] at hv
      omega
  have hlo : countTheDaysSinceTheUnixEpoch 0 1 1 ≤ countTheDaysSinceTheUnixEpoch y m d := by
    by_cases heq : y = 0 ∧ m = 1 ∧ d = 1
    · rcases heq with ⟨rfl, rfl, rfl⟩; exact Int.le_refl _
    · have hlt : 0 < y ∨ (0 = y ∧ 1 < m) ∨ (0 = y ∧ 1 = m ∧ 1 < d) := by omega
      exact Int.le_of_lt (countTheDaysSinceTheUnixEpoch_strict_mono 0 1 1 y m d hv0 hv hlt)
  have hhi : countTheDaysSinceTheUnixEpoch y m d ≤ countTheDaysSinceTheUnixEpoch 9999 12 31 := by
    by_cases heq : y = 9999 ∧ m = 12 ∧ d = 31
    · rcases heq with ⟨rfl, rfl, rfl⟩; exact Int.le_refl _
    · have hlt : y < 9999 ∨ (y = 9999 ∧ m < 12) ∨ (y = 9999 ∧ m = 12 ∧ d < 31) := by omega
      exact Int.le_of_lt (countTheDaysSinceTheUnixEpoch_strict_mono y m d 9999 12 31 hv hvMax hlt)
  omega

theorem countTheDaysSinceTheUnixEpoch_epoch_origin :
    countTheDaysSinceTheUnixEpoch 1970 1 1 = 0 := by
  decide

private def isLeapNat400 (y : Nat) : Bool :=
  ((y % 4 == 0) && (y % 100 != 0)) || (y % 400 == 0)

private def doeStartNat (yoe : Nat) : Nat :=
  365 * yoe + yoe / 4 - yoe / 100

private def yoeLenNat (yoe : Nat) : Nat :=
  if isLeapNat400 (yoe + 1) then 366 else 365

private def yoeLinNat (doe : Nat) : Nat :=
  doe - doe / 1460 + doe / 36524 - doe / 146096

private theorem yoeLinNat_mono_step (doe : Nat) (h : doe < 146096) :
    yoeLinNat doe ≤ yoeLinNat (doe + 1) := by
  unfold yoeLinNat
  omega

private theorem yoeLinNat_mono (a b : Nat) (hab : a ≤ b) (hb : b ≤ 146096) :
    yoeLinNat a ≤ yoeLinNat b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := yoeLinNat_mono_step (a + k) (by omega)
    exact Nat.le_trans (ih (by omega) (by omega)) hstep

private def checkBinRange (f : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | depth + 1, lo, len =>
    if len == 0 then true
    else if len == 1 then f lo
    else
      let half := len / 2
      checkBinRange f depth lo half && checkBinRange f depth (lo + half) (len - half)

private theorem checkBinRange_true {f : Nat → Bool} :
    ∀ {depth lo len : Nat},
      checkBinRange f depth lo len = true →
      ∀ {x : Nat}, lo ≤ x → x < lo + len → f x = true
  | 0, _, _, h, _, _, _ => by simp [checkBinRange] at h
  | depth + 1, lo, len, h, x, hx1, hx2 => by
    unfold checkBinRange at h
    by_cases h0 : (len == 0) = true
    · have : len = 0 := beq_iff_eq.mp h0; omega
    · have h0f : (len == 0) = false := Bool.eq_false_iff.mpr h0
      rw [h0f] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases h1 : (len == 1) = true
      · have hlen1 : len = 1 := beq_iff_eq.mp h1
        have hx : x = lo := by omega
        subst hx
        simpa [h1] using h
      · have h1f : (len == 1) = false := Bool.eq_false_iff.mpr h1
        rw [h1f] at h
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
        by_cases hlt : x < lo + len / 2
        · exact checkBinRange_true h.1 hx1 hlt
        · exact checkBinRange_true h.2 (by omega) (by omega)

private def yoeOk (yoe : Nat) : Bool :=
  (if yoe < 399 then doeStartNat (yoe + 1) == doeStartNat yoe + yoeLenNat yoe
   else doeStartNat 399 + yoeLenNat 399 == 146097) &&
  365 * yoe ≤ yoeLinNat (doeStartNat yoe) &&
  yoeLinNat (doeStartNat yoe + yoeLenNat yoe - 1) < 365 * (yoe + 1)

private theorem checkYoeTable_true : checkBinRange yoeOk 10 0 400 = true := by decide

private def doeEndNat (yoe : Nat) : Nat :=
  if yoe < 400 then doeStartNat yoe else 146097

private theorem yoeStart_bounds (doe : Nat) (hd : doe < 146097) :
    ∃ yoe < 400, doeStartNat yoe ≤ doe ∧ doe < doeStartNat yoe + yoeLenNat yoe := by
  have h0 : doeEndNat 0 = 0 := by decide
  have h400 : doeEndNat 400 = 146097 := by decide
  have hstep : ∀ y < 400, doeEndNat (y + 1) = doeStartNat y + yoeLenNat y := by
    intro y hy
    have hyok := checkBinRange_true checkYoeTable_true (Nat.zero_le y) (by omega)
    unfold yoeOk at hyok
    simp only [Bool.and_eq_true] at hyok
    by_cases hlt : y < 399
    · unfold doeEndNat
      simp only [show y + 1 < 400 by omega, ↓reduceIte]
      simpa [hlt] using hyok.1.1
    · have hy399 : y = 399 := by omega
      subst hy399
      unfold doeEndNat
      simp only [show ¬(399 + 1 < 400) by omega, ↓reduceIte]
      have h399 : doeStartNat 399 + yoeLenNat 399 = 146097 := by simpa using hyok.1.1
      exact h399.symm
  suffices h : ∀ k : Nat, k ≤ 400 → doe < doeEndNat k →
      ∃ yoe < k, doeStartNat yoe ≤ doe ∧ doe < doeStartNat yoe + yoeLenNat yoe by
    exact h 400 (Nat.le_refl 400) (by rw [h400]; exact hd)
  intro k hk hlt
  induction k with
  | zero => rw [h0] at hlt; omega
  | succ k ih =>
    by_cases hprev : doe < doeEndNat k
    · rcases ih (by omega) hprev with ⟨yoe, hyoe, h1, h2⟩
      exact ⟨yoe, by omega, h1, h2⟩
    · have hge : doeStartNat k ≤ doe := by
        unfold doeEndNat at hprev
        simp only [show k < 400 by omega, ↓reduceIte] at hprev
        omega
      have hs := hstep k (by omega)
      rw [hs] at hlt
      exact ⟨k, Nat.lt_succ_self k, hge, hlt⟩

private def doyOk (leap : Bool) (doy : Nat) : Bool :=
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let dm :=
    if m == 1 || m == 3 || m == 5 || m == 7 || m == 8 || m == 10 || m == 12 then 31
    else if m == 4 || m == 6 || m == 9 || m == 11 then 30
    else if leap then 29 else 28
  mp ≤ 11 && (153 * mp + 2) / 5 + d - 1 == doy && 1 ≤ d && d ≤ dm

private theorem checkDoyFalse_true : checkBinRange (doyOk false) 10 0 365 = true := by decide
private theorem checkDoyTrue_true : checkBinRange (doyOk true) 10 0 366 = true := by decide

private theorem isLeapYear_nat_eq (y : Nat) :
    isLeapYear (y : Int) = isLeapNat400 y := by
  rw [isLeapYear_eq_spec]
  unfold specIsLeapYear isLeapNat400
  have h4 : ((y : Int) % 4 == 0) = (y % 4 == 0) := by
    by_cases h : y % 4 = 0
    · have hi : (y : Int) % 4 = 0 := by omega
      simp [h, hi]
    · have hi : (y : Int) % 4 ≠ 0 := by omega
      rw [beq_false_of_ne hi, beq_false_of_ne h]
  have h100 : ((y : Int) % 100 == 0) = (y % 100 == 0) := by
    by_cases h : y % 100 = 0
    · have hi : (y : Int) % 100 = 0 := by omega
      simp [h, hi]
    · have hi : (y : Int) % 100 ≠ 0 := by omega
      rw [beq_false_of_ne hi, beq_false_of_ne h]
  have h400 : ((y : Int) % 400 == 0) = (y % 400 == 0) := by
    by_cases h : y % 400 = 0
    · have hi : (y : Int) % 400 = 0 := by omega
      simp [h, hi]
    · have hi : (y : Int) % 400 ≠ 0 := by omega
      rw [beq_false_of_ne hi, beq_false_of_ne h]
  have h100ne : (y % 100 != 0) = !(y % 100 == 0) := by
    simp [bne]
  rw [h4, h100, h400, h100ne]
  cases (y % 4 == 0) <;> cases (y % 100 == 0) <;> cases (y % 400 == 0) <;> rfl

private theorem specValidDate_of_doy_check (y : Int) (mN dN : Nat) (leap : Bool)
    (hm_range : 1 ≤ mN ∧ mN ≤ 12)
    (hleap : mN = 2 → specIsLeapYear y = leap)
    (hd_bounds : 1 ≤ dN ∧ dN ≤
      (if mN == 1 || mN == 3 || mN == 5 || mN == 7 || mN == 8 || mN == 10 || mN == 12 then 31
       else if mN == 4 || mN == 6 || mN == 9 || mN == 11 then 30
       else if leap then 29 else 28)) :
    specIsValidDate y (mN : Int) (dN : Int) = true := by
  unfold specIsValidDate specDaysInMonth
  have hm_cases : mN = 1 ∨ mN = 2 ∨ mN = 3 ∨ mN = 4 ∨ mN = 5 ∨ mN = 6 ∨
      mN = 7 ∨ mN = 8 ∨ mN = 9 ∨ mN = 10 ∨ mN = 11 ∨ mN = 12 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp at hd_bounds ⊢; omega
  · have hl := hleap rfl
    simp [hl] at hd_bounds ⊢; cases leap <;> simp at hd_bounds ⊢ <;> omega
  all_goals (simp at hd_bounds ⊢; omega)

private theorem nat_div_365_eq (x y : Nat) (h1 : 365 * y ≤ x) (h2 : x < 365 * (y + 1)) :
    x / 365 = y := by omega

private theorem hinnant_doe_props (doe : Int) (h0 : 0 ≤ doe) (h1 : doe < 146097) :
    let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
    let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
    let mp := (5 * doy + 2) / 153
    let d := doy - (153 * mp + 2) / 5 + 1
    let m := if mp < 10 then mp + 3 else mp - 9
    let y := if m ≤ 2 then yoe + 1 else yoe
    0 ≤ yoe ∧ yoe ≤ 399 ∧
    0 ≤ mp ∧ mp ≤ 11 ∧
    (153 * mp + 2) / 5 + d - 1 = doy ∧
    isValidStampDate y m d = true := by
  intro yoe doy mp d m y
  have hdoe_nat : doe.toNat < 146097 := by omega
  rcases yoeStart_bounds doe.toNat hdoe_nat with ⟨yoeN, hyoeN, hle_s, hlt_e⟩
  have hAllYoe := checkBinRange_true checkYoeTable_true (Nat.zero_le yoeN) hyoeN
  unfold yoeOk at hAllYoe
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hAllYoe
  have hloLin : 365 * yoeN ≤ yoeLinNat (doeStartNat yoeN) := hAllYoe.1.2
  have hhiLin : yoeLinNat (doeStartNat yoeN + yoeLenNat yoeN - 1) < 365 * (yoeN + 1) := hAllYoe.2
  have hend_le : doeStartNat yoeN + yoeLenNat yoeN - 1 ≤ 146096 := by
    have hstep_end : ∀ a : Nat, a < 400 → doeEndNat a + yoeLenNat a = doeEndNat (a + 1) := by
      intro a ha
      have haok := checkBinRange_true checkYoeTable_true (Nat.zero_le a) ha
      unfold yoeOk at haok
      simp only [Bool.and_eq_true] at haok
      by_cases hlt : a < 399
      · unfold doeEndNat
        simp only [ha, ↓reduceIte, show a + 1 < 400 by omega]
        have heq : doeStartNat (a + 1) = doeStartNat a + yoeLenNat a := by
          have := haok.1.1
          simp only [hlt, ↓reduceIte, beq_iff_eq] at this
          exact this
        omega
      · have ha399 : a = 399 := by omega
        subst ha399
        unfold doeEndNat
        simp only [show 399 < 400 by omega, ↓reduceIte, show ¬(399 + 1 < 400) by omega]
        have heq : doeStartNat 399 + yoeLenNat 399 = 146097 := by
          simpa using haok.1.1
        omega
    have hmono_end : ∀ a b : Nat, a ≤ b → b ≤ 400 → doeEndNat a ≤ doeEndNat b := by
      intro a b hab hb400
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction k with
      | zero => simp
      | succ k ih =>
        have hle := ih (by omega) (by omega)
        have hstep := hstep_end (a + k) (by omega)
        have hadd : a + (k + 1) = a + k + 1 := by omega
        rw [hadd]
        omega
    have h1 := hstep_end yoeN hyoeN
    have h2 := hmono_end (yoeN + 1) 400 (by omega) (by omega)
    have h400 : doeEndNat 400 = 146097 := by decide
    have hlen1 : yoeLenNat yoeN ≥ 1 := by
      unfold yoeLenNat; cases isLeapNat400 (yoeN + 1) <;> simp <;> omega
    rw [h400] at h2
    unfold doeEndNat at h1 h2
    simp only [hyoeN, ↓reduceIte] at h1
    rw [← h1] at h2
    omega
  have hm1 := yoeLinNat_mono (doeStartNat yoeN) doe.toNat hle_s (by omega)
  have hm2 := yoeLinNat_mono doe.toNat (doeStartNat yoeN + yoeLenNat yoeN - 1) (by omega) hend_le
  have hlin_bounds : 365 * yoeN ≤ yoeLinNat doe.toNat ∧ yoeLinNat doe.toNat < 365 * (yoeN + 1) :=
    ⟨Nat.le_trans hloLin hm1, Nat.lt_of_le_of_lt hm2 hhiLin⟩
  have hdivN : yoeLinNat doe.toNat / 365 = yoeN :=
    nat_div_365_eq (yoeLinNat doe.toNat) yoeN hlin_bounds.1 hlin_bounds.2
  have hlin_int : (yoeLinNat doe.toNat : Int) = doe - doe / 1460 + doe / 36524 - doe / 146096 := by
    unfold yoeLinNat
    have hd1 : ((doe.toNat / 1460 : Nat) : Int) = doe / 1460 := by omega
    have hd2 : ((doe.toNat / 36524 : Nat) : Int) = doe / 36524 := by omega
    have hd3 : ((doe.toNat / 146096 : Nat) : Int) = doe / 146096 := by omega
    omega
  have hyoe_eq : yoe = (yoeN : Int) := by
    dsimp [yoe]
    rw [← hlin_int]
    have hnn : (0 : Int) ≤ (yoeLinNat doe.toNat : Int) := Int.natCast_nonneg _
    have hcast : (yoeLinNat doe.toNat : Int) / (365 : Int) = ((yoeLinNat doe.toNat / 365 : Nat) : Int) := by
      omega
    rw [hcast, hdivN]
  have hdoy_eq : doy = ((doe.toNat - doeStartNat yoeN : Nat) : Int) := by
    dsimp [doy]
    rw [hyoe_eq]
    have hds_int : (doeStartNat yoeN : Int) = 365 * (yoeN : Int) + (yoeN : Int) / 4 - (yoeN : Int) / 100 := by
      unfold doeStartNat
      have hsub : yoeN / 100 ≤ 365 * yoeN + yoeN / 4 := by omega
      have hd4 : ((yoeN / 4 : Nat) : Int) = (yoeN : Int) / 4 := by omega
      have hd100 : ((yoeN / 100 : Nat) : Int) = (yoeN : Int) / 100 := by omega
      omega
    have hsub2 : ((doe.toNat - doeStartNat yoeN : Nat) : Int) = (doe.toNat : Int) - (doeStartNat yoeN : Int) := by
      omega
    omega
  have hdoyN_lt : doe.toNat - doeStartNat yoeN < yoeLenNat yoeN := by omega
  have hAllDoy : doyOk (isLeapNat400 (yoeN + 1)) (doe.toNat - doeStartNat yoeN) = true := by
    cases hlp : isLeapNat400 (yoeN + 1)
    · unfold yoeLenNat at hdoyN_lt
      rw [hlp] at hdoyN_lt
      simp only [Bool.false_eq_true, ↓reduceIte] at hdoyN_lt
      exact checkBinRange_true checkDoyFalse_true (Nat.zero_le _) hdoyN_lt
    · unfold yoeLenNat at hdoyN_lt
      rw [hlp] at hdoyN_lt
      simp only [↓reduceIte] at hdoyN_lt
      exact checkBinRange_true checkDoyTrue_true (Nat.zero_le _) hdoyN_lt
  unfold doyOk at hAllDoy
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hAllDoy
  let doyN := doe.toNat - doeStartNat yoeN
  let mpN := (5 * doyN + 2) / 153
  let dN := doyN - (153 * mpN + 2) / 5 + 1
  let mN := if mpN < 10 then mpN + 3 else mpN - 9
  have hmp_eq : mp = (mpN : Int) := by dsimp [mp, mpN]; rw [hdoy_eq]
  have hd_eq_int : d = (dN : Int) := by dsimp [d, dN]; rw [hmp_eq, hdoy_eq]; omega
  have hm_eq_int : m = (mN : Int) := by
    dsimp [m, mN]; rw [hmp_eq]; by_cases hlt : mpN < 10 <;> simp [hlt] <;> omega
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
  · rw [hmp_eq, hd_eq_int, hdoy_eq]
    have h1 : (153 * mpN + 2) / 5 + dN - 1 = doyN := hAllDoy.1.1.2
    omega
  · rw [isValidStampDate_eq_spec, hm_eq_int, hd_eq_int]
    have hmN_range : 1 ≤ mN ∧ mN ≤ 12 := by
      dsimp [mN]; have : mpN ≤ 11 := hAllDoy.1.1.1
      by_cases hlt : mpN < 10 <;> simp [hlt] <;> omega
    have hy_nat : y = ((if mN ≤ 2 then yoeN + 1 else yoeN : Nat) : Int) := by
      dsimp [y]; rw [hyoe_eq, hm_eq_int]
      by_cases hm2 : mN ≤ 2 <;> simp [hm2] <;> omega
    refine specValidDate_of_doy_check y mN dN (isLeapNat400 (yoeN + 1)) hmN_range ?_ ⟨hAllDoy.1.2, hAllDoy.2⟩
    intro hm2
    have hle2 : mN ≤ 2 := by omega
    have hy2 : y = ((yoeN + 1 : Nat) : Int) := by rw [hy_nat]; simp [hle2]
    rw [hy2, ← isLeapYear_eq_spec, isLeapYear_nat_eq]

private theorem mp_to_m_sub (mp : Int) (h0 : 0 ≤ mp) (h11 : mp ≤ 11) :
    (let m := if mp < 10 then mp + 3 else mp - 9; if m > 2 then m - 3 else m + 9) = mp := by
  by_cases h : mp < 10 <;> simp [h] <;> omega

private theorem mp_to_m_sy (yoe era mp : Int) :
    (let m := if mp < 10 then mp + 3 else mp - 9
     let yFinal := if m ≤ 2 then yoe + era * 400 + 1 else yoe + era * 400
     if m ≤ 2 then yFinal - 1 else yFinal) = yoe + era * 400 := by
  by_cases h : (if mp < 10 then mp + 3 else mp - 9) ≤ 2 <;> simp [h] <;> omega

private theorem isLeapYear_add_mul_400 (y era : Int) :
    isLeapYear (y + era * 400) = isLeapYear y := by
  rw [isLeapYear_eq_spec, isLeapYear_eq_spec]
  unfold specIsLeapYear
  have h4 : (y + era * 400) % 4 = y % 4 := by omega
  have h100 : (y + era * 400) % 100 = y % 100 := by omega
  have h400 : (y + era * 400) % 400 = y % 400 := by omega
  rw [h4, h100, h400]

theorem daysSinceEpochToCivil_valid (z : Int) :
    let (y, m, d) := daysSinceEpochToCivil z
    isValidStampDate y m d = true := by
  unfold daysSinceEpochToCivil
  dsimp only
  let z' := z + 719468
  let era := z' / 146097
  let doe := z' - era * 146097
  have hdoe : 0 ≤ doe ∧ doe < 146097 := by
    dsimp [doe, era]; omega
  have hp := hinnant_doe_props doe hdoe.1 hdoe.2
  dsimp only at hp
  rcases hp with ⟨_, _, _, _, _, hval⟩
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  have heq_y : (if m ≤ 2 then yoe + era * 400 + 1 else yoe + era * 400) =
      (if m ≤ 2 then yoe + 1 else yoe) + era * 400 := by
    by_cases hm : m ≤ 2 <;> simp [hm] <;> omega
  change isValidStampDate (if m ≤ 2 then yoe + era * 400 + 1 else yoe + era * 400) m d = true
  rw [heq_y, isValidStampDate_eq_spec]
  rw [isValidStampDate_eq_spec] at hval
  unfold specIsValidDate specDaysInMonth at hval ⊢
  have hleap : specIsLeapYear ((if m ≤ 2 then yoe + 1 else yoe) + era * 400) =
      specIsLeapYear (if m ≤ 2 then yoe + 1 else yoe) := by
    rw [← isLeapYear_eq_spec, ← isLeapYear_eq_spec, isLeapYear_add_mul_400]
  rw [hleap]
  exact hval

theorem countTheDaysSinceTheUnixEpoch_daysSinceEpochToCivil (z : Int) :
    let (y, m, d) := daysSinceEpochToCivil z
    countTheDaysSinceTheUnixEpoch y m d = z := by
  unfold daysSinceEpochToCivil
  dsimp only
  let z' := z + 719468
  let era := z' / 146097
  let doe := z' - era * 146097
  have hdoe : 0 ≤ doe ∧ doe < 146097 := by
    dsimp [doe, era]; omega
  have hp := hinnant_doe_props doe hdoe.1 hdoe.2
  dsimp only at hp
  rcases hp with ⟨hyoe0, hyoe399, hmp0, hmp11, hdeq, _⟩
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let yFinal := if m ≤ 2 then yoe + era * 400 + 1 else yoe + era * 400
  change countTheDaysSinceTheUnixEpoch yFinal m d = z
  unfold countTheDaysSinceTheUnixEpoch
  dsimp only
  have hsy : (if m ≤ 2 then yFinal - 1 else yFinal) = yoe + era * 400 :=
    mp_to_m_sy yoe era mp
  have hsm : (if m > 2 then m - 3 else m + 9) = mp :=
    mp_to_m_sub mp hmp0 hmp11
  rw [hsy, hsm]
  have hblk : c3Div (if yoe + era * 400 < 0 then yoe + era * 400 - 399 else yoe + era * 400) 400 = era := by
    rw [hinnant_block_div_eq_ediv]
    omega
  rw [hblk]
  have hyib : yoe + era * 400 - era * 400 = yoe := by omega
  rw [hyib]
  have hc4 : c3Div yoe 4 = yoe / 4 := c3Div_eq_ediv_of_nonneg yoe 4 hyoe0
  have hc100 : c3Div yoe 100 = yoe / 100 := c3Div_eq_ediv_of_nonneg yoe 100 hyoe0
  have hc5 : c3Div (153 * mp + 2) 5 = (153 * mp + 2) / 5 :=
    c3Div_eq_ediv_of_nonneg (153 * mp + 2) 5 (by omega)
  rw [hc4, hc100, hc5]
  have hdeq' : (153 * mp + 2) / 5 + d - 1 = doe - (365 * yoe + yoe / 4 - yoe / 100) := hdeq
  omega

theorem daysSinceEpochToCivil_countTheDaysSinceTheUnixEpoch (y m d : Int)
    (hv : isValidStampDate y m d = true) :
    daysSinceEpochToCivil (countTheDaysSinceTheUnixEpoch y m d) = (y, m, d) := by
  have hv' := daysSinceEpochToCivil_valid (countTheDaysSinceTheUnixEpoch y m d)
  have hc := countTheDaysSinceTheUnixEpoch_daysSinceEpochToCivil (countTheDaysSinceTheUnixEpoch y m d)
  cases hres : daysSinceEpochToCivil (countTheDaysSinceTheUnixEpoch y m d) with
  | mk y' md' =>
    cases md' with
    | mk m' d' =>
      rw [hres] at hv' hc
      dsimp only at hv' hc
      have hinj := countTheDaysSinceTheUnixEpoch_injective y' m' d' y m d hv' hv hc
      simp [hinj]

/-! ## 4. Conformance Vectors (Curated Adversarial + Bounded Exhaustive) -/

structure MonthVector where
  yearValue : Int
  monthValue : Int
  expectedDays : Int
  deriving Repr

structure EpochVector where
  yearValue : Int
  monthValue : Int
  dayValue : Int
  expectedDays : Int
  deriving Repr

structure ValidDateVector where
  yearValue : Int
  monthValue : Int
  dayValue : Int
  hourValue : Int
  minuteValue : Int
  secondValue : Int
  expectedValid : Bool
  deriving Repr

def curatedMonthYears : List Int :=
  [-800, -401, -400, -399, -100, -4, -1, 0, 1, 4, 100, 400,
   1582, 1600, 1700, 1800, 1900, 1969, 1970, 1996, 1999, 2000,
   2001, 2004, 2100, 2400, 9999]

def allMonths : List Int := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
def monthProbeValues : List Int := allMonths ++ [-1, 0, 13, 4294967297]

def monthVectors : List MonthVector :=
  curatedMonthYears.flatMap fun y =>
    monthProbeValues.map fun m =>
      { yearValue := y, monthValue := m, expectedDays := getTheDaysInTheStampMonthC3 y m }

def curatedEpochDates : List (Int × Int × Int) :=
  [ (-801, 12, 31), (-800, 1, 1), (-800, 2, 28), (-800, 2, 29), (-800, 3, 1),
    (-401, 12, 31), (-400, 1, 1), (-400, 2, 28), (-400, 2, 29), (-400, 3, 1),
    (-100, 2, 28), (-100, 3, 1),
    (-4, 2, 28), (-4, 2, 29), (-4, 3, 1),
    (-1, 1, 1), (-1, 12, 31),
    (0, 1, 1), (0, 2, 28), (0, 2, 29), (0, 3, 1), (0, 12, 31),
    (1, 1, 1),
    (1582, 10, 4), (1582, 10, 15),
    (1600, 2, 28), (1600, 2, 29), (1600, 3, 1),
    (1700, 2, 28), (1700, 3, 1),
    (1800, 2, 28), (1800, 3, 1),
    (1900, 2, 28), (1900, 3, 1),
    (1969, 12, 31),
    (1970, 1, 1), (1970, 1, 2), (1970, 2, 28), (1970, 3, 1),
    (1999, 12, 31),
    (2000, 1, 1), (2000, 2, 28), (2000, 2, 29), (2000, 3, 1), (2000, 12, 31),
    (2001, 1, 1),
    (2004, 2, 29),
    (2024, 2, 29), (2025, 2, 28), (2025, 3, 1),
    (2100, 2, 28), (2100, 3, 1),
    (2400, 2, 29),
    (9999, 12, 31),
    (1000000, 1, 1), (-1000000, 1, 1),
    (1000000000, 2, 29), (-1000000000, 3, 1),
    (2147483647, 1, 1), (-2147483648, 1, 1), (4294967296, 2, 29),
    (1000000000000000, 1, 1), (-1000000000000000, 12, 31) ]

def exhaustiveEpochYears : List Int := [-400, -1, 0, 1, 1900, 1969, 1970, 2000, 2024]
def boundaryDays : List Int := [1, 28, 29, 30, 31]

def exhaustiveEpochDates : List (Int × Int × Int) :=
  exhaustiveEpochYears.flatMap fun y =>
    allMonths.flatMap fun m =>
      boundaryDays.filterMap fun d =>
        if isValidStampDate y m d then some (y, m, d) else none

def epochVectors : List EpochVector :=
  (curatedEpochDates ++ exhaustiveEpochDates).map fun (y, m, d) =>
    { yearValue := y
      monthValue := m
      dayValue := d
      expectedDays := countTheDaysSinceTheUnixEpoch y m d }

def validYearsAlphabet : List Int := [-400, -100, -1, 0, 1, 1900, 1970, 2000, 2024]
def validMonthsAlphabet : List Int := [-1, 0, 1, 2, 3, 4, 6, 9, 11, 12, 13, 4294967297]
def validDaysAlphabet : List Int := [-1, 0, 1, 28, 29, 30, 31, 32]

def curatedValidTimeVectors : List ValidDateVector :=
  let base :=
    [ (2024, 1, 15, 0, 0, 0)
    , (2024, 1, 15, 23, 59, 59)
    , (2024, 1, 15, 23, 59, 60)
    , (2024, 1, 15, -1, 0, 0)
    , (2024, 1, 15, 24, 0, 0)
    , (2024, 1, 15, 12, -1, 0)
    , (2024, 1, 15, 12, 60, 0)
    , (2024, 1, 15, 12, 30, -1)
    , (2024, 1, 15, 12, 30, 61)
    , (2024, 1, 4294967297, 0, 0, 0)
    , (2024, 1, int64Min, 0, 0, 0)
    , (2024, 1, int64Max, 0, 0, 0)
    ]
  base.map fun (y, m, d, h, mn, sc) =>
    { yearValue := y
      monthValue := m
      dayValue := d
      hourValue := h
      minuteValue := mn
      secondValue := sc
      expectedValid := checkTheDayFirstStampNumbers d m y h mn sc }

def validDateVectors : List ValidDateVector :=
  (validYearsAlphabet.flatMap fun y =>
    validMonthsAlphabet.flatMap fun m =>
      validDaysAlphabet.map fun d =>
        { yearValue := y
          monthValue := m
          dayValue := d
          hourValue := 0
          minuteValue := 0
          secondValue := 0
          expectedValid := checkTheDayFirstStampNumbers d m y 0 0 0 }) ++ curatedValidTimeVectors

/-! ## 5. C3 Conformance Test Generator -/

private def emitMonthEntry (v : MonthVector) : String :=
  "\t{ .year_value = " ++ JsonSpec.Emit.c3Long v.yearValue ++
  ", .month_value = " ++ JsonSpec.Emit.c3Long v.monthValue ++
  ", .expected_days = " ++ JsonSpec.Emit.c3Long v.expectedDays ++ " },"

private def emitEpochEntry (v : EpochVector) : String :=
  "\t{ .year_value = " ++ JsonSpec.Emit.c3Long v.yearValue ++
  ", .month_value = " ++ JsonSpec.Emit.c3Long v.monthValue ++
  ", .day_value = " ++ JsonSpec.Emit.c3Long v.dayValue ++
  ", .expected_days = " ++ JsonSpec.Emit.c3Long v.expectedDays ++ " },"

private def emitValidEntry (v : ValidDateVector) : String :=
  "\t{ .year_value = " ++ JsonSpec.Emit.c3Long v.yearValue ++
  ", .month_value = " ++ JsonSpec.Emit.c3Long v.monthValue ++
  ", .day_value = " ++ JsonSpec.Emit.c3Long v.dayValue ++
  ", .hour_value = " ++ JsonSpec.Emit.c3Long v.hourValue ++
  ", .minute_value = " ++ JsonSpec.Emit.c3Long v.minuteValue ++
  ", .second_value = " ++ JsonSpec.Emit.c3Long v.secondValue ++
  ", .expected_valid = " ++ JsonSpec.Emit.c3Bool v.expectedValid ++ " },"

private def c3ConformanceSource : String :=
  String.intercalate "\n"
    [ "module json_c3;"
    , ""
    , "struct LeanCalendarMonthVector"
    , "{"
    , "\tlong year_value;"
    , "\tlong month_value;"
    , "\tlong expected_days;"
    , "}"
    , ""
    , "struct LeanCalendarEpochVector"
    , "{"
    , "\tlong year_value;"
    , "\tlong month_value;"
    , "\tlong day_value;"
    , "\tlong expected_days;"
    , "}"
    , ""
    , "struct LeanCalendarValidVector"
    , "{"
    , "\tlong year_value;"
    , "\tlong month_value;"
    , "\tlong day_value;"
    , "\tlong hour_value;"
    , "\tlong minute_value;"
    , "\tlong second_value;"
    , "\tbool expected_valid;"
    , "}"
    , ""
    , "const LeanCalendarMonthVector[] LEAN_CALENDAR_MONTH_VECTORS = {"
    , String.intercalate "\n" (monthVectors.map emitMonthEntry)
    , "};"
    , ""
    , "const LeanCalendarEpochVector[] LEAN_CALENDAR_EPOCH_VECTORS = {"
    , String.intercalate "\n" (epochVectors.map emitEpochEntry)
    , "};"
    , ""
    , "const LeanCalendarValidVector[] LEAN_CALENDAR_VALID_VECTORS = {"
    , String.intercalate "\n" (validDateVectors.map emitValidEntry)
    , "};"
    , ""
    , "fn void lean_calendar_month_vectors_conform() @test"
    , "{"
    , "\tforeach (vector_index, vector : LEAN_CALENDAR_MONTH_VECTORS)"
    , "\t{"
    , "\t\tlong actual_days = (long)get_the_days_in_the_stamp_month(vector.year_value, vector.month_value);"
    , "\t\tassert(actual_days == vector.expected_days, \"lean calendar month vector %d failed\", vector_index);"
    , "\t}"
    , "}"
    , ""
    , "fn void lean_calendar_epoch_vectors_conform() @test"
    , "{"
    , "\tforeach (vector_index, vector : LEAN_CALENDAR_EPOCH_VECTORS)"
    , "\t{"
    , "\t\tlong actual_days = count_the_days_since_the_unix_epoch(vector.year_value, vector.month_value, vector.day_value);"
    , "\t\tassert(actual_days == vector.expected_days, \"lean calendar epoch vector %d failed\", vector_index);"
    , "\t}"
    , "}"
    , ""
    , "fn void lean_calendar_valid_vectors_conform() @test"
    , "{"
    , "\tforeach (vector_index, vector : LEAN_CALENDAR_VALID_VECTORS)"
    , "\t{"
    , "\t\tbool actual_valid = check_the_day_first_stamp_numbers(vector.day_value, vector.month_value, vector.year_value, vector.hour_value, vector.minute_value, vector.second_value);"
    , "\t\tassert(actual_valid == vector.expected_valid, \"lean calendar valid vector %d failed\", vector_index);"
    , "\t}"
    , "}"
    , ""
    ]

def generated : List (String × String) :=
  [("lean_calendar_conformance_test.c3", c3ConformanceSource)]

end JsonSpec.Calendar
