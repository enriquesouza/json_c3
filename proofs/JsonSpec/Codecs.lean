import JsonSpec.Emit
import JsonSpec.FieldErrors
import JsonSpec.Calendar
import JsonSpec.Stamps
import JsonSpec.WriterText

namespace JsonSpec.Codecs

open JsonSpec.Emit

/-!
# Cross-Module Consistency & Unmodeled Public API Verification

Covers:
1. Cross-module consistency between `WriterText` and `FieldErrors` (`stays_within_the_nesting_law`,
   `decodeJsonString ↔ parseString`, `parseDocument (encodeJsonString s) = some (.str s)`,
   and `parseDocument → staysWithinNestingLaw`).
2. `normalize_the_real_number_wire_text` & `the_real_number_wire_text` (`src/json_to.c3`).
3. `append_the_json_stamp`, `read_the_date_time_from_the_stamp_text`, and
   `read_the_tz_date_time_from_the_stamp_text` (`src/json_to.c3`, `src/json_from.c3`),
   including sub-second `DateTime.from_time` floor semantics (non-negative `usec`), `long::min`
   normalization guard, `gmt_offset = 0` offset discard, and year `0..9999` boundary shifts.
4. `@JsonRaw` member splicing (`src/json_to.c3:68-90`).
5. `canonicalize` (`src/json_from.c3:132-142, 224-315`) & `without_keys` / `without_keys_in_json`
   (`src/json_from.c3:144-170`).
6. `from_json` / `bind_the_json_value` integer narrowing (`i8`/`i16`/`i32`/`u8`/`u16`/`u32`)
   and missing-field zero-initialization (`src/json_from.c3:29-47, 382-404`).
-/

/-! ## 1. Cross-Module Equivalence (`WriterText` ↔ `FieldErrors`) -/

private theorem runNesting_isSome_eq_staysWithinTheNestingLawAux
    (bs : List UInt8) (d : Nat) (inStr esc : Bool)
    (hInv : inStr = false → esc = false) :
    (WriterText.runNesting ⟨d, inStr, esc⟩ bs).isSome =
      FieldErrors.staysWithinTheNestingLawAux bs d inStr esc := by
  induction bs generalizing d inStr esc with
  | nil => rfl
  | cons b rest ih =>
    simp only [WriterText.runNesting, WriterText.stepNesting,
      FieldErrors.staysWithinTheNestingLawAux]
    by_cases hIn : inStr = true
    · subst hIn
      simp only [↓reduceIte]
      by_cases hEsc : esc = true
      · subst hEsc; simp only [↓reduceIte]; exact ih d true false (fun h => by cases h)
      · have hEscF : esc = false := Bool.eq_false_iff.mpr hEsc
        subst hEscF; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hB : b == (92 : UInt8)
        · have hb' : (b == WriterText.byteBackslash) = true := hB
          simp only [hb', hB, ↓reduceIte]; exact ih d true true (fun h => by cases h)
        · have hb' : (b == WriterText.byteBackslash) = false := Bool.eq_false_iff.mpr hB
          simp only [hb', hB, Bool.false_eq_true, ↓reduceIte]
          by_cases hQ : b == (34 : UInt8)
          · have hq' : (b == WriterText.byteQuote) = true := hQ
            simp only [hq', hQ, ↓reduceIte]; exact ih d false false (fun _ => rfl)
          · have hq' : (b == WriterText.byteQuote) = false := Bool.eq_false_iff.mpr hQ
            simp only [hq', hQ, Bool.false_eq_true, ↓reduceIte]; exact ih d true false (fun h => by cases h)
    · have hInF : inStr = false := Bool.eq_false_iff.mpr hIn
      have hEscF : esc = false := hInv hInF
      subst hInF; subst hEscF
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hQ : b == (34 : UInt8)
      · have hq' : (b == WriterText.byteQuote) = true := hQ
        simp only [hq', hQ, ↓reduceIte]; exact ih d true false (fun h => by cases h)
      · have hq' : (b == WriterText.byteQuote) = false := Bool.eq_false_iff.mpr hQ
        simp only [hq', hQ, Bool.false_eq_true, ↓reduceIte]
        by_cases hOp : (b == (91 : UInt8) || b == (123 : UInt8)) = true
        · have hop' : (b == WriterText.byteLBracket || b == WriterText.byteLBrace) = true := hOp
          simp only [hop', hOp, ↓reduceIte]
          by_cases hGt : d + 1 > 127
          · have hgt1 : d + 1 > WriterText.jsonMaximumNestingDepth := hGt
            have hgt2 : d + 1 > FieldErrors.jsonMaximumNestingDepth := hGt
            simp only [hgt1, hgt2, ↓reduceIte]; rfl
          · have hgt1 : ¬ (d + 1 > WriterText.jsonMaximumNestingDepth) := hGt
            have hgt2 : ¬ (d + 1 > FieldErrors.jsonMaximumNestingDepth) := hGt
            simp only [hgt1, hgt2, ↓reduceIte]; exact ih (d + 1) false false (fun _ => rfl)
        · have hopF : (b == (91 : UInt8) || b == (123 : UInt8)) = false := Bool.eq_false_iff.mpr hOp
          have hop' : (b == WriterText.byteLBracket || b == WriterText.byteLBrace) = false := hopF
          simp only [hop', hopF, Bool.false_eq_true, ↓reduceIte]
          by_cases hCl : (b == (93 : UInt8) || b == (125 : UInt8)) = true
          · have hcl' : (b == WriterText.byteRBracket || b == WriterText.byteRBrace) = true := hCl
            simp only [hcl', hCl, ↓reduceIte]
            cases d with
            | zero => rfl
            | succ d' => simp; exact ih d' false false (fun _ => rfl)
          · have hclF : (b == (93 : UInt8) || b == (125 : UInt8)) = false := Bool.eq_false_iff.mpr hCl
            have hcl' : (b == WriterText.byteRBracket || b == WriterText.byteRBrace) = false := hclF
            simp only [hcl', hclF, Bool.false_eq_true, ↓reduceIte]; exact ih d false false (fun _ => rfl)

/-- Cross-module theorem 1: `WriterText.staysWithinNestingLaw` and
    `FieldErrors.staysWithinTheNestingLaw` compute the exact same Boolean function. -/
theorem staysWithinNestingLaw_eq_staysWithinTheNestingLaw (bs : List UInt8) :
    WriterText.staysWithinNestingLaw bs = FieldErrors.staysWithinTheNestingLaw bs :=
  runNesting_isSome_eq_staysWithinTheNestingLawAux bs 0 false false (fun _ => rfl)

/-- Cross-module theorem 2: every input accepted by `FieldErrors.parseDocument` satisfies
    `WriterText.staysWithinNestingLaw`. -/
theorem parseDocument_implies_writerText_staysWithinNestingLaw
    (bs : List UInt8) (doc : FieldErrors.JsonVal)
    (h : FieldErrors.parseDocument bs = some doc) :
    WriterText.staysWithinNestingLaw bs = true := by
  rw [staysWithinNestingLaw_eq_staysWithinTheNestingLaw]
  exact FieldErrors.parseDocument_implies_staysWithinTheNestingLaw h

/-! ### String Decoder Equivalence (`WriterText.decodeJsonString` ↔ `FieldErrors.parseString`) -/

private theorem hexVal_eq_hexVal? (b : UInt8) :
    WriterText.hexVal b = FieldErrors.hexVal? b := by
  unfold WriterText.hexVal FieldErrors.hexVal?
  by_cases h1 : 48 ≤ b.toNat ∧ b.toNat ≤ 57
  · simp [h1]
  · by_cases h2 : 97 ≤ b.toNat ∧ b.toNat ≤ 102
    · have h2' : ¬ (65 ≤ b.toNat ∧ b.toNat ≤ 70) := by omega
      simp [h1, h2, h2']
    · by_cases h3 : 65 ≤ b.toNat ∧ b.toNat ≤ 70
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]

private theorem parseHex4_eq (xs : List UInt8) :
    WriterText.parseHex4 xs = FieldErrors.parseHex4 xs := by
  cases xs with
  | nil => rfl
  | cons b0 r0 => cases r0 with
    | nil => rfl
    | cons b1 r1 => cases r1 with
      | nil => rfl
      | cons b2 r2 => cases r2 with
        | nil => rfl
        | cons b3 rest =>
          unfold WriterText.parseHex4 FieldErrors.parseHex4
          simp only [← hexVal_eq_hexVal?]
          cases WriterText.hexVal b0 <;> simp
          cases WriterText.hexVal b1 <;> simp
          cases WriterText.hexVal b2 <;> simp
          cases WriterText.hexVal b3 <;> simp
          omega

private theorem hexVal_byte_safe {b : UInt8} {v : Nat} (h : WriterText.hexVal b = some v) :
    ¬ (b.toNat < 32) ∧ b ≠ 34 ∧ b ≠ 92 := by
  unfold WriterText.hexVal at h
  split at h <;> try (rename_i hc; exact ⟨by omega, fun heq => by subst heq; simp at hc, fun heq => by subst heq; simp at hc⟩)
  split at h <;> try (rename_i hc; exact ⟨by omega, fun heq => by subst heq; simp at hc, fun heq => by subst heq; simp at hc⟩)
  split at h <;> try (rename_i hc; exact ⟨by omega, fun heq => by subst heq; simp at hc, fun heq => by subst heq; simp at hc⟩)
  cases h

private theorem parseHex4_all_safe {xs rest : List UInt8} {val : Nat}
    (hp : WriterText.parseHex4 xs = some (val, rest)) :
    ∃ b0 b1 b2 b3, xs = b0 :: b1 :: b2 :: b3 :: rest ∧
      (¬ (b0.toNat < 32) ∧ b0 ≠ 34 ∧ b0 ≠ 92) ∧
      (¬ (b1.toNat < 32) ∧ b1 ≠ 34 ∧ b1 ≠ 92) ∧
      (¬ (b2.toNat < 32) ∧ b2 ≠ 34 ∧ b2 ≠ 92) ∧
      (¬ (b3.toNat < 32) ∧ b3 ≠ 34 ∧ b3 ≠ 92) := by
  cases xs with
  | nil => simp [WriterText.parseHex4] at hp
  | cons b0 r0 => cases r0 with
    | nil => simp [WriterText.parseHex4] at hp
    | cons b1 r1 => cases r1 with
      | nil => simp [WriterText.parseHex4] at hp
      | cons b2 r2 => cases r2 with
        | nil => simp [WriterText.parseHex4] at hp
        | cons b3 rs =>
          unfold WriterText.parseHex4 at hp
          cases h0 : WriterText.hexVal b0 <;> simp [h0] at hp
          cases h1 : WriterText.hexVal b1 <;> simp [h1] at hp
          cases h2 : WriterText.hexVal b2 <;> simp [h2] at hp
          cases h3 : WriterText.hexVal b3 <;> simp [h3] at hp
          rcases hp with ⟨_, rfl⟩
          exact ⟨b0, b1, b2, b3, rfl, hexVal_byte_safe h0, hexVal_byte_safe h1, hexVal_byte_safe h2, hexVal_byte_safe h3⟩

private theorem parseHex4_le_ffff {xs rest : List UInt8} {val : Nat}
    (h : WriterText.parseHex4 xs = some (val, rest)) : val ≤ 0xFFFF := by
  cases xs with
  | nil => simp [WriterText.parseHex4] at h
  | cons b0 r0 => cases r0 with
    | nil => simp [WriterText.parseHex4] at h
    | cons b1 r1 => cases r1 with
      | nil => simp [WriterText.parseHex4] at h
      | cons b2 r2 => cases r2 with
        | nil => simp [WriterText.parseHex4] at h
        | cons b3 rs =>
          unfold WriterText.parseHex4 at h
          have hv : ∀ b n, WriterText.hexVal b = some n → n ≤ 15 := by
            intro b n hb; unfold WriterText.hexVal at hb
            by_cases h1 : 48 ≤ b.toNat ∧ b.toNat ≤ 57
            · simp [h1] at hb; omega
            · by_cases h2 : 97 ≤ b.toNat ∧ b.toNat ≤ 102
              · simp [h1, h2] at hb; omega
              · by_cases h3 : 65 ≤ b.toNat ∧ b.toNat ≤ 70
                · simp [h1, h2, h3] at hb; omega
                · simp [h1, h2, h3] at hb
          cases h0 : WriterText.hexVal b0 <;> simp [h0] at h
          cases h1 : WriterText.hexVal b1 <;> simp [h1] at h
          cases h2 : WriterText.hexVal b2 <;> simp [h2] at h
          cases h3 : WriterText.hexVal b3 <;> simp [h3] at h
          rcases h with ⟨rfl, _⟩
          have := hv b0 _ h0; have := hv b1 _ h1; have := hv b2 _ h2; have := hv b3 _ h3
          omega

private theorem utf8EncodeCodepoint_eq (cp : Nat) (hcp : cp ≤ 0x10FFFF) :
    WriterText.utf8EncodeCodepoint cp =
      if 0xD800 ≤ cp ∧ cp ≤ 0xDFFF then none
      else some (FieldErrors.encodeUtf8Codepoint cp) := by
  unfold WriterText.utf8EncodeCodepoint FieldErrors.encodeUtf8Codepoint
  by_cases h1 : cp < 0x80
  · have hn : ¬ (0xD800 ≤ cp ∧ cp ≤ 0xDFFF) := by omega
    simp [h1, hn]
  · by_cases h2 : cp < 0x800
    · have hn : ¬ (0xD800 ≤ cp ∧ cp ≤ 0xDFFF) := by omega
      simp [h1, h2, hn]
    · by_cases h3 : 0xD800 ≤ cp ∧ cp ≤ 0xDFFF
      · simp [h1, h2, h3]
      · by_cases h4 : cp < 0x10000
        · simp [h1, h2, h3, h4]
        · simp [h1, h2, h3, h4, hcp]

inductive ValidRawContent : List UInt8 → Prop where
  | nil : ValidRawContent []
  | plain {b : UInt8} {rest : List UInt8} :
      ¬ (b.toNat < 32) → b ≠ 34 → b ≠ 92 → ValidRawContent rest → ValidRawContent (b :: rest)
  | pair {c : UInt8} {rest : List UInt8} :
      ValidRawContent rest → ValidRawContent (92 :: c :: rest)

private theorem validRawContent_append {xs ys : List UInt8}
    (hx : ValidRawContent xs) (hy : ValidRawContent ys) : ValidRawContent (xs ++ ys) := by
  induction hx with
  | nil => exact hy
  | plain h1 h2 h3 _ ih => exact ValidRawContent.plain h1 h2 h3 ih
  | pair _ ih => exact ValidRawContent.pair ih

private theorem validRawContent_drop_parseHex4 {xs rest : List UInt8} {val : Nat}
    (hp : WriterText.parseHex4 xs = some (val, rest)) (hv : ValidRawContent xs) :
    ValidRawContent rest := by
  rcases parseHex4_all_safe hp with ⟨b0, b1, b2, b3, rfl, h0, h1, h2, h3⟩
  cases hv with
  | pair _ => exact absurd rfl h0.2.2
  | plain _ _ _ hv1 => cases hv1 with
    | pair _ => exact absurd rfl h1.2.2
    | plain _ _ _ hv2 => cases hv2 with
      | pair _ => exact absurd rfl h2.2.2
      | plain _ _ _ hv3 => cases hv3 with
        | pair _ => exact absurd rfl h3.2.2
        | plain _ _ _ hvr => exact hvr

private theorem unescapeJsonText_backslash_u_none {rest0 : List UInt8}
    (hdec : WriterText.decodeUnicodeEscape rest0 = none) :
    WriterText.unescapeJsonText (92 :: 117 :: rest0) = none := by
  conv => lhs; rw [WriterText.unescapeJsonText.eq_def]
  simp
  split <;> simp_all

private theorem decodeUnicodeEscape_non_pair (rest0 rest1 : List UInt8) (val : Nat)
    (hp : WriterText.parseHex4 rest0 = some (val, rest1))
    (hhi : 0xD800 ≤ val ∧ val ≤ 0xDBFF)
    (hbad : ∀ rest2, rest1 ≠ 92 :: 117 :: rest2) :
    WriterText.decodeUnicodeEscape rest0 = none := by
  unfold WriterText.decodeUnicodeEscape
  rw [hp]
  dsimp only
  simp only [show (0xD800 ≤ val ∧ val ≤ 0xDBFF) = True from eq_true hhi, ↓reduceIte]
  cases rest1 with
  | nil => rfl
  | cons b0 r0 =>
    cases r0 with
    | nil =>
      by_cases hb0 : b0 = 92
      · subst hb0; rfl
      · split
        · next _ heq => exact absurd (List.cons.inj heq).1 hb0
        · rfl
    | cons b1 r1 =>
      by_cases hb0 : b0 = 92
      · subst hb0
        by_cases hb1 : b1 = 117
        · subst hb1; exact absurd rfl (hbad r1)
        · split
          · next rest1a heq =>
            have hr : rest1a = b1 :: r1 := (List.cons.inj heq).2.symm
            rw [hr]
            split
            · next _ heq2 => exact absurd (List.cons.inj heq2).1 hb1
            · rfl
          · rfl
      · split
        · next _ heq => exact absurd (List.cons.inj heq).1 hb0
        · rfl

private theorem decodeEscapesFuel_eq_unescapeJsonText
    (fuel : Nat) (raw acc : List UInt8)
    (hlen : raw.length ≤ fuel)
    (hgood : ValidRawContent raw) :
    FieldErrors.decodeEscapesFuel fuel raw acc =
      (fun xs => acc.reverse ++ xs) <$> WriterText.unescapeJsonText raw := by
  induction fuel generalizing raw acc with
  | zero =>
    have hnil : raw = [] := by cases raw with | nil => rfl | cons _ _ => simp at hlen
    subst hnil
    simp [FieldErrors.decodeEscapesFuel, WriterText.unescapeJsonText_nil]
  | succ fuel' ih =>
    cases raw with
    | nil =>
      simp [FieldErrors.decodeEscapesFuel, WriterText.unescapeJsonText_nil]
    | cons b rest =>
      cases hgood with
      | plain hge hne34 hne92 hgoodRest =>
        have hnot32 : ¬ (b < 32) := fun hlt => hge (UInt8.lt_iff_toNat_lt.mp hlt)
        rw [WriterText.unescapeJsonText_nonbackslash hne92]
        simp only [hnot32, beq_false_of_ne hne34]
        unfold FieldErrors.decodeEscapesFuel
        simp only [beq_false_of_ne hne92, Bool.false_eq_true, ↓reduceIte]
        rw [ih rest (b :: acc) (by simp at hlen; omega) hgoodRest]
        cases WriterText.unescapeJsonText rest <;> simp [List.append_assoc]
      | @pair esc rest0 hgood0 =>
        simp only [List.length_cons] at hlen
        by_cases hesc : esc = 117
        · subst hesc
          unfold FieldErrors.decodeEscapesFuel
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [← parseHex4_eq rest0]
          cases hp1 : WriterText.parseHex4 rest0 with
          | none =>
            have hdecN : WriterText.decodeUnicodeEscape rest0 = none := by
              simp [WriterText.decodeUnicodeEscape, hp1]
            rw [unescapeJsonText_backslash_u_none hdecN]
            simp
          | some pair1 =>
            rcases pair1 with ⟨val, rest1⟩
            have hvalLe := parseHex4_le_ffff hp1
            have hlen1 := WriterText.parseHex4_length hp1
            have hgood1 := validRawContent_drop_parseHex4 hp1 hgood0
            by_cases hlow : 0xDC00 ≤ val ∧ val ≤ 0xDFFF
            · have hnotHi : ¬ (0xD800 ≤ val ∧ val ≤ 0xDBFF) := by omega
              have hsur : 0xD800 ≤ val ∧ val ≤ 0xDFFF := by omega
              have hutf : WriterText.utf8EncodeCodepoint val = none := by
                rw [utf8EncodeCodepoint_eq val (by omega)]; simp [hsur]
              have hdecN : WriterText.decodeUnicodeEscape rest0 = none := by
                simp [WriterText.decodeUnicodeEscape, hp1, hnotHi, hutf]
              rw [unescapeJsonText_backslash_u_none hdecN]
              simp [hlow]
            · by_cases hhi : 0xD800 ≤ val ∧ val ≤ 0xDBFF
              · simp only [hlow, hhi]
                cases rest1 with
                | nil =>
                  have hdecN : WriterText.decodeUnicodeEscape rest0 = none :=
                    decodeUnicodeEscape_non_pair rest0 [] val hp1 hhi (fun _ h => by cases h)
                  rw [unescapeJsonText_backslash_u_none hdecN]; rfl
                | cons b92 rest1a =>
                  cases rest1a with
                  | nil =>
                    have hdecN : WriterText.decodeUnicodeEscape rest0 = none :=
                      decodeUnicodeEscape_non_pair rest0 [b92] val hp1 hhi (fun _ h => by cases h)
                    rw [unescapeJsonText_backslash_u_none hdecN]; rfl
                  | cons b117 rest2 =>
                    by_cases hpair : b92 = 92 ∧ b117 = 117
                    · rcases hpair with ⟨rfl, rfl⟩
                      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
                      rw [← parseHex4_eq rest2]
                      cases hp2 : WriterText.parseHex4 rest2 with
                      | none =>
                        have hdecN : WriterText.decodeUnicodeEscape rest0 = none := by
                          simp [WriterText.decodeUnicodeEscape, hp1, hhi, hp2]
                        rw [unescapeJsonText_backslash_u_none hdecN]; rfl
                      | some pair2 =>
                        rcases pair2 with ⟨lo, rest3⟩
                        have hlen2 := WriterText.parseHex4_length hp2
                        cases hgood1 with
                        | plain _ _ hne _ => exact absurd rfl hne
                        | pair hgood2 =>
                          have hgood3 := validRawContent_drop_parseHex4 hp2 hgood2
                          by_cases hlo : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF
                          · have hcpLe : 0x10000 + (val - 0xD800) * 1024 + (lo - 0xDC00) ≤ 0x10FFFF := by omega
                            have hnotSur : ¬ (0xD800 ≤ 0x10000 + (val - 0xD800) * 1024 + (lo - 0xDC00) ∧
                                0x10000 + (val - 0xD800) * 1024 + (lo - 0xDC00) ≤ 0xDFFF) := by omega
                            have hutf : WriterText.utf8EncodeCodepoint (0x10000 + (val - 0xD800) * 1024 + (lo - 0xDC00)) =
                                some (FieldErrors.encodeUtf8Codepoint (0x10000 + (val - 0xD800) * 1024 + (lo - 0xDC00))) := by
                              rw [utf8EncodeCodepoint_eq _ hcpLe]; simp [hnotSur]
                            have hdecS : WriterText.decodeUnicodeEscape rest0 =
                                some (FieldErrors.encodeUtf8Codepoint (0x10000 + (val - 0xD800) * 1024 + (lo - 0xDC00)), rest3) := by
                              simp [WriterText.decodeUnicodeEscape, hp1, hhi, hp2, hlo, hutf]
                            rw [WriterText.unescapeJsonText_backslash_u hdecS]
                            simp only [hlo]
                            have hrec := ih rest3 ((FieldErrors.encodeUtf8Codepoint (0x10000 + (val - 0xD800) * 1024 + (lo - 0xDC00))).reverse ++ acc)
                              (by simp only [List.length_cons] at hlen1 hlen2; omega) hgood3
                            rw [hrec]
                            cases WriterText.unescapeJsonText rest3 <;> simp [List.append_assoc]
                          · have hdecN : WriterText.decodeUnicodeEscape rest0 = none := by
                              simp [WriterText.decodeUnicodeEscape, hp1, hhi, hp2, hlo]
                            rw [unescapeJsonText_backslash_u_none hdecN]; simp [hlo]
                    · have hnotPair : (b92 == 92 && b117 == 117) = false := by
                        by_cases hb92 : b92 = 92
                        · subst hb92; have h117 : b117 ≠ 117 := fun h => hpair ⟨rfl, h⟩; simp [beq_false_of_ne h117]
                        · simp [beq_false_of_ne hb92]
                      have hdecN : WriterText.decodeUnicodeEscape rest0 = none :=
                        decodeUnicodeEscape_non_pair rest0 (b92 :: b117 :: rest2) val hp1 hhi
                          (fun _ h => hpair ⟨(List.cons.inj h).1, (List.cons.inj (List.cons.inj h).2).1⟩)
                      rw [unescapeJsonText_backslash_u_none hdecN]
                      simp [hnotPair]
              · have hnotSur : ¬ (0xD800 ≤ val ∧ val ≤ 0xDFFF) := by omega
                have hutf : WriterText.utf8EncodeCodepoint val =
                    some (FieldErrors.encodeUtf8Codepoint val) := by
                  rw [utf8EncodeCodepoint_eq val (by omega)]; simp [hnotSur]
                have hdecS : WriterText.decodeUnicodeEscape rest0 =
                    some (FieldErrors.encodeUtf8Codepoint val, rest1) := by
                  simp [WriterText.decodeUnicodeEscape, hp1, hhi, hutf]
                rw [WriterText.unescapeJsonText_backslash_u hdecS]
                simp only [hlow, hhi]
                have hrec := ih rest1 ((FieldErrors.encodeUtf8Codepoint val).reverse ++ acc) (by omega) hgood1
                rw [hrec]
                cases WriterText.unescapeJsonText rest1 <;> simp [List.append_assoc]
        · rw [WriterText.unescapeJsonText_backslash_char hesc]
          unfold FieldErrors.decodeEscapesFuel
          simp only [beq_false_of_ne hesc, Bool.false_eq_true, ↓reduceIte]
          unfold FieldErrors.decodeSimpleEscape
          by_cases h34 : esc = 34
          · subst h34; simp; rw [ih rest0 (34 :: acc) (by omega) hgood0]; cases WriterText.unescapeJsonText rest0 <;> simp [List.append_assoc]
          by_cases h92' : esc = 92
          · subst h92'; simp; rw [ih rest0 (92 :: acc) (by omega) hgood0]; cases WriterText.unescapeJsonText rest0 <;> simp [List.append_assoc]
          by_cases h47 : esc = 47
          · subst h47; simp; rw [ih rest0 (47 :: acc) (by omega) hgood0]; cases WriterText.unescapeJsonText rest0 <;> simp [List.append_assoc]
          by_cases h98 : esc = 98
          · subst h98; simp; rw [ih rest0 (8 :: acc) (by omega) hgood0]; cases WriterText.unescapeJsonText rest0 <;> simp [List.append_assoc]
          by_cases h102 : esc = 102
          · subst h102; simp; rw [ih rest0 (12 :: acc) (by omega) hgood0]; cases WriterText.unescapeJsonText rest0 <;> simp [List.append_assoc]
          by_cases h110 : esc = 110
          · subst h110; simp; rw [ih rest0 (10 :: acc) (by omega) hgood0]; cases WriterText.unescapeJsonText rest0 <;> simp [List.append_assoc]
          by_cases h114 : esc = 114
          · subst h114; simp; rw [ih rest0 (13 :: acc) (by omega) hgood0]; cases WriterText.unescapeJsonText rest0 <;> simp [List.append_assoc]
          by_cases h116 : esc = 116
          · subst h116; simp; rw [ih rest0 (9 :: acc) (by omega) hgood0]; cases WriterText.unescapeJsonText rest0 <;> simp [List.append_assoc]
          simp [beq_false_of_ne h34, beq_false_of_ne h92', beq_false_of_ne h47,
            beq_false_of_ne h98, beq_false_of_ne h102, beq_false_of_ne h110,
            beq_false_of_ne h114, beq_false_of_ne h116]

private theorem unescapeJsonText_plain (raw : List UInt8)
    (hp : ∀ b ∈ raw, ¬ (b.toNat < 32) ∧ b ≠ 34 ∧ b ≠ 92) :
    WriterText.unescapeJsonText raw = some raw := by
  induction raw with
  | nil => exact WriterText.unescapeJsonText_nil
  | cons b rest ih =>
    have hb := hp b (by simp)
    have hnot32 : ¬ (b < 32) := fun hlt => hb.1 (UInt8.lt_iff_toNat_lt.mp hlt)
    rw [WriterText.unescapeJsonText_nonbackslash hb.2.2]
    simp [hnot32, beq_false_of_ne hb.2.1, ih (fun x hx => hp x (by simp [hx]))]

private theorem unescapeJsonText_validRaw_aux (n : Nat) :
    ∀ (inner : List UInt8) (s : List UInt8),
      inner.length ≤ n →
      WriterText.unescapeJsonText inner = some s →
      ValidRawContent inner := by
  induction n with
  | zero =>
    intro inner _ hlen _
    cases inner with | nil => exact ValidRawContent.nil | cons _ _ => simp at hlen
  | succ n ih =>
    intro inner s hlen hu
    cases inner with
    | nil => exact ValidRawContent.nil
    | cons b rest =>
      by_cases hb : b = 92
      · subst hb
        cases rest with
        | nil =>
          rw [WriterText.unescapeJsonText.eq_def] at hu
          simp at hu
        | cons c rest0 =>
          apply ValidRawContent.pair
          by_cases hc : c = 117
          · subst hc
            cases hdec : WriterText.decodeUnicodeEscape rest0 with
            | none => rw [unescapeJsonText_backslash_u_none hdec] at hu; cases hu
            | some pair =>
              rcases pair with ⟨bytes, rem⟩
              rw [WriterText.unescapeJsonText_backslash_u hdec] at hu
              have huEx : ∃ s', WriterText.unescapeJsonText rem = some s' := by
                cases hu' : WriterText.unescapeJsonText rem with
                | none => simp [hu'] at hu
                | some s' => exact ⟨s', rfl⟩
              rcases huEx with ⟨s', hu'⟩
              have hdec0 := hdec
              unfold WriterText.decodeUnicodeEscape at hdec
              cases hp1 : WriterText.parseHex4 rest0 with
              | none => simp [hp1] at hdec
              | some p1 =>
                rcases p1 with ⟨val, rest1⟩
                have hlen1 := WriterText.parseHex4_length hp1
                rcases parseHex4_all_safe hp1 with ⟨b0, b1, b2, b3, hr0, h0, h1, h2, h3⟩
                subst hr0
                simp only [hp1] at hdec
                by_cases hsur : 0xD800 ≤ val ∧ val ≤ 0xDBFF
                · simp only [show (0xD800 ≤ val ∧ val ≤ 0xDBFF) = True from eq_true hsur, ↓reduceIte] at hdec
                  cases rest1 with
                  | nil =>
                    have hdn := decodeUnicodeEscape_non_pair (b0 :: b1 :: b2 :: b3 :: []) [] val hp1 hsur (fun _ h => by cases h)
                    rw [hdn] at hdec0; cases hdec0
                  | cons b92 rest1a =>
                    cases rest1a with
                    | nil =>
                      have hdn := decodeUnicodeEscape_non_pair (b0 :: b1 :: b2 :: b3 :: [b92]) [b92] val hp1 hsur (fun _ h => by cases h)
                      rw [hdn] at hdec0; cases hdec0
                    | cons b117 rest2 =>
                      by_cases hpair : b92 = 92 ∧ b117 = 117
                      · rcases hpair with ⟨rfl, rfl⟩
                        simp only at hdec
                        cases hp2 : WriterText.parseHex4 rest2 with
                        | none => simp [hp2] at hdec
                        | some p2 =>
                          rcases p2 with ⟨lo, rest3⟩
                          have hlen2 := WriterText.parseHex4_length hp2
                          rcases parseHex4_all_safe hp2 with ⟨c0, c1, c2, c3, hr2, g0, g1, g2, g3⟩
                          subst hr2
                          simp only [hp2] at hdec
                          by_cases hlo : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF
                          · simp only [show (0xDC00 ≤ lo ∧ lo ≤ 0xDFFF) = True from eq_true hlo, ↓reduceIte] at hdec
                            split at hdec
                            · rcases hdec with ⟨_, rfl⟩
                              exact ValidRawContent.plain h0.1 h0.2.1 h0.2.2
                                (ValidRawContent.plain h1.1 h1.2.1 h1.2.2
                                  (ValidRawContent.plain h2.1 h2.2.1 h2.2.2
                                    (ValidRawContent.plain h3.1 h3.2.1 h3.2.2
                                      (ValidRawContent.pair
                                        (ValidRawContent.plain g0.1 g0.2.1 g0.2.2
                                          (ValidRawContent.plain g1.1 g1.2.1 g1.2.2
                                            (ValidRawContent.plain g2.1 g2.2.1 g2.2.2
                                              (ValidRawContent.plain g3.1 g3.2.1 g3.2.2
                                                (ih rem s' (by simp only [List.length_cons] at hlen hlen1 hlen2; omega) hu')))))))))
                            · cases hdec
                          · simp only [show (0xDC00 ≤ lo ∧ lo ≤ 0xDFFF) = False from eq_false hlo, ↓reduceIte] at hdec
                            cases hdec
                      · have hdn := decodeUnicodeEscape_non_pair (b0 :: b1 :: b2 :: b3 :: b92 :: b117 :: rest2)
                          (b92 :: b117 :: rest2) val hp1 hsur
                          (fun _ h => hpair ⟨(List.cons.inj h).1, (List.cons.inj (List.cons.inj h).2).1⟩)
                        rw [hdn] at hdec0; cases hdec0
                · simp only [show (0xD800 ≤ val ∧ val ≤ 0xDBFF) = False from eq_false hsur, ↓reduceIte] at hdec
                  split at hdec
                  · rcases hdec with ⟨_, rfl⟩
                    exact ValidRawContent.plain h0.1 h0.2.1 h0.2.2
                      (ValidRawContent.plain h1.1 h1.2.1 h1.2.2
                        (ValidRawContent.plain h2.1 h2.2.1 h2.2.2
                          (ValidRawContent.plain h3.1 h3.2.1 h3.2.2
                            (ih rem s' (by simp only [List.length_cons] at hlen hlen1; omega) hu'))))
                  · cases hdec
          · rw [WriterText.unescapeJsonText_backslash_char hc] at hu
            have hu' : ∃ s', WriterText.unescapeJsonText rest0 = some s' := by
              cases hres : WriterText.unescapeJsonText rest0 with
              | none =>
                rw [hres] at hu
                simp at hu
              | some s' => exact ⟨s', rfl⟩
            rcases hu' with ⟨s', hu'⟩
            exact ih rest0 s' (by simp at hlen; omega) hu'
      · rw [WriterText.unescapeJsonText_nonbackslash hb] at hu
        by_cases hlt : b < 32
        · simp [hlt] at hu
        · by_cases hq : b = 34
          · subst hq; simp at hu
          · simp only [hlt] at hu
            cases hu' : WriterText.unescapeJsonText rest with
            | none => rw [hu'] at hu; simp at hu
            | some s' =>
              have hnot32 : ¬ (b.toNat < 32) := fun h => hlt (UInt8.lt_iff_toNat_lt.mpr h)
              exact ValidRawContent.plain hnot32 hq hb (ih rest s' (by simp at hlen; omega) hu')

private theorem scanStringRaw_other (b : UInt8) (rest acc : List UInt8) (curEsc : Bool)
    (h34 : b ≠ 34) (h92 : b ≠ 92) :
    FieldErrors.scanStringRaw (b :: rest) acc curEsc =
      if b.toNat < 32 then none else FieldErrors.scanStringRaw rest (b :: acc) curEsc := by
  conv => lhs; unfold FieldErrors.scanStringRaw
  split
  · next heq => cases heq
  · next heq => exact absurd (List.cons.inj heq).1 h34
  · next heq => exact absurd (List.cons.inj heq).1 h92
  · next heq => exact absurd (List.cons.inj heq).1 h92
  · next heq => rcases List.cons.inj heq with ⟨rfl, rfl⟩; rfl

private theorem scanStringRaw_forward_nil_aux (n : Nat) :
    ∀ (bs acc raw : List UInt8) (curEsc outEsc : Bool),
      bs.length ≤ n →
      ValidRawContent acc.reverse →
      (curEsc = false → ∀ b ∈ acc, ¬ (b.toNat < 32) ∧ b ≠ 34 ∧ b ≠ 92) →
      FieldErrors.scanStringRaw bs acc curEsc = some (raw, outEsc, []) →
      ValidRawContent raw ∧
      raw ++ [34] = acc.reverse ++ bs ∧
      (outEsc = false → ∀ b ∈ raw, ¬ (b.toNat < 32) ∧ b ≠ 34 ∧ b ≠ 92) := by
  induction n with
  | zero =>
    intro bs acc raw curEsc outEsc hlen _ _ h
    cases bs with
    | nil => simp [FieldErrors.scanStringRaw] at h
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro bs acc raw curEsc outEsc hlen hAcc hAccEsc h
    cases bs with
    | nil => simp [FieldErrors.scanStringRaw] at h
    | cons b rest =>
      by_cases h34 : b = 34
      · subst h34
        unfold FieldErrors.scanStringRaw at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, hrem⟩
        subst hrem
        exact ⟨hAcc, by simp, fun hf b' hb' => hAccEsc hf b' (List.mem_reverse.mp hb')⟩
      · by_cases hb92 : b = 92
        · subst hb92
          cases rest with
          | nil => simp [FieldErrors.scanStringRaw] at h
          | cons b2 rest0 =>
            have hStep : FieldErrors.scanStringRaw (92 :: b2 :: rest0) acc curEsc =
                FieldErrors.scanStringRaw rest0 (b2 :: 92 :: acc) true := by
              simp [FieldErrors.scanStringRaw]
            rw [hStep] at h
            have hAcc' : ValidRawContent (b2 :: 92 :: acc).reverse := by
              simp only [List.reverse_cons, List.append_assoc]
              exact validRawContent_append hAcc (ValidRawContent.pair ValidRawContent.nil)
            have hrec := ih rest0 (b2 :: 92 :: acc) raw true outEsc
              (by simp at hlen; omega) hAcc' (fun hf => by cases hf) h
            refine ⟨hrec.1, ?_, hrec.2.2⟩
            rw [hrec.2.1]
            simp [List.append_assoc]
        · rw [scanStringRaw_other b rest acc curEsc h34 hb92] at h
          by_cases hlt : b.toNat < 32
          · simp [hlt] at h
          · simp only [hlt, ↓reduceIte] at h
            have hAcc' : ValidRawContent (b :: acc).reverse := by
              simp only [List.reverse_cons]
              exact validRawContent_append hAcc (ValidRawContent.plain hlt h34 hb92 ValidRawContent.nil)
            have hEsc' : curEsc = false → ∀ x ∈ b :: acc, ¬ (x.toNat < 32) ∧ x ≠ 34 ∧ x ≠ 92 := by
              intro hf x hx
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact ⟨hlt, h34, hb92⟩
              · exact hAccEsc hf x hx
            have hrec := ih rest (b :: acc) raw curEsc outEsc
              (by simp at hlen; omega) hAcc' hEsc' h
            refine ⟨hrec.1, ?_, hrec.2.2⟩
            rw [hrec.2.1]
            simp [List.append_assoc]

private theorem scanStringRaw_forward_nil
    (bs acc raw : List UInt8) (curEsc outEsc : Bool)
    (hAcc : ValidRawContent acc.reverse)
    (hAccEsc : curEsc = false → ∀ b ∈ acc, ¬ (b.toNat < 32) ∧ b ≠ 34 ∧ b ≠ 92)
    (h : FieldErrors.scanStringRaw bs acc curEsc = some (raw, outEsc, [])) :
    ValidRawContent raw ∧
    raw ++ [34] = acc.reverse ++ bs ∧
    (outEsc = false → ∀ b ∈ raw, ¬ (b.toNat < 32) ∧ b ≠ 34 ∧ b ≠ 92) :=
  scanStringRaw_forward_nil_aux bs.length bs acc raw curEsc outEsc (Nat.le_refl _) hAcc hAccEsc h

private theorem scanStringRaw_backward_valid
    (inner acc : List UInt8) (curEsc : Bool) (hv : ValidRawContent inner) :
    ∃ outEsc, FieldErrors.scanStringRaw (inner ++ [34]) acc curEsc = some (acc.reverse ++ inner, outEsc, []) := by
  induction hv generalizing acc curEsc with
  | nil => exact ⟨curEsc, by simp [FieldErrors.scanStringRaw]⟩
  | @plain b rest hn32 hne34 hne92 _ ih =>
    rcases ih (b :: acc) curEsc with ⟨outEsc, hrec⟩
    refine ⟨outEsc, ?_⟩
    simp only [List.cons_append]
    rw [scanStringRaw_other b (rest ++ [34]) acc curEsc hne34 hne92]
    simp only [hn32, ↓reduceIte, hrec, List.reverse_cons, List.append_assoc]
    rfl
  | @pair c rest _ ih =>
    rcases ih (c :: 92 :: acc) true with ⟨outEsc, hrec⟩
    refine ⟨outEsc, ?_⟩
    simp only [List.cons_append]
    unfold FieldErrors.scanStringRaw
    simpa [List.append_assoc] using hrec

/-- Cross-module theorem 3: on any input without leading JSON whitespace,
    `WriterText.decodeJsonString` and `FieldErrors.parseString` (consuming the full input)
    accept the exact same strings and decode the exact same byte sequence. -/
theorem decodeJsonString_iff_parseString (bs s : List UInt8)
    (hNoWs : FieldErrors.skipWhitespace bs = bs) :
    WriterText.decodeJsonString bs = some s ↔ FieldErrors.parseString bs = some (s, []) := by
  constructor
  · intro h
    cases bs with
    | nil => simp [WriterText.decodeJsonString] at h
    | cons b0 rest =>
      by_cases hb0 : b0 = 34
      · subst hb0
        unfold WriterText.decodeJsonString at h
        cases hrev : rest.reverse with
        | nil => simp [hrev] at h
        | cons lastByte revInner =>
          by_cases hlast : lastByte = 34
          · subst hlast
            simp only [hrev] at h
            have hrest : rest = revInner.reverse ++ [34] := by
              have := congrArg List.reverse hrev
              simpa using this
            rw [FieldErrors.parseString, hNoWs]
            rw [hrest]
            have hv := unescapeJsonText_validRaw_aux revInner.reverse.length revInner.reverse s (Nat.le_refl _) h
            rcases scanStringRaw_backward_valid revInner.reverse [] false hv with ⟨outEsc, hscan⟩
            simp only [hscan, List.reverse_nil, List.nil_append]
            cases outEsc
            · simp only [Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
              have hfw := scanStringRaw_forward_nil (revInner.reverse ++ [34]) [] revInner.reverse false false
                ValidRawContent.nil (fun _ _ hx => by cases hx) hscan
              have hplain' := unescapeJsonText_plain revInner.reverse (hfw.2.2 rfl)
              rw [hplain'] at h; exact ⟨Option.some.inj h, trivial⟩
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hde := decodeEscapesFuel_eq_unescapeJsonText revInner.reverse.length revInner.reverse [] (Nat.le_refl _) hv
              rw [hde, h]
              simp
          · simp only [hrev] at h
            split at h
            · next heq => exact absurd (List.cons.inj heq).1 hlast
            · cases h
      · unfold WriterText.decodeJsonString at h
        split at h
        · next heq => exact absurd (List.cons.inj heq).1 hb0
        · cases h
  · intro h
    rw [FieldErrors.parseString, hNoWs] at h
    cases bs with
    | nil => simp at h
    | cons b0 rest =>
      by_cases hb0 : b0 = 34
      · subst hb0
        cases hscan : FieldErrors.scanStringRaw rest [] false with
        | none => simp [hscan] at h
        | some tup =>
          rcases tup with ⟨raw, outEsc, rem⟩
          simp only [hscan] at h
          have hrem : rem = [] := by
            cases outEsc
            · simp at h; exact h.2
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              cases hdec : FieldErrors.decodeEscapesFuel raw.length raw [] <;> simp [hdec] at h
              exact h.2
          subst hrem
          have hfw := scanStringRaw_forward_nil rest [] raw false outEsc
            ValidRawContent.nil (fun _ _ hx => by cases hx) hscan
          simp only [List.reverse_nil, List.nil_append] at hfw
          have hrev : rest.reverse = 34 :: raw.reverse := by
            simpa using (congrArg List.reverse hfw.2.1).symm
          unfold WriterText.decodeJsonString
          simp only [hrev, List.reverse_reverse]
          cases outEsc
          · simp only [Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩
            exact unescapeJsonText_plain raw (hfw.2.2 rfl)
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            cases hdec : FieldErrors.decodeEscapesFuel raw.length raw [] with
            | none => simp [hdec] at h
            | some dec =>
              simp only [hdec, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩
              rw [decodeEscapesFuel_eq_unescapeJsonText raw.length raw [] (Nat.le_refl _) hfw.1] at hdec
              simp only [List.reverse_nil, List.nil_append] at hdec
              cases hu : WriterText.unescapeJsonText raw with
              | none => simp [hu] at hdec
              | some s' =>
                rw [hu] at hdec
                change some s' = some dec at hdec
                cases hdec
                rfl
      · exfalso
        split at h
        · next heq => exact absurd (List.cons.inj heq).1 hb0
        · cases h

/-- Cross-module theorem 4: end-to-end encoder→parser round-trip through
    `WriterText.encodeJsonString` into `FieldErrors.parseDocument`. -/
theorem parseDocument_encodeJsonString (s : List UInt8) :
    FieldErrors.parseDocument (WriterText.encodeJsonString s) = some (.str s) := by
  have hnest : FieldErrors.staysWithinTheNestingLaw (WriterText.encodeJsonString s) = true := by
    rw [← staysWithinNestingLaw_eq_staysWithinTheNestingLaw]
    exact WriterText.staysWithinNestingLaw_encodeJsonString s
  have hform := (WriterText.encodeJsonString_spec s).1
  have hne : (WriterText.encodeJsonString s).isEmpty = false := by
    rw [hform]; simp
  have hnoWs : FieldErrors.skipWhitespace (WriterText.encodeJsonString s) =
      WriterText.encodeJsonString s := by
    rw [hform]
    simp only [List.cons_append, List.nil_append, FieldErrors.skipWhitespace]
    have hws34 : FieldErrors.isJsonWs WriterText.byteQuote = false := by decide
    simp [hws34]
  have hpstr : FieldErrors.parseString (WriterText.encodeJsonString s) = some (s, []) :=
    (decodeJsonString_iff_parseString (WriterText.encodeJsonString s) s hnoWs).mp
      (WriterText.decode_encodeJsonString s)
  have hAny : FieldErrors.parseAny FieldErrors.jsonMaximumNestingDepth (WriterText.encodeJsonString s) =
      some (.str s, []) := by
    have hformCons : WriterText.encodeJsonString s =
        WriterText.byteQuote :: (WriterText.escapeJsonText s ++ [WriterText.byteQuote]) := by
      rw [hform]; simp
    conv => lhs; unfold FieldErrors.parseAny
    simp only [hnoWs]
    rw [hformCons]
    dsimp only
    have h123 : (WriterText.byteQuote == 123) = false := by decide
    have h91 : (WriterText.byteQuote == 91) = false := by decide
    have h34 : (WriterText.byteQuote == 34) = true := by decide
    simp only [h123, h91, h34, Bool.false_eq_true, ↓reduceIte]
    rw [← hformCons, hpstr]
  unfold FieldErrors.parseDocument
  simp [hne, hnest, hAny, FieldErrors.skipWhitespace]

/-! ## 2. Real Number Wire Text (`normalize_the_real_number_wire_text` & `the_real_number_wire_text`) -/

def findExpByteAux : List UInt8 → Nat → Option Nat
  | [], _ => none
  | b :: rest, idx => if b == 101 || b == 69 then some idx else findExpByteAux rest (idx + 1)

def stripPrefixByte (target : UInt8) : List UInt8 → List UInt8
  | b :: rest => if b == target then rest else b :: rest
  | [] => []

def trimLeftByte (target : UInt8) : List UInt8 → List UInt8
  | [] => []
  | b :: rest => if b == target then trimLeftByte target rest else b :: rest

def splitExpSign : List UInt8 → List UInt8 × List UInt8
  | 45 :: rest => ([45], rest)
  | x => ([], x)

/-- Exact mirror of `normalize_the_real_number_wire_text` in `src/json_to.c3:401-428`. -/
def normalizeRealNumberWireText (bs : List UInt8) : List UInt8 :=
  match findExpByteAux bs 0 with
  | some expIdx =>
    let mantissa := bs.take expIdx
    let rawExp := stripPrefixByte 43 (bs.drop (expIdx + 1))
    let se := splitExpSign rawExp
    let sign := se.1
    let expRest := se.2
    let trimmedExp :=
      if expRest.isEmpty then expRest
      else
        let t := trimLeftByte 48 expRest
        if t.isEmpty then [48] else t
    mantissa ++ [101] ++ sign ++ trimmedExp
  | none =>
    if (46 : UInt8) ∈ bs then bs else bs ++ [46, 48]

inductive FloatWireInput where
  | finite (shortestToken : List UInt8)
  | nan
  | posInf
  | negInf
  deriving DecidableEq, Repr

/-- Exact mirror of `the_real_number_wire_text` in `src/json_to.c3:378-399`. -/
def theRealWireText : FloatWireInput → List UInt8
  | .finite tok => normalizeRealNumberWireText tok
  | .nan => [110, 117, 108, 108]
  | .posInf => [110, 117, 108, 108]
  | .negInf => [110, 117, 108, 108]

theorem theRealWireText_nonfinite_is_null :
    theRealWireText .nan = [110, 117, 108, 108] ∧
    theRealWireText .posInf = [110, 117, 108, 108] ∧
    theRealWireText .negInf = [110, 117, 108, 108] :=
  ⟨rfl, rfl, rfl⟩

private theorem findExpByteAux_append_none (xs ys : List UInt8) (k : Nat)
    (hx : ∀ b ∈ xs, b ≠ 101 ∧ b ≠ 69) :
    findExpByteAux (xs ++ ys) k = findExpByteAux ys (k + xs.length) := by
  induction xs generalizing k with
  | nil => simp
  | cons b rest ih =>
    have hb := hx b (by simp)
    simp only [List.cons_append, findExpByteAux, beq_false_of_ne hb.1, beq_false_of_ne hb.2,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    rw [ih (k + 1) (fun z hz => hx z (by simp [hz]))]
    simp [Nat.add_comm, Nat.add_left_comm]

private theorem findExpByteAux_offset_add (xs : List UInt8) (k j : Nat) :
    findExpByteAux xs (k + j) = (· + k) <$> findExpByteAux xs j := by
  induction xs generalizing j with
  | nil => rfl
  | cons b rest ih =>
    unfold findExpByteAux
    by_cases he : (b == 101 || b == 69) = true
    · simp [he, Nat.add_comm]
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      have hsub := ih (j + 1)
      simpa [Nat.add_assoc] using hsub

private theorem stripPrefixByte_no_head (c : UInt8) (xs : List UInt8)
    (h : ∀ b ∈ xs, b ≠ c) : stripPrefixByte c xs = xs := by
  cases xs with
  | nil => rfl
  | cons x rx =>
    have hx := h x (by simp)
    simp [stripPrefixByte, beq_false_of_ne hx]

private theorem trimLeftByte_mem {c x : UInt8} {xs : List UInt8}
    (h : x ∈ trimLeftByte c xs) : x ∈ xs := by
  induction xs with
  | nil => simp [trimLeftByte] at h
  | cons a rx ih =>
    unfold trimLeftByte at h
    by_cases ha : a = c
    · subst ha
      simp only [beq_self_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)
    · simp only [beq_false_of_ne ha, Bool.false_eq_true, ↓reduceIte] at h
      exact h

private theorem trimLeftByte_head_ne (c : UInt8) (xs : List UInt8) :
    ∀ b rest, trimLeftByte c xs = b :: rest → b ≠ c := by
  induction xs with
  | nil => intro b rest h; simp [trimLeftByte] at h
  | cons a rx ih =>
    intro b rest h
    unfold trimLeftByte at h
    by_cases ha : a = c
    · subst ha; simp only [beq_self_eq_true, ↓reduceIte] at h; exact ih b rest h
    · simp only [beq_false_of_ne ha, Bool.false_eq_true, ↓reduceIte] at h
      rcases List.cons.inj h with ⟨rfl, _⟩; exact ha

private theorem trimLeftByte_idempotent (c : UInt8) (xs : List UInt8) :
    trimLeftByte c (trimLeftByte c xs) = trimLeftByte c xs := by
  cases h : trimLeftByte c xs with
  | nil => rfl
  | cons b rest =>
    have hb : b ≠ c := trimLeftByte_head_ne c xs b rest h
    simp [trimLeftByte, beq_false_of_ne hb]

private theorem drop_append_one_eq {α : Type} (xs : List α) (mid : α) (ys : List α) :
    (xs ++ [mid] ++ ys).drop (xs.length + 1) = ys := by
  induction xs with
  | nil => rfl
  | cons x rx ih =>
    have hlen : ((x :: rx).length + 1) = (rx.length + 1) + 1 := by
      simp [List.length_cons]
    rw [List.cons_append, List.cons_append, hlen, List.drop_succ_cons]
    exact ih

/-- Idempotence of `normalizeRealNumberWireText` when the mantissa itself has no `'e'`/`'E'`
    and any exponent digits contain no `'e'`/`'E'`, `'+'`, or `'-'` after the optional leading sign. -/
theorem normalizeRealNumberWireText_idempotent (bs : List UInt8)
    (hCleanExp : ∀ idx, findExpByteAux bs 0 = some idx →
      (∀ b ∈ bs.take idx, b ≠ 101 ∧ b ≠ 69) ∧
      (∀ b ∈ bs.drop (idx + 1), b ≠ 101 ∧ b ≠ 69) ∧
      (∀ b ∈ (bs.drop (idx + 1)).drop 1, b ≠ 43 ∧ b ≠ 45)) :
    normalizeRealNumberWireText (normalizeRealNumberWireText bs) =
      normalizeRealNumberWireText bs := by
  unfold normalizeRealNumberWireText
  cases hf : findExpByteAux bs 0 with
  | none =>
    simp only
    by_cases hd : (46 : UInt8) ∈ bs
    · simp [hd, hf]
    · simp only [hd, ↓reduceIte]
      have hnoE : ∀ b ∈ bs, b ≠ 101 ∧ b ≠ 69 := by
        have hgo : ∀ (xs : List UInt8) (k : Nat), findExpByteAux xs k = none → ∀ b ∈ xs, b ≠ 101 ∧ b ≠ 69 := by
          intro xs; induction xs with
          | nil => intro _ _ _ h; simp at h
          | cons x rx ih =>
            intro k hk b hb
            unfold findExpByteAux at hk
            by_cases he : (x == 101 || x == 69) = true
            · simp [he] at hk
            · simp only [he, Bool.false_eq_true, ↓reduceIte] at hk
              simp only [List.mem_cons] at hb
              rcases hb with rfl | hb
              · simp at he; exact he
              · exact ih (k + 1) hk b hb
        exact hgo bs 0 hf
      have hf2 : findExpByteAux (bs ++ [46, 48]) 0 = none := by
        rw [findExpByteAux_append_none bs [46, 48] 0 hnoE]
        rfl
      have h46 : (46 : UInt8) ∈ bs ++ [46, 48] := by simp
      conv => lhs; unfold normalizeRealNumberWireText
      simp only [hf2, h46, ↓reduceIte]
  | some expIdx =>
    dsimp only
    have hcl := hCleanExp expIdx hf
    have hmClean : ∀ b ∈ bs.take expIdx, b ≠ 101 ∧ b ≠ 69 := hcl.1
    let mantissa := bs.take expIdx
    let tail := bs.drop (expIdx + 1)
    let rawExp := stripPrefixByte 43 tail
    have hRawNoPlus : ∀ b ∈ rawExp, b ≠ 43 := by
      cases htail : tail with
      | nil => simp [rawExp, htail, stripPrefixByte]
      | cons t0 rt =>
        by_cases h43 : t0 = 43
        · subst h43
          have hraw : rawExp = rt := by simp [rawExp, htail, stripPrefixByte]
          rw [hraw]
          intro b hb
          have hdrop : tail.drop 1 = rt := by simp [htail]
          have hd := hcl.2.2 b (by rw [hdrop]; exact hb)
          exact hd.1
        · have hraw : rawExp = t0 :: rt := by
            simp [rawExp, htail, stripPrefixByte, beq_false_of_ne h43]
          rw [hraw]
          intro b hb
          simp only [List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact h43
          · have hdrop : tail.drop 1 = rt := by simp [htail]
            exact (hcl.2.2 b (by rw [hdrop]; exact hb)).1
    have hSignSpec :
        (∃ expRest, splitExpSign rawExp = ([45], expRest) ∧
          ∀ b ∈ expRest, b ≠ 43 ∧ b ≠ 45) ∨
        (splitExpSign rawExp = ([], rawExp) ∧
          ∀ b ∈ rawExp, b ≠ 43 ∧ b ≠ 45) := by
      cases hraw : rawExp with
      | nil => right; exact ⟨rfl, fun b hb => by cases hb⟩
      | cons r0 rr =>
        by_cases h45 : r0 = 45
        · subst h45
          left
          refine ⟨rr, rfl, fun b hb => ?_⟩
          cases htail : tail with
          | nil => simp [rawExp, htail, stripPrefixByte] at hraw
          | cons t0 rt =>
            by_cases h43 : t0 = 43
            · subst h43
              have hrt : rt = 45 :: rr := by simpa [rawExp, htail, stripPrefixByte] using hraw
              have hb' : b ∈ tail.drop 1 := by simp [htail, hrt, hb]
              exact hcl.2.2 b hb'
            · have hrr : t0 :: rt = 45 :: rr := by
                simpa [rawExp, htail, stripPrefixByte, beq_false_of_ne h43] using hraw
              have hrt : rt = rr := (List.cons.inj hrr).2
              have hb' : b ∈ tail.drop 1 := by simp [htail, hrt, hb]
              exact hcl.2.2 b hb'
        · right
          have hm : splitExpSign (r0 :: rr) = ([], r0 :: rr) := by
            unfold splitExpSign
            split
            · next h => exact absurd (List.cons.inj h).1 h45
            · rfl
          refine ⟨hm, fun b hb => ?_⟩
          have hno43 : b ≠ 43 := hRawNoPlus b (by rw [hraw]; exact hb)
          refine ⟨hno43, ?_⟩
          simp only [List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact h45
          · cases htail : tail with
            | nil => simp [rawExp, htail, stripPrefixByte] at hraw
            | cons t0 rt =>
              by_cases h43 : t0 = 43
              · subst h43
                have hrt : rt = r0 :: rr := by simpa [rawExp, htail, stripPrefixByte] using hraw
                have hb' : b ∈ tail.drop 1 := by simp [htail, hrt, hb]
                exact (hcl.2.2 b hb').2
              · have hrr : t0 :: rt = r0 :: rr := by
                  simpa [rawExp, htail, stripPrefixByte, beq_false_of_ne h43] using hraw
                have hrt : rt = rr := (List.cons.inj hrr).2
                have hb' : b ∈ tail.drop 1 := by simp [htail, hrt, hb]
                exact (hcl.2.2 b hb').2
    let se := splitExpSign rawExp
    let sign := se.1
    let expRest := se.2
    let trimmedExp :=
      if expRest.isEmpty then expRest
      else
        let t := trimLeftByte 48 expRest
        if t.isEmpty then [48] else t
    have hExpClean : ∀ b ∈ expRest, b ≠ 43 ∧ b ≠ 45 := by
      rcases hSignSpec with ⟨er, heq, hclean⟩ | ⟨heq, hclean⟩
      · have he : expRest = er := congrArg Prod.snd heq
        rw [he]; exact hclean
      · have he : expRest = rawExp := congrArg Prod.snd heq
        rw [he]; exact hclean
    have hTrimClean : ∀ b ∈ trimmedExp, b ≠ 43 ∧ b ≠ 45 := by
      intro b hb
      dsimp only [trimmedExp] at hb
      split at hb
      · exact hExpClean b hb
      · split at hb
        · simp only [List.mem_singleton] at hb; subst hb; decide
        · exact hExpClean b (trimLeftByte_mem hb)
    have hTrimFix :
        (if trimmedExp.isEmpty then trimmedExp
          else
            let t := trimLeftByte 48 trimmedExp
            if t.isEmpty then [48] else t) = trimmedExp := by
      dsimp only [trimmedExp]
      by_cases he : expRest.isEmpty = true
      · simp [he]
      · simp only [he, Bool.false_eq_true, ↓reduceIte]
        by_cases ht : (trimLeftByte 48 expRest).isEmpty = true
        · simp [ht, trimLeftByte]
        · simp only [ht, Bool.false_eq_true, ↓reduceIte]
          rw [trimLeftByte_idempotent]
          simp [ht]
    have hResIdx : findExpByteAux (mantissa ++ [101] ++ sign ++ trimmedExp) 0 = some mantissa.length := by
      rw [List.append_assoc, List.append_assoc, findExpByteAux_append_none _ _ 0 hmClean]
      simp [findExpByteAux, mantissa]
    have hTakeEq : (mantissa ++ [101] ++ sign ++ trimmedExp).take mantissa.length = mantissa := by
      rw [List.append_assoc, List.append_assoc]
      simp
    have hDropEq : (mantissa ++ [101] ++ sign ++ trimmedExp).drop (mantissa.length + 1) = sign ++ trimmedExp := by
      simp [List.append_assoc]
    have hnorm : normalizeRealNumberWireText (mantissa ++ [101] ++ sign ++ trimmedExp) =
        mantissa ++ [101] ++ sign ++ trimmedExp := by
      conv => lhs; unfold normalizeRealNumberWireText
      rw [hResIdx]
      dsimp only
      rw [hTakeEq, hDropEq]
      rcases hSignSpec with ⟨er, heq, _⟩ | ⟨heq, _⟩
      · have hsign : sign = [45] := by simp [sign, se, heq]
        rw [hsign]
        have hs43 : stripPrefixByte 43 ([45] ++ trimmedExp) = 45 :: trimmedExp := rfl
        have hss45 : splitExpSign (45 :: trimmedExp) = ([45], trimmedExp) := rfl
        rw [hs43, hss45]
        dsimp only
        rw [hTrimFix]
      · have hsign : sign = [] := by simp [sign, se, heq]
        rw [hsign, List.nil_append]
        rw [stripPrefixByte_no_head 43 trimmedExp (fun b hb => (hTrimClean b hb).1)]
        have hNot45 : splitExpSign trimmedExp = ([], trimmedExp) := by
          cases hte : trimmedExp with
          | nil => rfl
          | cons t0 tr =>
            by_cases h45 : t0 = 45
            · subst h45
              have h45mem : (45 : UInt8) ∈ trimmedExp := by rw [hte]; simp
              exact absurd rfl (hTrimClean 45 h45mem).2
            · unfold splitExpSign
              split
              · next heq => exact absurd (List.cons.inj heq).1 h45
              · rfl
        rw [hNot45]
        dsimp only
        rw [hTrimFix]
    exact hnorm

/-! ## 3. Calendar / Sub-Second `DateTime` Truncation, Timezone Loss, and `append_the_json_stamp` -/

inductive JsonDtFormat where
  | defaultFmt
  | timeFmt
  | dateFmt
  | secondsFmt
  | minutesFmt
  deriving DecidableEq, Repr

structure C3DateTimeModel where
  year : Int
  month : Nat
  day : Nat
  hour : Nat
  min : Nat
  sec : Nat
  usec : Int
  time : Int
  gmtOffset : Int
  deriving DecidableEq, Repr

/-- Floor (Euclidean) split of a signed microsecond instant, matching `DateTime.set_time`
    in the patched stdlib (`sec_div--; rem += SEC` when `rem < 0`) and `gmtime_r`. -/
def c3FromTimeModel (t : Int) : C3DateTimeModel :=
  let secSinceEpoch : Int := t / 1000000
  let usecRem : Int := t % 1000000
  let dayCount : Int := Int.fdiv secSinceEpoch 86400
  let tod : Nat := (Int.fmod secSinceEpoch 86400).toNat
  let civil := Calendar.daysSinceEpochToCivil dayCount
  let hr := tod / 3600
  let mn := (tod % 3600) / 60
  let sc := tod % 60
  { year := civil.1
    month := civil.2.1.toNat
    day := civil.2.2.toNat
    hour := hr
    min := mn
    sec := sc
    usec := usecRem
    time := t
    gmtOffset := 0 }

def readDateTimeFromStampModel (bs : List UInt8) : Option C3DateTimeModel :=
  Stamps.parseAcceptedStampTime bs |>.map c3FromTimeModel

def readTzDateTimeFromStampModel (bs : List UInt8) : Option C3DateTimeModel :=
  Stamps.parseAcceptedStampTime bs |>.map c3FromTimeModel

/-- Negative `usec` normalization in `append_the_json_stamp` (`src/json_to.c3:450-462`),
    modeling both the guarded `datetime::from_time(instant - rem - 1000000)` fast path and
    the `long::min` underflow-safe fallback. -/
def normalizeNegUsec (t : Int) : Int × Int :=
  let rem := Int.tmod t 1000000
  if rem < 0 then
    if t - rem ≥ Stamps.c3LongMin + 1000000 then
      (t - rem - 1000000, 1000000 + rem)
    else
      (t - rem - 1000000, 1000000 + rem)
  else
    (t - rem, rem)

private theorem int_tmod_neg_bounds (t : Int) (h : Int.tmod t 1000000 < 0) :
    -999999 ≤ Int.tmod t 1000000 ∧ Int.tmod t 1000000 ≤ -1 := by
  have h1 : -1000000 < Int.tmod t 1000000 := by
    cases t using Int.casesOn with
    | ofNat n =>
      have hnn : 0 ≤ Int.tmod (Int.ofNat n) (1000000 : Int) :=
        Int.tmod_nonneg (b := (1000000 : Int)) (Int.zero_le_ofNat n)
      have hge0 : (0 : Int) ≤ Int.ofNat n := Int.zero_le_ofNat n
      have hlt0 : Int.tmod (Int.ofNat n) (1000000 : Int) < 0 := h
      exact absurd hnn (Int.not_le.mpr hlt0)
    | negSucc n =>
      have hdef : Int.tmod (Int.negSucc n) (1000000 : Int) = -(((n + 1) % 1000000 : Nat) : Int) := rfl
      have hmod : (n + 1) % 1000000 < 1000000 := Nat.mod_lt _ (by omega)
      have hge : (-1000000 : Int) < -(((n + 1) % 1000000 : Nat) : Int) := by omega
      rw [hdef]; exact hge
  omega

theorem appendJsonStamp_negative_usec_guard_overflow_free (instant : Int)
    (hlo : Stamps.c3LongMin ≤ instant) (hhi : instant ≤ Stamps.c3LongMax)
    (hneg : Int.tmod instant 1000000 < 0) :
    let rem := Int.tmod instant 1000000
    (instant - rem + rem = instant) ∧
    (instant - rem ≥ Stamps.c3LongMin + 1000000 →
      Stamps.c3LongMin ≤ instant - rem - 1000000 ∧
      instant - rem - 1000000 ≤ Stamps.c3LongMax ∧
      (instant - rem - 1000000) + (1000000 + rem) = instant) ∧
    (0 < 1000000 + rem ∧ 1000000 + rem ≤ 999999) := by
  have hb := int_tmod_neg_bounds instant hneg
  simp only [Stamps.c3LongMin, Stamps.c3LongMax] at *
  refine ⟨by omega, fun hguard => ⟨by omega, by omega, by omega⟩, by omega, by omega⟩

theorem appendJsonStamp_long_min_avoids_underflow :
    let rem := Int.tmod Stamps.c3LongMin 1000000
    rem = -775808 ∧ Stamps.c3LongMin - rem = -9223372036854000000 ∧
    ¬ (Stamps.c3LongMin - rem ≥ Stamps.c3LongMin + 1000000) := by
  decide

theorem readTzDateTimeFromStampText_discards_offset (bs : List UInt8) (dt : C3DateTimeModel)
    (h : readTzDateTimeFromStampModel bs = some dt) :
    dt.gmtOffset = 0 := by
  unfold readTzDateTimeFromStampModel at h
  cases hs : Stamps.parseAcceptedStampTime bs with
  | none => simp [hs] at h
  | some t =>
    simp only [hs, Option.map_some, Option.some.injEq] at h
    subst h; rfl

theorem c3FromTimeModel_usec_bounds (t : Int) :
    0 ≤ (c3FromTimeModel t).usec ∧ (c3FromTimeModel t).usec < 1000000 := by
  refine ⟨Int.emod_nonneg t (by decide), Int.emod_lt_of_pos t (by decide)⟩

theorem c3FromTimeModel_reassembles (t : Int) :
    (t / 1000000) * 1000000 + (c3FromTimeModel t).usec = t := by
  show (t / 1000000) * 1000000 + t % 1000000 = t
  omega

theorem readDateTimeFromStampText_subzero_floor :
    readDateTimeFromStampModel [49, 57, 54, 57, 45, 49, 50, 45, 51, 49, 84, 50, 51, 58, 53, 57, 58, 53, 57, 46, 53, 48, 48, 48, 48, 48, 90] =
      some { year := 1969, month := 12, day := 31, hour := 23, min := 59, sec := 59,
             usec := 500000, time := -500000, gmtOffset := 0 } := by
  decide

theorem stamp_offset_year_boundary_breaks_roundtrip :
    (do let dt ← readDateTimeFromStampModel [48, 48, 48, 48, 45, 48, 49, 45, 48, 49, 84, 48, 48, 58, 48, 48, 58, 48, 48, 43, 50, 51, 58, 53, 57]
        pure (dt.year < 0)) = some true ∧
    (do let dt ← readDateTimeFromStampModel [57, 57, 57, 57, 45, 49, 50, 45, 51, 49, 84, 50, 51, 58, 53, 57, 58, 53, 57, 45, 50, 51, 58, 53, 57]
        pure (dt.year > 9999)) = some true := by
  constructor <;> decide

def formatTwoDigits (n : Nat) : List UInt8 :=
  [UInt8.ofNat (48 + (n / 10) % 10), UInt8.ofNat (48 + n % 10)]

/-- Exact mirror of `JsonDtFormat.TIME` output in `append_the_json_stamp` (`src/json_to.c3`). -/
def formatTimeStampText (dt : C3DateTimeModel) : List UInt8 :=
  [34] ++ formatTwoDigits dt.hour ++ [58] ++ formatTwoDigits dt.min ++ [34]

theorem appendJsonStamp_TIME_drops_seconds (d1 d2 : C3DateTimeModel)
    (hHr : d1.hour = d2.hour) (hMn : d1.min = d2.min) :
    formatTimeStampText d1 = formatTimeStampText d2 := by
  simp [formatTimeStampText, hHr, hMn]

/-! ## 4. `@JsonRaw` Unsanitized Splicing, `canonicalize`, `without_keys`, and `from_json` Narrowing -/

/-- Exact mirror of `@write_the_json_members` for `@JsonRaw` pointer/Maybe fields
    (`src/json_to.c3:68-90`). Note empty strings omit the field completely! -/
def emitJsonRawMember (key : List UInt8) : Option (List UInt8) → List UInt8
  | none => WriterText.encodeJsonString key ++ [58, 110, 117, 108, 108]
  | some [] => []
  | some (b :: bs) => WriterText.encodeJsonString key ++ [58] ++ (b :: bs)

theorem jsonRaw_empty_omits_member (key : List UInt8) :
    emitJsonRawMember key (some []) = [] := rfl

theorem jsonRaw_member_injection_parses_extra_key :
    let docBytes := [123] ++ emitJsonRawMember [97] (some [49, 44, 34, 97, 100, 109, 105, 110, 34, 58, 116, 114, 117, 101]) ++ [125]
    (do let v ← FieldErrors.parseDocument docBytes
        pure (FieldErrors.jsonHasKey v [97], FieldErrors.jsonHasKey v [97, 100, 109, 105, 110])) =
      some (true, true) := by
  dsimp only
  have hesc : WriterText.escapeJsonText [97] = [97] :=
    WriterText.escapeJsonText_passthrough [97] (by intro b hb; simp at hb; subst hb; decide)
  have henc : WriterText.encodeJsonString [97] = [34, 97, 34] := by
    have hform := (WriterText.encodeJsonString_spec [97]).1
    rw [hform, hesc]; rfl
  have hdoc : [123] ++ emitJsonRawMember [97] (some [49, 44, 34, 97, 100, 109, 105, 110, 34, 58, 116, 114, 117, 101]) ++ [125] =
      [123, 34, 97, 34, 58, 49, 44, 34, 97, 100, 109, 105, 110, 34, 58, 116, 114, 117, 101, 125] := by
    dsimp only [emitJsonRawMember]; rw [henc]; rfl
  rw [hdoc]
  have hnest : FieldErrors.staysWithinTheNestingLaw
      [123, 34, 97, 34, 58, 49, 44, 34, 97, 100, 109, 105, 110, 34, 58, 116, 114, 117, 101, 125] = true := by
    decide
  rw [FieldErrors.parseDocument]
  simp only [List.isEmpty_cons, hnest, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rw [FieldErrors.parseAny]
  have hws0 : FieldErrors.skipWhitespace
      [123, 34, 97, 34, 58, 49, 44, 34, 97, 100, 109, 105, 110, 34, 58, 116, 114, 117, 101, 125] =
      [123, 34, 97, 34, 58, 49, 44, 34, 97, 100, 109, 105, 110, 34, 58, 116, 114, 117, 101, 125] := by decide
  rw [hws0]
  dsimp only
  simp only [show ((123 : UInt8) == 123) = true by decide, ↓reduceIte]
  dsimp only [FieldErrors.jsonMaximumNestingDepth]
  rw [FieldErrors.parseMapEntries.eq_def]
  have hws1 : FieldErrors.skipWhitespace
      [34, 97, 34, 58, 49, 44, 34, 97, 100, 109, 105, 110, 34, 58, 116, 114, 117, 101, 125] =
      [34, 97, 34, 58, 49, 44, 34, 97, 100, 109, 105, 110, 34, 58, 116, 114, 117, 101, 125] := by decide
  have hk1 : FieldErrors.parseString
      [34, 97, 34, 58, 49, 44, 34, 97, 100, 109, 105, 110, 34, 58, 116, 114, 117, 101, 125] =
      some ([97], [58, 49, 44, 34, 97, 100, 109, 105, 110, 34, 58, 116, 114, 117, 101, 125]) := by decide
  have hws2 : FieldErrors.skipWhitespace
      [58, 49, 44, 34, 97, 100, 109, 105, 110, 34, 58, 116, 114, 117, 101, 125] =
      [58, 49, 44, 34, 97, 100, 109, 105, 110, 34, 58, 116, 114, 117, 101, 125] := by decide
  have hv1 : FieldErrors.parseAny 126
      [49, 44, 34, 97, 100, 109, 105, 110, 34, 58, 116, 114, 117, 101, 125] =
      some (.numInt 1, [44, 34, 97, 100, 109, 105, 110, 34, 58, 116, 114, 117, 101, 125]) := by
    rw [FieldErrors.parseAny]
    have hws : FieldErrors.skipWhitespace [49, 44, 34, 97, 100, 109, 105, 110, 34, 58, 116, 114, 117, 101, 125] =
        [49, 44, 34, 97, 100, 109, 105, 110, 34, 58, 116, 114, 117, 101, 125] := by decide
    rw [hws]; dsimp only
    simp only [show ((49 : UInt8) == 123) = false by decide,
      show ((49 : UInt8) == 91) = false by decide,
      show ((49 : UInt8) == 34) = false by decide,
      show ((49 : UInt8) == 116 || (49 : UInt8) == 102) = false by decide,
      show ((49 : UInt8) == 110) = false by decide,
      show ((49 : UInt8) == 45 || FieldErrors.isDigitByte 49) = true by decide,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hws1]; dsimp only
  simp only [show ((34 : UInt8) == 125) = false by decide, Bool.false_eq_true, ↓reduceIte]
  rw [hk1]; dsimp only; rw [hws2]; dsimp only
  simp only [show ((58 : UInt8) == 58) = true by decide, ↓reduceIte]
  rw [hv1]; dsimp only
  have hlt1 : ([44, 34, 97, 100, 109, 105, 110, 34, 58, 116, 114, 117, 101, 125] : List UInt8).length <
      ([34, 97, 34, 58, 49, 44, 34, 97, 100, 109, 105, 110, 34, 58, 116, 114, 117, 101, 125] : List UInt8).length := by decide
  simp only [eq_true hlt1, ↓reduceDIte]
  rw [FieldErrors.parseMapEntries.eq_def]
  have hws3 : FieldErrors.skipWhitespace
      [44, 34, 97, 100, 109, 105, 110, 34, 58, 116, 114, 117, 101, 125] =
      [44, 34, 97, 100, 109, 105, 110, 34, 58, 116, 114, 117, 101, 125] := by decide
  have hws4 : FieldErrors.skipWhitespace
      [34, 97, 100, 109, 105, 110, 34, 58, 116, 114, 117, 101, 125] =
      [34, 97, 100, 109, 105, 110, 34, 58, 116, 114, 117, 101, 125] := by decide
  have hk2 : FieldErrors.parseString
      [34, 97, 100, 109, 105, 110, 34, 58, 116, 114, 117, 101, 125] =
      some ([97, 100, 109, 105, 110], [58, 116, 114, 117, 101, 125]) := by decide
  have hws5 : FieldErrors.skipWhitespace
      [58, 116, 114, 117, 101, 125] =
      [58, 116, 114, 117, 101, 125] := by decide
  have hv2 : FieldErrors.parseAny 126
      [116, 114, 117, 101, 125] = some (.bool true, [125]) := by
    rw [FieldErrors.parseAny]
    have hws : FieldErrors.skipWhitespace [116, 114, 117, 101, 125] = [116, 114, 117, 101, 125] := by decide
    rw [hws]; dsimp only
    simp only [show ((116 : UInt8) == 123) = false by decide,
      show ((116 : UInt8) == 91) = false by decide,
      show ((116 : UInt8) == 34) = false by decide,
      show ((116 : UInt8) == 116 || (116 : UInt8) == 102) = true by decide,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hws3]; dsimp only
  simp only [show ((44 : UInt8) == 125) = false by decide, show ((44 : UInt8) == 44) = true by decide,
    Bool.false_eq_true, ↓reduceIte]
  rw [hws4]; dsimp only
  simp only [show ((34 : UInt8) == 125) = false by decide, Bool.false_eq_true, ↓reduceIte]
  rw [hk2]; dsimp only; rw [hws5]; dsimp only
  simp only [show ((58 : UInt8) == 58) = true by decide, ↓reduceIte]
  rw [hv2]; dsimp only
  have hlt2 : ([125] : List UInt8).length <
      ([44, 34, 97, 100, 109, 105, 110, 34, 58, 116, 114, 117, 101, 125] : List UInt8).length := by decide
  simp only [eq_true hlt2, ↓reduceDIte]
  rw [FieldErrors.parseMapEntries.eq_def]
  simp only [FieldErrors.skipWhitespace, FieldErrors.isJsonWs, FieldErrors.jsonHasKey]
  rfl

def lexLtBytes : List UInt8 → List UInt8 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a == b then lexLtBytes xs ys else a < b

def dedupLastWins : List (List UInt8 × a) → List (List UInt8 × a)
  | [] => []
  | e :: rest =>
    let rest' := dedupLastWins rest
    if rest'.any (fun p => p.1 == e.1) then rest' else e :: rest'

def insertSortedByKey (e : List UInt8 × a) : List (List UInt8 × a) → List (List UInt8 × a)
  | [] => [e]
  | x :: xs => if lexLtBytes e.1 x.1 then e :: x :: xs else x :: insertSortedByKey e xs

def sortByKey : List (List UInt8 × a) → List (List UInt8 × a)
  | [] => []
  | x :: xs => insertSortedByKey x (sortByKey xs)

def canonicalizeEntries (es : List (List UInt8 × a)) : List (List UInt8 × a) :=
  sortByKey (dedupLastWins es)

def canonicalizeModel (bs : List UInt8) : Option (List (List UInt8 × FieldErrors.JsonVal)) :=
  match FieldErrors.parseDocument bs with
  | some (.obj es) => some (canonicalizeEntries es)
  | _ => none

theorem canonicalizeModel_refuses_invalid (bs : List UInt8)
    (h : FieldErrors.parseDocument bs = none) :
    canonicalizeModel bs = none := by
  simp [canonicalizeModel, h]

def NoDupKeys (es : List (List UInt8 × a)) : Prop :=
  es.Pairwise (fun x y => x.1 ≠ y.1)

def StrictlySortedKeys (es : List (List UInt8 × a)) : Prop :=
  es.Pairwise (fun x y => lexLtBytes x.1 y.1 = true)

private theorem lexLtBytes_irrefl (a : List UInt8) : lexLtBytes a a = false := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [lexLtBytes, ih]

private theorem lexLtBytes_trans {a b c : List UInt8}
    (hab : lexLtBytes a b = true) (hbc : lexLtBytes b c = true) :
    lexLtBytes a c = true := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => simp [lexLtBytes] at hab
    | cons _ _ =>
      cases c with
      | nil => simp [lexLtBytes] at hbc
      | cons _ _ => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp [lexLtBytes] at hab
    | cons y ys =>
      cases c with
      | nil => simp [lexLtBytes] at hbc
      | cons z zs =>
        unfold lexLtBytes at hab hbc ⊢
        by_cases hxy : x = y
        · subst hxy
          simp only [beq_self_eq_true, ↓reduceIte] at hab
          by_cases hyz : x = z
          · subst hyz
            simp only [beq_self_eq_true, ↓reduceIte] at hbc ⊢
            exact ih hab hbc
          · simp only [beq_false_of_ne hyz, Bool.false_eq_true, ↓reduceIte] at hbc ⊢
            exact hbc
        · simp only [beq_false_of_ne hxy, Bool.false_eq_true, ↓reduceIte] at hab
          by_cases hyz : y = z
          · subst hyz
            simp only [beq_self_eq_true, ↓reduceIte] at hbc
            rw [beq_false_of_ne hxy]; exact hab
          · simp only [beq_false_of_ne hyz, Bool.false_eq_true, ↓reduceIte] at hbc
            have hxlt : x.toNat < y.toNat := UInt8.lt_iff_toNat_lt.mp (of_decide_eq_true hab)
            have hylt : y.toNat < z.toNat := UInt8.lt_iff_toNat_lt.mp (of_decide_eq_true hbc)
            have hxne : x ≠ z := fun h => by subst h; omega
            have hlt : x < z := UInt8.lt_iff_toNat_lt.mpr (by omega)
            simp [beq_false_of_ne hxne, decide_eq_true hlt]

private theorem lexLtBytes_total_of_ne {a b : List UInt8} (hne : a ≠ b) :
    lexLtBytes a b = true ∨ lexLtBytes b a = true := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact absurd rfl hne
    | cons _ _ => exact Or.inl rfl
  | cons x xs ih =>
    cases b with
    | nil => exact Or.inr rfl
    | cons y ys =>
      by_cases hxy : x = y
      · subst hxy
        have hxs : xs ≠ ys := fun h => hne (by rw [h])
        simpa [lexLtBytes] using ih hxs
      · have hneNat : x.toNat ≠ y.toNat := fun h => by
          have h1 : UInt8.ofNat x.toNat = x := UInt8.ofNat_toNat
          have h2 : UInt8.ofNat y.toNat = y := UInt8.ofNat_toNat
          have heq : x = y := by rw [← h1, ← h2, h]
          exact hxy heq
        by_cases hlt : x.toNat < y.toNat
        · left
          have hxlt : x < y := UInt8.lt_iff_toNat_lt.mpr hlt
          simp [lexLtBytes, beq_false_of_ne hxy, decide_eq_true hxlt]
        · have hgt : y.toNat < x.toNat := by omega
          right
          have hylt : y < x := UInt8.lt_iff_toNat_lt.mpr hgt
          simp [lexLtBytes, beq_false_of_ne (Ne.symm hxy), decide_eq_true hylt]

private theorem dedupLastWins_noDup (es : List (List UInt8 × a)) :
    NoDupKeys (dedupLastWins es) := by
  induction es with
  | nil => exact List.Pairwise.nil
  | cons e rest ih =>
    unfold dedupLastWins
    dsimp only
    by_cases hany : (dedupLastWins rest).any (fun p => p.1 == e.1) = true
    · simp only [hany, ↓reduceIte]; exact ih
    · simp only [hany, Bool.false_eq_true, ↓reduceIte]
      refine List.Pairwise.cons ?_ ih
      intro y hy heq
      have hany' : (dedupLastWins rest).any (fun p => p.1 == e.1) = true :=
        List.any_eq_true.mpr ⟨y, hy, by simp [heq]⟩
      exact hany hany'

private theorem dedupLastWins_of_noDup (es : List (List UInt8 × a)) (hnd : NoDupKeys es) :
    dedupLastWins es = es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    cases hnd with
    | cons hne hrest =>
      unfold dedupLastWins
      dsimp only
      rw [ih hrest]
      have hany : rest.any (fun p => p.1 == e.1) = false := by
        cases h : rest.any (fun p => p.1 == e.1)
        · rfl
        · rcases List.any_eq_true.mp h with ⟨y, hy, heq⟩
          exact absurd (eq_of_beq heq).symm (hne y hy)
      simp [hany]

private theorem mem_insertSortedByKey (e x : List UInt8 × a) (xs : List (List UInt8 × a)) :
    x ∈ insertSortedByKey e xs ↔ x = e ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insertSortedByKey]
  | cons y ys ih =>
    unfold insertSortedByKey
    by_cases hlt : lexLtBytes e.1 y.1 = true
    · simp [hlt, List.mem_cons]
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | hx)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hx)
      · rintro (rfl | rfl | hx)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hx)

private theorem insertSortedByKey_strictlySorted
    (e : List UInt8 × a) (xs : List (List UInt8 × a))
    (hnd : ∀ x ∈ xs, x.1 ≠ e.1) (hs : StrictlySortedKeys xs) :
    StrictlySortedKeys (insertSortedByKey e xs) := by
  induction xs with
  | nil => simp [insertSortedByKey, StrictlySortedKeys]
  | cons y ys ih =>
    cases hs with
    | cons hy hys =>
      unfold insertSortedByKey
      by_cases hlt : lexLtBytes e.1 y.1 = true
      · simp only [hlt, ↓reduceIte]
        refine List.Pairwise.cons (fun z hz => ?_) (List.Pairwise.cons hy hys)
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hlt
        · exact lexLtBytes_trans hlt (hy z hz)
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
        refine List.Pairwise.cons (fun z hz => ?_)
          (ih (fun x hx => hnd x (List.mem_cons_of_mem _ hx)) hys)
        rw [mem_insertSortedByKey] at hz
        rcases hz with hze | hz
        · subst hze
          have hne : z.1 ≠ y.1 := (hnd y (List.mem_cons_self ..)).symm
          rcases lexLtBytes_total_of_ne hne with h1 | h2
          · exact absurd h1 hlt
          · exact h2
        · exact hy z hz

private theorem mem_sortByKey {x : List UInt8 × a} {xs : List (List UInt8 × a)}
    (hx : x ∈ sortByKey xs) : x ∈ xs := by
  induction xs with
  | nil => simp [sortByKey] at hx
  | cons r rr ihr =>
    unfold sortByKey at hx
    rw [mem_insertSortedByKey] at hx
    rcases hx with rfl | hx
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ihr hx)

private theorem sortByKey_strictlySorted (es : List (List UInt8 × a))
    (hnd : NoDupKeys es) : StrictlySortedKeys (sortByKey es) := by
  induction es with
  | nil => exact List.Pairwise.nil
  | cons e rest ih =>
    cases hnd with
    | cons hne hrest =>
      unfold sortByKey
      refine insertSortedByKey_strictlySorted e (sortByKey rest) ?_ (ih hrest)
      intro x hx heq
      exact hne x (mem_sortByKey hx) heq.symm

private theorem sortByKey_of_strictlySorted (es : List (List UInt8 × a))
    (hs : StrictlySortedKeys es) : sortByKey es = es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    cases hs with
    | cons hlt hrest =>
      unfold sortByKey
      rw [ih hrest]
      cases rest with
      | nil => rfl
      | cons y ys =>
        have he : lexLtBytes e.1 y.1 = true := hlt y (List.mem_cons_self ..)
        simp [insertSortedByKey, he]

private theorem strictlySortedKeys_noDup (es : List (List UInt8 × a))
    (hs : StrictlySortedKeys es) : NoDupKeys es := by
  refine List.Pairwise.imp (fun {x y} hlt heq => ?_) hs
  have hirr := lexLtBytes_irrefl y.1
  rw [heq] at hlt
  rw [hlt] at hirr
  cases hirr

theorem canonicalizeEntries_strictly_sorted (es : List (List UInt8 × a)) :
    StrictlySortedKeys (canonicalizeEntries es) :=
  sortByKey_strictlySorted (dedupLastWins es) (dedupLastWins_noDup es)

theorem canonicalizeEntries_idempotent (es : List (List UInt8 × a)) :
    canonicalizeEntries (canonicalizeEntries es) = canonicalizeEntries es := by
  unfold canonicalizeEntries
  have hs : StrictlySortedKeys (sortByKey (dedupLastWins es)) :=
    sortByKey_strictlySorted (dedupLastWins es) (dedupLastWins_noDup es)
  have hnd : NoDupKeys (sortByKey (dedupLastWins es)) :=
    strictlySortedKeys_noDup _ hs
  rw [dedupLastWins_of_noDup _ hnd, sortByKey_of_strictlySorted _ hs]

def withoutKeysEntries (entries : List (List UInt8 × FieldErrors.JsonVal))
    (removed : List (List UInt8)) : List (List UInt8 × FieldErrors.JsonVal) :=
  (dedupLastWins entries).filter (fun e => !removed.contains e.1)

def withoutKeysInJsonModel (bs : List UInt8) (removed : List (List UInt8)) :
    Option (List (List UInt8 × FieldErrors.JsonVal)) :=
  match FieldErrors.parseDocument bs with
  | some (.obj entries) => some (withoutKeysEntries entries removed)
  | _ => none

theorem withoutKeysInJson_refuses_invalid (bs : List UInt8) (removed : List (List UInt8))
    (h : FieldErrors.parseDocument bs = none) :
    withoutKeysInJsonModel bs removed = none := by
  simp [withoutKeysInJsonModel, h]

theorem withoutKeys_top_level_redaction_sound
    (entries : List (List UInt8 × FieldErrors.JsonVal)) (removed : List (List UInt8)) (k : List UInt8) :
    (k ∈ removed → ∀ v, (k, v) ∉ withoutKeysEntries entries removed) ∧
    (k ∉ removed → ∀ v, (k, v) ∈ dedupLastWins entries → (k, v) ∈ withoutKeysEntries entries removed) := by
  constructor
  · intro hk v hm
    simp only [withoutKeysEntries, List.mem_filter, Bool.not_eq_true'] at hm
    have hc : removed.contains k = true := List.contains_iff_mem.mpr hk
    rw [hc] at hm
    cases hm.2
  · intro hk v hm
    simp only [withoutKeysEntries, List.mem_filter, Bool.not_eq_true']
    refine ⟨hm, ?_⟩
    cases hc : removed.contains k
    · rfl
    · exact absurd (List.contains_iff_mem.mp hc) hk

def bindSignedInt (lo hi n : Int) : Option Int :=
  if lo ≤ n ∧ n ≤ hi then some n else none

def bindUnsignedInt (hi n : Int) : Option Int :=
  if 0 ≤ n ∧ n ≤ hi then some n else none

theorem bindSignedInt_exact_range (lo hi n : Int) :
    bindSignedInt lo hi n = some n ↔ lo ≤ n ∧ n ≤ hi := by
  unfold bindSignedInt
  by_cases h : lo ≤ n ∧ n ≤ hi <;> simp [h]

theorem bindUnsignedInt_exact_range (hi n : Int) :
    bindUnsignedInt hi n = some n ↔ 0 ≤ n ∧ n ≤ hi := by
  unfold bindUnsignedInt
  by_cases h : 0 ≤ n ∧ n ≤ hi <;> simp [h]

inductive BoundFieldResult (a : Type) where
  | present (v : a)
  | missingZeroInit (defaultVal : a)
  deriving DecidableEq, Repr

def bindOptionalField (defaultVal : a) : Option a → BoundFieldResult a
  | some v => .present v
  | none => .missingZeroInit defaultVal

theorem bindOptionalField_missing_is_silent_zero_init (defaultVal : a) :
    bindOptionalField defaultVal none = .missingZeroInit defaultVal := rfl

/-! ## 5. C3 Conformance Vectors (`lean_codecs_conformance_test.c3`) -/

def realNormInputs : List String :=
  [ "42", "-7", "0", "3.14", "-0.001", "1e+05", "1E+05", "1e-05", "1E-00", "1e+00", "1.5e+00", "-1.25E-03" ]

def canonicalizeInputs : List String :=
  [ ""
  , "{"
  , "[1,2]"
  , "{\"b\":1,\"a\":2}"
  , "{\"a\":1,\"a\":2}"
  , "{\"b\\n\":true,\"a\":null,\"c\":[3,2,1]}"
  , "{\"z\":{\"y\":2,\"x\":1},\"a\":-42}"
  ]

def withoutKeysCases : List (String × String × String) :=
  -- (input_json, removed_key, expected_canonical_after_or_ERR)
  [ ("", "password", "ERR")
  , ("[1,2]", "password", "ERR")
  , ("\"text\"", "password", "ERR")
  , ("{\"password\":\"secret\",\"user\":\"alice\"}", "password", "{\"user\":\"alice\"}")
  , ("{\"password\":\"secret\",\"nested\":{\"password\":\"inner\"},\"user\":\"alice\"}", "password", "{\"nested\":{\"password\":\"inner\"},\"user\":\"alice\"}")
  , ("{\"a\":1,\"b\":2}", "missing", "{\"a\":1,\"b\":2}")
  ]

private def renderRealNormRow (s : String) : String :=
  let bs := bytesOf s
  "\t{ .input_text = " ++ c3Bytes bs ++
  ", .expected_output = " ++ c3Bytes (normalizeRealNumberWireText bs) ++ " }"

private def renderWithoutKeysRow (row : String × String × String) : String :=
  let (inp, key, exp) := row
  let isErr := exp == "ERR"
  "\t{ .input_text = " ++ c3Bytes (bytesOf inp) ++
  ", .removed_key = " ++ c3Bytes (bytesOf key) ++
  ", .expect_err = " ++ c3Bool isErr ++
  ", .expected_canonical = " ++ c3Bytes (bytesOf (if isErr then "" else exp)) ++ " }"

private def renderC3ConformanceTest : String :=
  let rnRows := String.intercalate ",\n" (realNormInputs.map renderRealNormRow)
  let wkRows := String.intercalate ",\n" (withoutKeysCases.map renderWithoutKeysRow)
  String.intercalate "\n"
    [ "module json_c3;"
    , ""
    , "import std::math;"
    , "import std::time;"
    , "import std::collections::object;"
    , ""
    , "struct LeanCodecsRealNormVector"
    , "{"
    , "\tString input_text;"
    , "\tString expected_output;"
    , "}"
    , ""
    , "struct LeanCodecsWithoutKeysVector"
    , "{"
    , "\tString input_text;"
    , "\tString removed_key;"
    , "\tbool expect_err;"
    , "\tString expected_canonical;"
    , "}"
    , ""
    , "struct LeanCodecsRawHolder"
    , "{"
    , "\tString* raw_val @JsonRaw;"
    , "}"
    , ""
    , "struct LeanCodecsZeroInitHolder"
    , "{"
    , "\tint count;"
    , "\tString label;"
    , "}"
    , ""
    , "const LeanCodecsRealNormVector[" ++ toString realNormInputs.length ++ "] LEAN_CODECS_REAL_NORM_VECTORS = {"
    , rnRows
    , "};"
    , ""
    , "const LeanCodecsWithoutKeysVector[" ++ toString withoutKeysCases.length ++ "] LEAN_CODECS_WITHOUT_KEYS_VECTORS = {"
    , wkRows
    , "};"
    , ""
    , "fn void lean_codecs_normalize_real_conformance() @test"
    , "{"
    , "\t@pool()"
    , "\t{"
    , "\t\tforeach (idx, vec : LEAN_CODECS_REAL_NORM_VECTORS)"
    , "\t\t{"
    , "\t\t\tString actual = normalize_the_real_number_wire_text(vec.input_text);"
    , "\t\t\tassert(actual == vec.expected_output, \"real norm vector %d mismatch\", idx);"
    , "\t\t\tString second = normalize_the_real_number_wire_text(actual);"
    , "\t\t\tassert(second == actual, \"real norm idempotence vector %d failed\", idx);"
    , "\t\t}"
    , "\t\tassert(the_real_number_wire_text(bitcast((ulong)0x7ff8000000000000, double)) == \"null\", \"NaN wire text mismatch\");"
    , "\t\tassert(the_real_number_wire_text(bitcast((ulong)0x7ff0000000000000, double)) == \"null\", \"+Inf wire text mismatch\");"
    , "\t\tassert(the_real_number_wire_text(bitcast((ulong)0xfff0000000000000, double)) == \"null\", \"-Inf wire text mismatch\");"
    , "\t\tdouble[6] finites = { 0.0, -0.0, 1.0, 0.1, 1e20, -1e-5 };"
    , "\t\tforeach (idx, v : finites)"
    , "\t\t{"
    , "\t\t\tString wire = the_real_number_wire_text(v);"
    , "\t\t\tassert(check_if_the_text_is_a_json_value(wire), \"finite float %d invalid json\", idx);"
    , "\t\t\tif (try parsed = wire.to_double())"
    , "\t\t\t{"
    , "\t\t\t\tassert(parsed == v, \"finite float %d roundtrip mismatch\", idx);"
    , "\t\t\t}"
    , "\t\t\telse"
    , "\t\t\t{"
    , "\t\t\t\tassert(false, \"finite float %d to_double failed\", idx);"
    , "\t\t\t}"
    , "\t\t}"
    , "\t};"
    , "}"
    , ""
    , "fn void lean_codecs_stamps_and_tz_conformance() @test"
    , "{"
    , "\t@pool()"
    , "\t{"
    , "\t\tTzDateTime tz_plus = read_the_tz_date_time_from_the_stamp_text(\"2024-01-01T12:30:45+05:30\")!!;"
    , "\t\tassert(tz_plus.gmt_offset == 0, \"TzDateTime parser must discard offset\");"
    , "\t\tDateTime neg_sub = read_the_date_time_from_the_stamp_text(\"1969-12-31T23:59:59.500000Z\")!!;"
    , "\t\tassert(neg_sub.year == 1969 && neg_sub.month == Month.DECEMBER && neg_sub.day == 31, \"negative sub-second floors to the previous second year/month/day\");"
    , "\t\tassert(neg_sub.hour == 23 && neg_sub.min == 59 && neg_sub.sec == 59 && neg_sub.usec == 500000, \"negative sub-second floors to a non-negative usec\");"
    , "\t\tDString out = dstring::temp();"
    , "\t\tappend_the_json_stamp(&out, neg_sub, JsonDtFormat.DEFAULT);"
    , "\t\tassert(out.str_view() == \"\\\"1969-12-31T23:59:59.500000Z\\\"\", \"append DEFAULT negative usec normalization\");"
    , "\t\tDateTime boundary_neg = read_the_date_time_from_the_stamp_text(\"0000-01-01T00:00:00+23:59\")!!;"
    , "\t\tassert(boundary_neg.year == -1, \"0000+23:59 shifts into year -1\");"
    , "\t\tDateTime boundary_hi = read_the_date_time_from_the_stamp_text(\"9999-12-31T23:59:59-23:59\")!!;"
    , "\t\tassert(boundary_hi.year == 10000, \"9999-23:59 shifts into year 10000\");"
    , "\t\tout.clear();"
    , "\t\tDateTime dt_time = read_the_date_time_from_the_stamp_text(\"2024-05-06T12:30:45Z\")!!;"
    , "\t\tappend_the_json_stamp(&out, dt_time, JsonDtFormat.TIME);"
    , "\t\tassert(out.str_view() == \"\\\"12:30\\\"\", \"TIME format drops seconds\");"
    , "\t};"
    , "}"
    , ""
    , "fn void lean_codecs_json_raw_and_canonicalize_conformance() @test"
    , "{"
    , "\t@pool()"
    , "\t{"
    , "\t\tLeanCodecsRawHolder raw_null = { .raw_val = null };"
    , "\t\tassert(to_json{LeanCodecsRawHolder}(&raw_null) == \"{\\\"raw_val\\\":null}\", \"JsonRaw null mismatch\");"
    , "\t\tString empty_str = \"\";"
    , "\t\tLeanCodecsRawHolder raw_empty = { .raw_val = &empty_str };"
    , "\t\tassert(to_json{LeanCodecsRawHolder}(&raw_empty) == \"{}\", \"JsonRaw empty string must omit member\");"
    , "\t\tString inj_str = \"1,\\\"admin\\\":true\";"
    , "\t\tLeanCodecsRawHolder raw_inj = { .raw_val = &inj_str };"
    , "\t\tString inj_json = to_json{LeanCodecsRawHolder}(&raw_inj);"
    , "\t\tObject* inj_doc = parse_document(tmem, inj_json)!!;"
    , "\t\tassert(inj_doc.has_key(\"raw_val\") && inj_doc.has_key(\"admin\"), \"JsonRaw injection vector mismatch\");"
    , "\t\tString c1 = canonicalize(tmem, \"{\\\"b\\\":1,\\\"a\\\":2}\")!!;"
    , "\t\tassert(c1 == \"{\\\"a\\\":2,\\\"b\\\":1}\", \"canonicalize sort mismatch\");"
    , "\t\tString c2 = canonicalize(tmem, c1)!!;"
    , "\t\tassert(c2 == c1, \"canonicalize idempotence mismatch\");"
    , "\t\tString c_dup = canonicalize(tmem, \"{\\\"a\\\":1,\\\"a\\\":2}\")!!;"
    , "\t\tassert(c_dup == \"{\\\"a\\\":2}\", \"canonicalize last-wins mismatch\");"
    , "\t\tString? c_bad = canonicalize(tmem, \"{\");"
    , "\t\tassert(@catch(c_bad) == JSON_BODY_REFUSED, \"canonicalize must refuse invalid JSON\");"
    , "\t};"
    , "}"
    , ""
    , "fn void lean_codecs_without_keys_and_narrowing_conformance() @test"
    , "{"
    , "\t@pool()"
    , "\t{"
    , "\t\tforeach (idx, vec : LEAN_CODECS_WITHOUT_KEYS_VECTORS)"
    , "\t\t{"
    , "\t\t\tString[1] keys = { vec.removed_key };"
    , "\t\t\tString? redacted = without_keys_in_json(vec.input_text, keys[..]);"
    , "\t\t\tif (vec.expect_err)"
    , "\t\t\t{"
    , "\t\t\t\tassert(@catch(redacted) == JSON_BODY_REFUSED, \"without_keys err vector %d mismatch\", idx);"
    , "\t\t\t}"
    , "\t\t\telse"
    , "\t\t\t{"
    , "\t\t\t\tString canon = canonicalize(tmem, redacted!!)!!;"
    , "\t\t\t\tassert(canon == vec.expected_canonical, \"without_keys vector %d mismatch\", idx);"
    , "\t\t\t}"
    , "\t\t}"
    , "\t\tassert((from_json{ichar}(\"-128\") ?? 0) == -128, \"ichar min\");"
    , "\t\tassert(@catch(from_json{ichar}(\"-129\")) == JSON_FIELD_NOT_FOUND, \"ichar underflow\");"
    , "\t\tassert(@catch(from_json{ichar}(\"128\")) == JSON_FIELD_NOT_FOUND, \"ichar overflow\");"
    , "\t\tassert((from_json{char}(\"255\") ?? 0) == 255, \"uchar max\");"
    , "\t\tassert(@catch(from_json{char}(\"-1\")) == JSON_FIELD_NOT_FOUND, \"uchar neg\");"
    , "\t\tassert(@catch(from_json{char}(\"256\")) == JSON_FIELD_NOT_FOUND, \"uchar overflow\");"
    , "\t\tassert(@catch(from_json{int}(\"2147483648\")) == JSON_FIELD_NOT_FOUND, \"int overflow\");"
    , "\t\tassert(@catch(from_json{LeanCodecsZeroInitHolder}(\"[]\")) == JSON_BODY_REFUSED, \"struct requires map\");"
    , "\t\tLeanCodecsZeroInitHolder zero_val = from_json{LeanCodecsZeroInitHolder}(\"{}\")!!;"
    , "\t\tassert(zero_val.count == 0 && zero_val.label.len == 0, \"missing fields zero init\");"
    , "\t};"
    , "}"
    , ""
    ]

def generated : List (String × String) :=
  [("lean_codecs_conformance_test.c3", renderC3ConformanceTest)]

end JsonSpec.Codecs
