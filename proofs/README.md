# Formal Verification of `json_c3` (`JsonSpec`, Lean 4 `v4.36.0`)

Because C3 has no Aeneas translator, `JsonSpec` verifies `json_c3` using **core Lean 4 (`v4.36.0`)** with no Mathlib, no Aeneas, and zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, or `partial` definitions in any verified code.

## Method

1. **Executable byte-for-byte Lean models**: Each `json_c3` parser, formatter, calendar helper, escaping routine, and codec is modeled over `List UInt8`, `Nat`, and `Int` (matching C3 64-bit `long` ranges `[-2^63, 2^63 - 1]` and `int` narrowing/truncation semantics explicitly).
2. **Independent declarative specifications & proofs**: Every model is proved against independent declarative specifications (e.g. grammar, prefix-balance/stack well-formedness, inverse civil/epoch round-trips, UTF-8 validity, overflow freedom, sorting/idempotence, cross-module equivalence).
3. **Differential & exhaustive C3 conformance suite**: `GenVectors.lean` compiles each module's curated attack inputs and bounded exhaustive matrices into `../test/lean_*_conformance_test.c3`.
4. **C3 execution & zero-drift verification**: `c3c test` runs every generated conformance test and pre-existing unit test against the compiled C3 library.

## Verified Modules

| Module | Functions Modeled | Public Theorems (Total incl. `private`) | Vectors Generated | Key Guarantees |
| --- | --- | --- | --- | --- |
| `FieldErrors.lean` | `missing_field_error_text`, `find_the_first_absent_field_in_json`, `parse_document`, `stays_within_the_nesting_law`, `decfloat` float range & `to_long` integer range | 28 (80) | 670 (`211` text, `459` absent) + `5` assertions | Independent decimal formatting & line/column spec; unsanitized `fieldName` splicing characterization; duplicate-key last-wins & nested-key isolation; `decfloatAccepts` overflow/underflow rejection; `parseDocument` soundness & nesting-law implication; depth-127 boundary & depth-bomb/underflow rejection |
| `Calendar.lean` | `is_leap_year`, `get_the_days_in_the_stamp_month`, `check_the_day_first_stamp_numbers`, `count_the_days_since_the_unix_epoch` (+ `daysSinceEpochToCivil` inverse) | 30 (69) | 1852 (`432` month, `544` epoch, `876` valid-date) + `3` assertions | Epoch origin (`1970-01-01 = 0`); full civil ↔ epoch-day bijective left/right round-trip; strict monotonicity; bounds-guarded month lookup rejecting `< 1`, `> 12`, and `4294967297` (`2^32 + 1`); 64-bit `long` overflow freedom up to `\|year\| ≤ 10^15` |
| `Stamps.lean` | `parse_the_stamp_text_as_time`, `read_the_time_from_the_day_first_stamp_text`, `read_the_time_from_the_clock_stamp_text`, `parse_the_stamp_text_as_accepted_time` | 116 (116) | 1364 (`394` RFC, `527` day-first, `206` clock, `237` accepted) + `12` assertions | Pairwise-disjoint dispatch across the three accepted timestamp formats; strict calendar & `digit_count == 0` rejection; tight calendar bounds (`[0000-01-01 - 23:59, 9999-12-31 + 23:59]`) & intermediate `std::time` microsecond arithmetic overflow freedom; silent-UTC, `Z`-ignoring, epoch-collision, and non-injectivity properties |
| `WriterText.lean` | `append_the_escaped_json_text`, `append_the_json_string`, `stays_within_the_nesting_law` (+ `decodeJsonString`) | 51 (75) | 1041 (`469` escape/round-trip, `555` nesting, `17` string-parse) + `13` assertions | Run-batching equivalence; `ValidEscapedContent` grammar soundness & no raw control/quote/backslash bytes; `1x..6x` output length bounds; UTF-8 validity kept in both directions & raw invalid-UTF-8 vs `\uD800` surrogate contrast; unescape inversion & injectivity; prefix-balance nesting equivalence vs stack `WellFormedBrackets`; depth ceiling `127` & structural transparency of encoded strings |
| `Codecs.lean` | Cross-module `WriterText ↔ FieldErrors`; `normalize_the_real_number_wire_text`, `the_real_number_wire_text`, `append_the_json_stamp`, `read_the_date_time_from_the_stamp_text`, `read_the_tz_date_time_from_the_stamp_text`, `@JsonRaw`, `canonicalize`, `without_keys_in_json`, `from_json` | 24 (61) | 18 (`12` real-norm, `6` `without_keys`) + `33` assertions | `WriterText.staysWithinNestingLaw = FieldErrors.staysWithinTheNestingLaw`; `decodeJsonString ↔ parseString`; `parseDocument (encodeJsonString s) = some (.str s)`; `the_real_number_wire_text` non-finite `"null"` & normalization idempotence; negative-`usec` `DateTime` `long::min` underflow avoidance; `@JsonRaw` injection & empty-omission proof; `canonicalizeEntries` strict key sorting & idempotence; top-level redaction soundness for `without_keys_in_json`; signed/unsigned narrowing bounds |
| **Total** | | **249 (401)** | **4945** table vectors (+ inline assertions) | `0` `sorry`, `0` `admit`, `0` `axiom`, `0` `native_decide`, `0` warnings |

## C3 Bugs Found and Fixed

1. **Missing empty-digit guard (`src/json_from.c3` — `read_the_stamp_digits_at_the_cursor_index`, lines 618–645)**: Previously returned `0` when zero digits appeared at cursor/EOF, silently accepting `"-01-01"`, `"2024-01-01T:00"`, `"2024-01-01T12:"`, `"2024-01-01+"`, and `"2024-01-01+05:"`. Now returns `JSON_FIELD_NOT_FOUND~` when `digit_count == 0`.
2. **Fractional seconds without time part or digits (`src/json_from.c3` — `parse_the_stamp_text_as_time`, lines 726–770)**: Previously allowed `".5"` on date-only strings (`"2024-01-01.5"`) and a bare dot with zero digits (`"2024-01-01T12:00:00."`, `"2024-01-01T12:00:00.Z"`). Now tracks `has_time_part` and requires `has_time_part` and `fraction_digit_count > 0`.
3. **32-bit month cast wraparound and missing negative time guards (`src/json_from.c3` — `get_the_days_in_the_stamp_month` & `check_the_day_first_stamp_numbers`, lines 898–930)**: Previously called `Month::from_ordinal((int)month_value - 1)` without validating `1 <= month_value <= 12` (so `4294967297L` truncated to `0`/`JANUARY` and out-of-range ordinals could panic), and `check_the_day_first_stamp_numbers` lacked `< 0` guards on `hour_value`, `minute_value`, and `second_value`. Added explicit bounds checks in both functions.
4. **Missing mandatory blank in day-first timestamps (`src/json_from.c3` — `read_the_time_from_the_day_first_stamp_text`, lines 952–957)**: Previously skipped zero or more blanks after the 4-digit year, accepting `"01/02/202412:30"`. Now requires at least one blank (`cursor_index > before_blanks`).
5. **Signed `long::min` underflow in negative sub-second normalization (`src/json_to.c3` — `append_the_json_stamp`, lines 450–475)**: In `JsonDtFormat.DEFAULT`, formatting a `DateTime` with `usec < 0` previously computed `datetime::from_time((Time)(instant_useconds - remainder_useconds - 1000000))` unconditionally, risking signed underflow near `long::min`. Now guards `instant_useconds - remainder_useconds >= long::min + 1000000` with a borrow fallback.

## Documented Design Behaviors (Kept in C3)

- `FieldErrors`: `String.trim_right()` strips non-JSON whitespace such as `\f` (`0x0C`) and `\v` (`0x0B`), column numbers count UTF-8 bytes (`0` on empty input), `fieldName` is spliced verbatim without escaping into `missing_field_error_text`, `std::encoding::json::parse` mutates global `json::max_depth` non-atomically and parses integer tokens with `to_long(10)` (refusing syntactically valid JSON integers outside `int64`), and `json_c3` passes raw invalid non-UTF-8 bytes `>= 0x80` through unchanged while rejecting lone `\uD800` escapes.
- `Stamps` & `Codecs`: `parse_the_stamp_text_as_time` treats timezone-less timestamps as UTC and accepts `Z`/offsets on date-only strings (`"2024-01-01Z"`, `"2024-01-01+02:00"`), `read_the_time_from_the_day_first_stamp_text` strips a trailing `"Z"` before checking trailing blanks (`"01/02/2024 12:30Z"`), `read_the_clock_stamp_text` yields `1970-01-01` epoch-day timestamps indistinguishable from `"1970-01-01THH:MM:SSZ"`, `read_the_tz_date_time_from_the_stamp_text` discards parsed offsets by hardcoding `gmt_offset = 0`, `datetime::from_time` leaves negative sub-seconds on epoch-0 (`1969-12-31T23:59:59.500000Z` -> `1970-01-01 00:00:00`, `usec = -500000`), year-boundary timezone shifts reach years `-1` and `10000`, `TIME` drops seconds while `MINUTES` truncates sub-minutes, `@JsonRaw` omits empty strings and splices non-empty raw fragments verbatim, and missing struct fields are silently zero-initialized by `from_json`.

## Reproducible Commands

From the repository root, with `lake` from an [elan](https://github.com/leanprover/elan) install on the `PATH`:

```bash
cd proofs
lake build
lake exe gen_vectors
grep -rnE '\b(sorry|admit|axiom|native_decide)\b' JsonSpec
cd .. && c3c test
```

`lake exe gen_vectors` rewrites `../test/lean_*_conformance_test.c3`; a second run leaves them unchanged.
