# json_c3

A byte-exact JSON writer, a strict JSON reader, and reflection marshal/unmarshal for [C3](https://c3-lang.org) — pure stdlib, no C libraries, no dependencies.

Ported from a production C/C3 API codebase where the wire contract with `serde_json` (Rust) was frozen byte for byte; the suites pin every law below.

## The writer: compact output, `serde_json::to_string`-exact

`JsonWriter` appends compact JSON (no spaces) into its own `DString`, exactly like `serde_json::to_string`.

### Escaping is the frozen contract

String escaping is **byte-exact with serde_json's default formatter**:

| byte | output |
|---|---|
| `"` (0x22) | `\"` |
| `\` (0x5C) | `\\` |
| `\b` `\t` `\n` `\f` `\r` | short forms, as serde_json prints them |
| every other control byte < 0x20 | `\u00xx` with **lowercase** hex digits |
| everything else — UTF-8 multibyte sequences and DEL (0x7F) included | passes through untouched |

This table is the wire law; the library does not "improve" it. Keys are escaped exactly like values.

### Presence doors

`c3c 0.8.6` rejects optional parameters, so presence travels as has-flag pairs:

- `writeTextIfPresentToTheJsonObject` — skip the field entirely when absent (`serde` `skip_serializing_if = "Option::is_none"`);
- `writeTheTextOrNullToTheJsonObject` / `writeTheNumberOrNullToTheJsonObject` / `writeTheBooleanOrNullToTheJsonObject` — an explicit `null` field when absent (the `Option` that stays);
- zero and `false` are **values**, never absence.

### The double door: `%.17g`

`formatTheRealNumberAsResponseText` is the library's **one deliberate divergence from serde_json**: no hand-written shortest-round-trip ladder — the door answers through the stdlib spelling `string::tformat("%.17g", ...)` (measured shortest-round-trip digits) and pins what it produces. Divergences from serde_json's ryu output, all deliberate and test-pinned:

- whole numbers print without the `".0"` — `1.0` → `"1"`, `0.0` → `"0"`, `-0.0` → `"-0"` (serde_json: `"1.0"`, `"0.0"`, `"-0.0"`);
- magnitudes past ~1e15 print exponent text — `1e20` → `"1e+20"` (serde_json: `"1e20"`);
- non-finite values answer `"null"`, exactly like serde_json.

### Other writer laws

- A value outside any open container writes **nothing** (a naked value is a caller bug — never emit invalid JSON).
- Nesting past `JSON_MAXIMUM_WRITER_NESTING_DEPTH` (32) silently stops opening new containers.
- `writeRawNumberToTheJsonObject` accepts only plain-decimal text — `[minus] digits [. digits]` — and writes anything else as nothing: no float math, no exponent, no trailing dot.
- `writeRawJsonWithKeyToTheJsonObject` embeds a pre-serialized fragment verbatim; an empty fragment writes nothing.
- Closing a container of the wrong kind `assert`s: close what you opened.

## The reader: strict, like `serde_json`

Reading is strict: **no comments, no trailing commas, no content after the document**, valid UTF-8, honest control bytes, lone surrogates refused, numbers past the double range refused. The std parser is pinned to `JsonFlavor.JSON` at every entry — the stdlib default is JSONC (comments allowed), and this library neutralizes that.

### The depth cap (the serde recursion law)

```c3
const sz JSON_MAXIMUM_NESTING_DEPTH = 127; // serde_json 1.0.151: depth 127 parses, 128 fails
```

Every entry that turns bytes into a document runs a structural nesting pre-scan (string literals and escapes skipped) and faults past 127 — the serde_json "recursion limit exceeded" arm. The std parser's own ceiling (64) is pinned to 128 per parse so it sits under, not over, the law; the pre-scan stays the enforcing gate.

### Bounds and faults

- **Depth** — capped on every parse entry (see above).
- **Width** — the depth cap bounds the tree shape, not scalar bytes; `getTheTextWithinWidthFromTheJson` trims, refuses blank, and cuts at a caller-defined **character** width on a UTF-8 boundary (multi-byte characters never split).
- **Faults** — `JSON_BODY_REFUSED` (parse entries), `JSON_FIELD_NOT_FOUND` (getters: absent, null, wrong kind, blank), `JSON_RENDER_REFUSED` (a document that would not survive the writer's 32-level render stack faithfully — fail-closed, never a shallow render). Every fault folds into the caller's `?? default` / `@catch` arm.

### Other reader laws

- The document tree is built on the caller's pool (`tmem` under the enclosing `@pool`) — everything dies with the scope in one bulk release, nothing is ever freed by hand.
- Duplicate keys resolve **last-win** (std DOM overwrite); a caller needing a refusal owns it above this module.
- A whole number past int64 refuses the **whole body** at parse — fail-closed earlier than folding to not-found.
- An embedded `\u0000` travels **in place** (C3 fat-pointer strings): getters return the full text and renders re-escape the byte, so the round trip is exact.
- Typed getters never coerce: a number is not a text, a text holding digits is not a number, `1.5` is not a whole number — every mismatch is `JSON_FIELD_NOT_FOUND`, never rounded or parsed out of text.

## The reflection layer: the declaration IS the wire contract

`tudo via reflection` — a dto never writes a hand-rolled render door. `json_reflect.c3` walks `$Dto::members` **in declaration order**, and the declaration order IS the wire order; the frozen-key law reduces to "spell the struct". The consumer lens is one line:

```c3
String wireText = json_c3::marshal{ListingDto}(&listing);   // bytes through the writer doors
ListingDto?  back     = json_c3::unmarshal{ListingDto}(wireText); // bind by the same declarations
```

### The tag set (compile-time, on member declarations)

| tag | attrmacro | law |
|---|---|---|
| `@tag("json_name", "wire_key")` | `@JsonName("wire_key")` | the emitted and expected key is the tag text — one key answer serves both directions, so the rename cannot drift |
| `@tag("json_skip", true)` | `@JsonSkip` | the member is skipped **entirely**: never emitted, never read, never faults |
| `@tag("json_omit_null", true)` | `@JsonOmitNull` | a null `T*` member's key is **absent** from the marshal entirely (the filled pointer walks unchanged); a marshal tag only |
| `@tag("json_dt_format", "minutes")` | `@JsonDtFormat("minutes")` | a `DateTime`/`TzDateTime` member renders in **minute grain** `YYYY-MM-DDTHH:MM` instead of the full microsecond stamp; a marshal tag only — the unmarshal parses both shapes back regardless |

### The stamp members (DateTime / TzDateTime)

A member of type `DateTime`, `TzDateTime`, or a pointer or slice of either rides the wire as the quoted stamp text `YYYY-MM-DDTHH:MM:SS.ffffffZ` — microsecond precision, always zero-padded, always `Z`, **byte-compatible with the foundation conversors' timestamp format** (the emitter and the parse door are ported into `json_datetime.c3`, which owns every stamp byte). `std::time`'s `Time` is epoch **microseconds**, so the round trip is the same instant bit for bit; a `TzDateTime` renders its wall clock and always spells `Z` (the member's `gmt_offset` never travels), and the parse accepts both grains plus the date-only shape, folding back through `datetime::from_time` / `from_time_tz(micros, 0)`.

### The top-level slice doors

```c3
String wireText     = json_c3::marshal_slice{ListingDto}(&items);     // [...] — the empty slice spells []
ListingDto[]? back  = json_c3::unmarshal_slice{ListingDto}(payload); // a top-level array binds into a pool slice
```

Every element walks its own declaration through the same doors a member value rides, so a slice of stamp-carrying dtos spells the same element bytes the object door spells. A non-array root (or a non-object element) refuses `JSON_BODY_REFUSED`.

### Marshal laws

- Members render **in declaration order** through the writer doors — strings ride the serde-exact escape table, doubles answer the `%.17g` DOUBLE TEXT LAW door (non-finite → `null`), stamps answer the ported conversor emitter, the comma law holds. The marshal is a walker, not a formatter: it spells no JSON of its own.
- A null `T*` member writes the explicit `"key":null`; a filled one writes the value behind it (`@JsonOmitNull` drops the key instead).
- Zero, `false`, and the empty slice are **values** (`[]`), never absence.
- A nested dto struct recurses; a slice renders `[...]`.
- The supported member set: `String`, whole numbers, `double`/`float`, `bool`, `DateTime`, `TzDateTime`, nested dto structs, slices of any of them, and `T*` of any of them. Anything else (an enum, a std container, a fixed array) is a **compile-time error**, never garbage bytes.

### Unmarshal laws

- Parses through the strict reader (`parseTheJsonDocument`: object root, the 127-level depth law) and binds members by wire key — `@json_name` honored both directions.
- A `T*` member **stays null** when the key is absent or explicit `null` (the serde `Option`); a present value allocates its pointee on the caller's pool.
- A member with no nil spelling that the payload omits **keeps its value** (a fresh dto reads zero). Unknown payload keys are ignored.
- A type mismatch faults `JSON_FIELD_NOT_FOUND` (the reader's wrong-kind fault): a text is not a number, null is not a value member, a negative whole number is not an unsigned member, garbage is not a stamp. A float member accepts a whole-number payload (prices carry whole numbers). Malformed or non-object bodies fault `JSON_BODY_REFUSED`.
- The dto's strings, slices and pointees live on the caller's pool — call both doors inside an `@pool`, exactly like the reader and writer.

## Doors

**Writer** (`src/json_writer.c3`): `createTheJsonWriter`, `getTheJsonText`, `startTheJsonObject[WithKey]`, `endTheJsonObject`, `startTheJsonArray[WithKey]`, `endTheJsonArray`, `writeTheFieldNameToTheJsonObject`, `writeTextToTheJsonObject`, `writeTextIfPresentToTheJsonObject`, `writeTheTextOrNullToTheJsonObject`, `writeNumberToTheJsonObject`, `writeTheNumberOrNullToTheJsonObject`, `writeBooleanToTheJsonObject`, `writeTheBooleanOrNullToTheJsonObject`, `writeNullToTheJsonObject`, `writeRawNumberToTheJsonObject`, `writeRawJsonWithKeyToTheJsonObject`, `writeNumbersToTheJsonArrayWithKey`, `formatTheRealNumberAsResponseText` (`%.17g`), `checkIfTheTextIsARawNumber`.

**Reader** (`src/json_reader.c3`): `parseTheJsonDocument` (object root), `checkIfTheTextIsAJsonValue` (any root), typed getters — `getTheText/Number/Boolean/RealNumber/Array/ObjectFromTheJson` and the `...FromTheJsonObject` twins — `checkIfTheJsonHoldsTheKey`, array element doors (default-answer: out of range / wrong kind reads as empty, zero, false), `getTheTextWithinWidthFromTheJson[Object]`, raw/render doors — `getTheRawJsonTextFromTheJson[Object]` (document order), `getTheSortedCompactJsonText` (bytewise-sorted keys, the serde `Value` BTreeMap order), `getTheRawJsonTextWithoutKeysFromTheJsonObject` (redaction), shared empty views and count doors.

**Reflection** (`src/json_reflect.c3`): `marshal{Dto}(&dto)` — the compact frozen wire bytes, declaration order; `unmarshal{Dto}(payload)` — binds by the same declarations; `marshal_slice{Dto}(items)` / `unmarshal_slice{Dto}(payload)` — the top-level `[...]` doors; the `@JsonName` / `@JsonSkip` / `@JsonOmitNull` / `@JsonDtFormat` attrmacro spellings (raw `@tag(...)` equally honored).

**Stamps** (`src/json_datetime.c3`): `formatTheStampIntoTheBuffer` (the ported conversor emitter), `JsonWriter.writeTheStampToTheJsonObject[.writeTheTzStampToTheJsonObject]` (the writer doors the walker rides), `parseTheStampTextAsTime` (the ported parse door — full grain, minute grain, date-only, `Z` or `±hh:mm`), `readTheDateTimeFromTheStampText` / `readTheTzDateTimeFromTheStampText` (the fault-folding binds).

## Usage

```c3
import json_c3;

// Write
@pool()
{
    JsonWriter writer = json_c3::createTheJsonWriter();
    writer.startTheJsonObject();
    writer.writeTextToTheJsonObject("name", "Ana");
    writer.writeRawNumberToTheJsonObject("price", "1000.0");
    writer.startTheJsonArrayWithKey("tags");
    writer.writeTextToTheJsonObject("", "alpha");
    writer.endTheJsonArray();
    writer.endTheJsonObject();
    String json = writer.getTheJsonText(); // {"name":"Ana","price":1000.0,"tags":["alpha"]}
};

// Read (strict, depth-capped)
@pool()
{
    json_c3::Object*? doc = json_c3::parseTheJsonDocument(body);
    if (@catch(doc)) { /* invalid body */ }
    String? name = json_c3::getTheTextFromTheJson(doc!!, "name") ?? "";
};

// Reflect a dto — the declaration IS the contract, one line each way
struct ListingDto
{
    String titleText;
    int roomCount;
    String* noteText;                              // null -> "noteText":null
    String internalNotes @tag("json_skip", true);  // never on the wire
    String contractId @JsonName("contract_id");    // renamed on the wire
    DateTime createdAtStamp;                       // "1970-01-01T00:00:00.000000Z" shape, always Z
    DateTime publishedAtMinute @JsonDtFormat("minutes"); // "YYYY-MM-DDTHH:MM" grain
}

@pool()
{
    ListingDto listing = { .titleText = "Casa Azul", .roomCount = 3, .noteText = null, .internalNotes = "x", .contractId = "CT-12", .createdAtStamp = std::time::datetime::from_time(0), .publishedAtMinute = std::time::datetime::from_time(0) };
    String wireText = json_c3::marshal{ListingDto}(&listing);
    // {"titleText":"Casa Azul","roomCount":3,"noteText":null,"contract_id":"CT-12","createdAtStamp":"1970-01-01T00:00:00.000000Z","publishedAtMinute":"1970-01-01T00:00"}
    ListingDto? back = json_c3::unmarshal{ListingDto}(wireText);
    ListingDto[] items = { listing, listing };
    String arrayText = json_c3::marshal_slice{ListingDto}(items); // [...]
};
```

## Build and test

Requires `c3c` 0.8.x (compiled and tested with 0.8.6).

```sh
c3c build            # build/json_c3.c3l (source-lib)
c3c build json_c3_static   # build/json_c3_static.a (static-lib)
c3c test             # 70 tests
```

To depend on it from another project, copy `build/json_c3.c3l` into the consuming project's `lib/` and add `"json_c3"` to its `dependencies`.

## License

MIT — see [LICENSE](LICENSE).
