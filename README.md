# json_c3

JSON for [C3](https://c3-lang.org) the way C# does it: hand the compiler a pointer and it writes the wire.

```c3
String text = json_c3::to_json{Item}(&item);
Item? item = json_c3::from_json{Item}(text);
```

Pure stdlib — the parser is `std::encoding::json`, the DOM is `std::collections::object`. No C libraries, no dependencies, no comments in source.

## The whole API

| door | answers |
|---|---|
| `to_json{T}(T* value)` | the compact wire text of any value, by reflection |
| `from_json{T}(String text)` | `T?` — the same walk backwards, same tags |
| `parse_document(Allocator allocator, String text)` | `Object*?` — the strict DOM of any text (object, array or scalar root) |
| `canonicalize(Allocator allocator, String text)` | `String?` — the same document compact, every object's keys sorted bytewise |
| `without_keys(Allocator allocator, Object* document, String[] keys)` | `Object*` — the document without the named keys |
| `without_keys_in_json(String text, String[] keys)` | `String?` — drops named keys from raw JSON text |
| `find_the_first_absent_field(Object* document, String[] required_fields)` | `String?` — the first required key the document lacks, in the caller's order (or `NOT_FOUND~`); an explicit `null` counts as present |
| `find_the_first_absent_field_in_json(String text, String[] required_fields, String* out_absent_field)` | `bool` — the same walk straight from the text, so a caller never holds an `Object*`; text that does not parse lacks every field |
| `missing_field_error_text(String field, String text)` | `String` — serde's ``missing field `x` at line L column C``, the position being the end of the text without trailing blanks |
| `check_if_the_text_is_a_json_value(String text)` | `bool` — the parse gate |

Faults: `JSON_BODY_REFUSED` (a parse: malformed, past the depth law) and `JSON_FIELD_NOT_FOUND` (a bind: the payload's kind is not the member's kind).

## One name, every shape

The type between the braces is the whole type — the one macro answers a struct, a slice, a list, a map, a primitive:

```c3
json_c3::to_json{Item}(&item);
json_c3::to_json{Item[]}(&slice);
json_c3::to_json{ItemList}(&list);
json_c3::from_json{ItemList}(text);
```

`c3c 0.8.6` refuses a nested generic written inline in the specializer (`to_json{List{Item}}`), so a list travels under an alias — one line per list type:

```c3
alias ItemList = List{Item};
```

## The struct IS the contract

A member is declared once and both directions follow it. The wire order is the **declaration order**; a `T*` member is the C# nullable — `null` on the wire when the pointer is null, and null again when the key is absent or null on the way back.

| member type | on the wire |
|---|---|
| `String` | escaped text, byte-exact with `serde_json` |
| `bool`, `short`, `int`, `long`, `uint`… | a number / `true` / `false` |
| `double`, `float` | `%.17g` — `1.0` → `1`, `1e20` → `1e+20`, non-finite → `null` |
| `DateTime`, `TzDateTime` | `"YYYY-MM-DDTHH:MM:SS.ffffffZ"` |
| a nested struct | an object, recursed |
| `T[]`, `T[N]`, `List{T}` | an array |
| `HashMap{String, V}`, `SortedMap{String, V}` | a dynamic object |
| `Object*` | the DOM, embedded verbatim |
| `T*` of any of them | the value, or `null` |

Anything else stops the compile — never garbage bytes.

## The tags

```c3
String  contractId @JsonName("contract_id");   // the wire key, both directions
String  auditTrail @JsonSkip;                  // never written, never read
double* miles      @JsonOmitNull;              // the key disappears when null
String* result     @JsonRaw;                   // already-serialized JSON: embedded verbatim,
                                               // and any embedded value binds back into text
DateTime stamp     @JsonDtFormat("minutes");   // "YYYY-MM-DD HH:MM"
```

## The laws

- **Strict like serde**: `JsonFlavor.JSON` — no comments, no trailing commas, nothing after the document.
- **The recursion limit**: depth 127 parses, depth 128 refuses (`JSON_MAXIMUM_NESTING_DEPTH`), the `serde_json 1.0.151` law.
- **Memory**: every text, slice and pointee lives on the caller's pool — call the doors inside an `@pool`.
- **Doubles** are the library's one deliberate divergence from `serde_json`'s ryu: the stdlib `%.17g` spelling, pinned by the tests.

## Build & Dependencies

Zero external dependencies — `json_c3` uses only the C3 standard library (`c3c 0.8.x`), with no C libraries required.

```sh
c3c build          # build/json_c3.c3l
c3c test           # 53 tests
c3c benchmark bench
```

Depend on it from another project the way any `.c3l` is consumed: put `json_c3.c3l` on a `dependency-search-paths` entry and list `json_c3` under `dependencies`.

## Benchmarks

Measured on Apple M3 Max (16 cores, macOS arm64), `c3c 0.8.6` (LLVM 23.1.2), `-O3` (`c3c benchmark bench --benchmark-csv-report`):

| Benchmark | Iterations | Avg Latency | StdDev | Throughput |
| --- | ---: | ---: | ---: | ---: |
| `to_json_small_struct` | 50,000 | 1.31 us | 3.02 us | ~761k ops/s |
| `from_json_small_struct` | 50,000 | 643 ns | 518 ns | ~1.56M ops/s |
| `to_json_list_50_items` | 5,000 | 63.60 us | 7.22 us | ~15.7k pages/s (~786k items/s) |
| `from_json_list_50_items` | 5,000 | 39.93 us | 5.20 us | ~25.0k pages/s (~1.25M items/s) |
| `canonicalize_nested_document` | 10,000 | 1.54 us | 608 ns | ~651k ops/s |
| `parse_rfc3339_timestamp` | 100,000 | 115 ns | 130 ns | ~8.70M ops/s |

## Why the internals are public

`to_json` and `from_json` are macros, and a macro expands in the caller's module — so the walkers they call (`write_the_json_value`, `bind_the_json_value`, …) must be reachable from there. They are the engine's organs, not doors: call the doors above.
