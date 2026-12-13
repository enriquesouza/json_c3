# json_c3

Compile-time reflection JSON serialization and strict parsing for [C3](https://c3-lang.org) (`0.8.x`), with zero external dependencies and formal verification in Lean 4 ([`proofs/`](./proofs/README.md)).

- **Pure C3 stdlib**: No C libraries or third-party packages required (`std::encoding::json` + compile-time reflection).
- **Zero boilerplate**: `json_c3::to_json{T}(&value)` and `json_c3::from_json{T}(text)` work directly on structs, slices, `List{T}`, maps, `Maybe{T}`, `DateTime`, and `TzDateTime`.
- **Serde-compatible strictness**: Exact JSON string escaping, strict RFC 8259 parsing (no comments or trailing commas), and a hard nesting depth cap of `127` (`JSON_MAXIMUM_NESTING_DEPTH`).
- **Field tags**: `@JsonName`, `@JsonSkip`, `@JsonOmitNull`, `@JsonRaw`, and `@JsonDtFormat`.

---

## Download & Install

### Option A — Add to your C3 project (prebuilt `.c3l` package)

Download [`json_c3.c3l`](https://github.com/enriquesouza/json_c3/releases/download/v0.1.0/json_c3.c3l) into your project's `lib/` folder:

```sh
mkdir -p lib
curl -fSL https://github.com/enriquesouza/json_c3/releases/download/v0.1.0/json_c3.c3l -o lib/json_c3.c3l
```

Register `lib/` and `"json_c3"` in your `project.json`:

```json
{
  "dependency-search-paths": [ "lib" ],
  "dependencies": [ "json_c3" ]
}
```

### Option B — Build from source

```sh
git clone https://github.com/enriquesouza/json_c3
cd json_c3

c3c build            # Outputs build/json_c3.c3l (default target)
c3c test             # Runs all 53 unit and Lean conformance tests
c3c benchmark bench  # Runs -O3 native benchmarks
```

> Memory lifecycle: `to_json` and `from_json` allocate strings, slices, and bound values using the caller's temporary allocator (`tmem`). Always invoke them inside an `@pool()` scope so request/frame memory is reclaimed automatically.

---

## Quick Start

```c3
module example;

import json_c3;
import std::io;
import std::time;
import std::time::datetime;

struct Product
{
	long id;
	String name;
	double price;
	bool active;
	DateTime created_at;
}

fn void main()
{
	@pool()
	{
		Product item = {
			.id = 42,
			.name = "Modular Keyboard",
			.price = 149.90,
			.active = true,
			.created_at = datetime::from_time((Time)1709209845123456),
		};

		// Serialize struct -> JSON text
		String payload = json_c3::to_json{Product}(&item);
		io::printn(payload);

		// Deserialize JSON text -> struct (returns optional Product?)
		Product? decoded = json_c3::from_json{Product}(payload);
		if (try ok = decoded)
		{
			io::printfn("Decoded item #%d: %s ($%.2f)", ok.id, ok.name, ok.price);
		}
	};
}
```

---

## Implementation Examples

### 1. Field tags, `Maybe{T}` optionals, and date formatting

```c3
import json_c3;
import std::collections::maybe;
import std::time;

struct AccountDto
{
	long id;
	String email_address @JsonName("email");   // Custom JSON key name
	String password_hash @JsonSkip;            // Omitted from both JSON output and input
	Maybe{String} nickname;                    // Writes `null` when absent; reads `null` or missing key back as absent
	Maybe{double} discount @JsonOmitNull;      // Key omitted completely when absent
	Maybe{String} raw_metadata @JsonRaw;       // Valid JSON fragment embedded/captured verbatim
	DateTime expires_on @JsonDtFormat("date"); // Formats as "YYYY-MM-DD"
	DateTime slot_at @JsonDtFormat("minutes"); // Formats as "YYYY-MM-DD HH:MM"
}
```

Supported `@JsonDtFormat(...)` formats:
- Default (no tag): `"YYYY-MM-DDTHH:MM:SS.ffffffZ"`
- `"seconds"`: RFC 3339 seconds (`"YYYY-MM-DDTHH:MM:SSZ"`)
- `"minutes"`: `"YYYY-MM-DD HH:MM"`
- `"date"`: `"YYYY-MM-DD"`
- `"time"`: `"HH:MM"`

### 2. Lists, nested structs, and maps

`c3c 0.8.6` does not allow inline nested generics inside a generic type argument (such as `to_json{List{OrderItem}}`), so declare a one-line `alias` for `List{T}` types:

```c3
import json_c3;
import std::collections::list;
import std::collections::map;

struct OrderItem
{
	String sku;
	int quantity;
}

alias OrderItemList = List{OrderItem};

struct OrderPage
{
	long page;
	OrderItemList items;
	HashMap{String, long} counts;
}
```

Then serialize or parse `OrderPage` with `json_c3::to_json{OrderPage}(&page)` and `json_c3::from_json{OrderPage}(payload)`.

### 3. Required-field validation, canonical JSON, and key stripping

Check required JSON keys directly from text without allocating your own DOM traversal, or produce deterministic canonical JSON for hashing/signing:

```c3
import json_c3;

fn void inspect_payload(String json_text)
{
	@pool()
	{
		String[2] required = { "email", "name" };
		String missing_field;
		if (json_c3::find_the_first_absent_field_in_json(json_text, required[..], &missing_field))
		{
			String err_msg = json_c3::missing_field_error_text(missing_field, json_text);
			// Produces: missing field `email` at line 1 column 24
			return;
		}

		// Compact JSON with every object's keys sorted bytewise
		if (try canon = json_c3::canonicalize(tmem, json_text))
		{
			// Strip sensitive keys from raw JSON text
			String[1] hidden = { "secret_token" };
			if (try sanitized = json_c3::without_keys_in_json(canon, hidden[..]))
			{
				(void)sanitized;
			}
		}
	};
}
```

### 4. Handling parse and binding faults

- `JSON_BODY_REFUSED`: Malformed JSON syntax, trailing tokens, or nesting depth exceeding `127`.
- `JSON_FIELD_NOT_FOUND`: JSON value type does not match the target C3 field type (or timestamp parsing failed).

```c3
Product? parsed = json_c3::from_json{Product}(raw_body);
if (catch err = parsed)
{
	if (err == json_c3::JSON_BODY_REFUSED)
	{
		// Invalid JSON syntax or excessive nesting
	}
	else if (err == json_c3::JSON_FIELD_NOT_FOUND)
	{
		// Type mismatch against Product fields
	}
}
```

---

## Supported Types & API Reference

| C3 Field Type | JSON Representation |
| --- | --- |
| `String` | JSON string (escaped byte-for-byte like `serde_json`) |
| `bool`, signed/unsigned integers | JSON `true`/`false` or integer number |
| `double`, `float` | `%.17g` compact float (`1.0` -> `1`, non-finite -> `null`) |
| `DateTime`, `TzDateTime` | ISO/RFC string (`"YYYY-MM-DDTHH:MM:SS.ffffffZ"` by default) |
| Nested `struct` | JSON object in declaration order |
| `T[]`, `T[N]`, `List{T}` | JSON array |
| `HashMap{String, V}`, `SortedMap{String, V}` | JSON object |
| `Object*` | Arbitrary JSON DOM node embedded verbatim |
| `Maybe{T}` / `T*` | `T` value or JSON `null` |

| Function / Macro | Description |
| --- | --- |
| `to_json{T}(T* value)` | Serializes any supported value to compact JSON text |
| `from_json{T}(String text)` | Parses and binds JSON text into `T?` |
| `parse_document(Allocator, String)` | Strict parser returning `Object*?` |
| `canonicalize(Allocator, String)` | Returns compact JSON with keys sorted bytewise (`String?`) |
| `without_keys_in_json(String, String[])` | Drops named keys directly from JSON text (`String?`) |
| `without_keys(Allocator, Object*, String[])` | Returns an `Object*` without the named keys |
| `find_the_first_absent_field_in_json(text, required, &out)` | Checks required keys straight from JSON text (`null` counts as present) |
| `find_the_first_absent_field(doc, required)` | Same check on a parsed `Object*` (`String?`) |
| `missing_field_error_text(field, text)` | Formats `missing field \`<name>\` at line L column C` |
| `check_if_the_text_is_a_json_value(text)` | Returns `true` if `text` is valid strict JSON |

*(Internal walker functions are public solely because C3 macros expand at the caller's call site.)*

---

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

---

## Formal Verification

Calendar math, escaping, depth limits, timestamp codecs, and required-field diagnostics are modeled and proven in Lean 4 (`v4.36.0`, core Lean only, `0 sorry` / `0 axiom`) with **249 public (401 total) theorems** and **4,945 generated C3 conformance vectors** in [`proofs/`](./proofs/README.md):

```sh
cd proofs && lake build && lake exe gen_vectors
```

---

## License

MIT — see [LICENSE](./LICENSE).
