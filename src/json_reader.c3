// json_reader — the one JSON parser and the getters over it.
//
// C3 SHAPE. The parser wraps std::encoding::json over the std DOM
// (std::collections::object): json::parse builds an Object* tree on the
// caller's pool (tmem under the enclosing @pool), so the whole document —
// string values included — dies with the scope in one bulk release and
// nothing that comes back from these getters is ever freed by hand.
// JsonDocument / JsonArray / JsonObject are three views over one value; the
// std DOM has one type, Object*, and the doors keep view-shaped names
// anyway — the views collapsed into Object* is this port's adaptation.
//
// READING IS STRICT, like serde_json: no comments, no trailing commas, no
// content after the document, valid UTF-8 text, honest control bytes, lone
// surrogates refused, numbers past the double range refused. The std parse
// enforces these arms under JsonFlavor.JSON (the std DEFAULT is JSONC, which
// accepts comments — every parse entry pins the strict flavor explicitly;
// each arm is pinned by the tests). What the std parse does NOT enforce —
// the serde recursion law — the module enforces itself:
//
// ---- the bounds contract (every parse entry in this module, no exceptions) --
//
// DEPTH. Every entry that TURNS BYTES INTO A DOCUMENT runs the nesting scan
// first and faults past the limit: parseTheJsonDocument,
// checkIfTheTextIsAJsonValue and getTheSortedCompactJsonText all funnel into
// parseTheJsonTextOfAnyKind, the single scan site — the depth walk refusing
// past JSON_MAXIMUM_NESTING_DEPTH the way serde_json's "recursion limit
// exceeded" does (measured against serde_json 1.0.151: depth 127 parses,
// depth 128 fails). The std parser's own ceiling (max_depth, default 64)
// sits UNDER the law, so each parse pins it to 128 — one same-value write of
// a constant, benign even under concurrent parses, and the pre-scan above it
// remains the enforcing gate. The getters over an ALREADY-PARSED document
// read a document that some entry above already depth-checked, so they
// inherit the cap; their own work is tree walks with no recursion past the
// render gate below.
//
// WIDTH. The depth cap bounds the tree shape; it does NOT bound the bytes of
// one scalar. A caller that stores a text into a width-capped column reads
// through getTheTextWithinWidthFromTheJson / ...FromTheJsonObject: trimmed,
// refused when blank, cut at the caller's character width on a UTF-8
// boundary — the single width-cap home, so no caller grows its own
// trim/clip twin.
//
// WHAT A FAULT MEANS. Malformed text, nesting past the limit, or an
// out-of-memory parse all fold into JSON_BODY_REFUSED (parse entries), and
// JSON_FIELD_NOT_FOUND (getters: absent, null, wrong kind, blank) and
// JSON_RENDER_REFUSED (the render gates) — the caller's `?? default` /
// @catch arm answers "the body is not valid JSON" / "the field is not
// usable" without the module trying to tell the causes apart. The parser's
// memory has no fixed ceiling of its own: the std DOM allocates on the
// caller's pool, so the resource bound belongs to the caller's transport
// layer (a request-body size cap, for a server).
//
// DOCUMENTED BEHAVIORS, all pinned by the tests:
//   - DUPLICATE KEYS: the std DOM map overwrite means LAST-WIN. This module
//     does not walk keys; a caller that needs a duplicate refusal owns it
//     above this module.
//   - WHOLE NUMBERS PAST INT64: the std parse reads integers through
//     to_long, so a whole number past int64 refuses the WHOLE BODY —
//     fail-closed earlier than folding to not-found inside the getter.
//   - EMBEDDED NUL: a C3 String is a fat pointer, so an escaped \u0000
//     travels in place — the getter hands back the FULL text and the render
//     is faithful (the writer re-escapes \u0000); the round trip is exact.
//   - RAW RENDER DEPTH: the render rides the JsonWriter's 32-level stack and
//     refuses deeper documents (fail-closed, never a shallow render).
//   - OBJECT KEY ORDER: the std DOM map iterates in bucket order, so
//     key-by-position answers are order-of-the-map, not order-of-the-
//     document. No frozen wire contract reads a parsed object by key
//     position; the sorted render sorts, so its bytes are unaffected.

module json_c3;

import std::encoding::json;
import std::collections::object;
import std::collections::sortedmap;

/* The serde_json recursion law as a public number: from_str::<Value> refuses
   any document whose container nesting passes this many levels ("recursion
   limit exceeded"). Measured against serde_json 1.0.151: depth 127 parses,
   depth 128 fails. Callers that reason about the limit (tests, the doc
   above) read it here instead of retyping 127. */
const sz JSON_MAXIMUM_NESTING_DEPTH = 127;

excuse {
    JSON_BODY_REFUSED,     // a parse entry: malformed, past the depth law, or not the root kind the door answers
    JSON_FIELD_NOT_FOUND,  // a getter: absent, null, wrong kind, or blank
    JSON_RENDER_REFUSED,   // a render gate: the document would not survive the writer's stack faithfully
}

/* Parses one JSON document body into the caller's pool. Faults
   JSON_BODY_REFUSED when the body does not parse, passes the depth law, or
   is not one top-level JSON object. The body text itself is never modified. */
fn Object*? parseTheJsonDocument(String bodyText)
{
    Object*? parsedDocument = parseTheJsonTextOfAnyKind(bodyText);
    if (@catch(parsedDocument))
    {
        return JSON_BODY_REFUSED~;
    }
    if (!parsedDocument!!.is_map())
    {
        return JSON_BODY_REFUSED~;
    }
    return parsedDocument;
}

/* Tells whether one text parses as ONE JSON value of ANY kind — object,
   array, or scalar. This is the `serde_json::from_str::<serde_json::Value>`
   gate passthrough fields use; parseTheJsonDocument cannot answer it because
   it insists on an object root. Nesting past 127 levels answers false, the
   serde "recursion limit exceeded" arm. The parse lives on the caller's pool
   and dies with it. */
fn bool checkIfTheTextIsAJsonValue(String jsonText)
{
    return @ok(parseTheJsonTextOfAnyKind(jsonText));
}

/* Parses one JSON text of ANY root kind onto the caller's pool. The single
   funnel of every parse entry in this module: the guards, the depth law, the
   strict flavor pin, the std ceiling pin. */
fn Object*? parseTheJsonTextOfAnyKind(String jsonText)
{
    if (jsonText.len == 0)
    {
        return JSON_BODY_REFUSED~;
    }
    if (!checkIfTheJsonNestingStaysWithinTheSerdeLimit(jsonText))
    {
        return JSON_BODY_REFUSED~;
    }
    /* The std parser's own ceiling (max_depth, default 64) sits UNDER the
       serde recursion law: without this pin a depth-100 document the law
       admits would fault at parse. The std counter faults at depth >=
       max_depth, so 128 admits exactly the 127 levels the law admits — the
       pre-scan above stays the enforcing gate. One same-value constant write
       per parse: benign under concurrency, pinned by the depth tests. */
    json::max_depth = (int)(JSON_MAXIMUM_NESTING_DEPTH + 1);
    Object*? parsedDocument = json::parse(tmem, jsonText, JsonFlavor.JSON);
    if (@catch(parsedDocument))
    {
        return JSON_BODY_REFUSED~;
    }
    return parsedDocument;
}

/* Scans the structural nesting of one JSON text — string literals and their
   escapes skipped — and tells whether it stays within serde_json's recursion
   limit. The scan is exact for every text the std parse accepts: valid JSON
   balances brackets only outside strings, so the two readers can disagree
   only on text both reject. */
fn bool checkIfTheJsonNestingStaysWithinTheSerdeLimit(String text)
{
    sz nestingDepth = 0;
    bool insideString = false;
    bool nextByteIsEscaped = false;
    foreach (singleByte : text)
    {
        if (insideString)
        {
            if (nextByteIsEscaped)
            {
                nextByteIsEscaped = false;
            }
            else if (singleByte == '\\')
            {
                nextByteIsEscaped = true;
            }
            else if (singleByte == '"')
            {
                insideString = false;
            }
            continue;
        }
        if (singleByte == '"')
        {
            insideString = true;
        }
        else if (singleByte == '[' || singleByte == '{')
        {
            nestingDepth += 1;
            if (nestingDepth > JSON_MAXIMUM_NESTING_DEPTH)
            {
                return false;
            }
        }
        else if (singleByte == ']' || singleByte == '}')
        {
            if (nestingDepth == 0)
            {
                return false; // unbalanced: the std parse rejects this text too
            }
            nestingDepth -= 1;
        }
    }
    return true;
}

/* ---- the finds -----------------------------------------------------------
   The std DOM holds one value type, so there is one find per view shape; a
   present-but-null field arrives as the DOM's null object (is_null), an
   absent field as the fault. */

fn Object*? findTheFieldInTheDocument(Object* document, String keyText)
{
    Object*? fieldValue = document.get(keyText);
    if (@catch(fieldValue))
    {
        return JSON_FIELD_NOT_FOUND~;
    }
    return fieldValue;
}

/* ---- the typed getter folds ----------------------------------------------
   One kind-check-and-read fold per kind; the find-and-unwrap half rides
   readTheFieldOfTheObject, the kind question is each fold's own. */

fn Object*? readTheFieldOfTheObject(Object* container, String keyText)
{
    Object*? fieldValue = findTheFieldInTheDocument(container, keyText)!;
    return fieldValue;
}

fn String? readTheTextFromTheObject(Object* container, String keyText)
{
    Object* fieldValue = readTheFieldOfTheObject(container, keyText)!;
    return fieldValue.is_string() ? fieldValue.s : JSON_FIELD_NOT_FOUND~;
}

/* Reads one whole-number field. The std DOM only ever stores int64-range
   integers (the parse reads them through to_long), so the explicit
   int64-range question is satisfied by construction; a fractional or textual
   value reads as not-found, never rounded. */
fn long? readTheWholeNumberFromTheObject(Object* container, String keyText)
{
    Object* fieldValue = readTheFieldOfTheObject(container, keyText)!;
    return fieldValue.is_int() ? (long)fieldValue.i : JSON_FIELD_NOT_FOUND~;
}

fn bool? readTheBooleanFromTheObject(Object* container, String keyText)
{
    Object* fieldValue = readTheFieldOfTheObject(container, keyText)!;
    return fieldValue.is_bool() ? fieldValue.b : JSON_FIELD_NOT_FOUND~;
}

/* Reads one decimal-number field. Any number kind is accepted — a whole
   number like -23 reads as -23.0 — because coordinates and prices may carry
   whole numbers. */
fn double? readTheRealNumberFromTheObject(Object* container, String keyText)
{
    Object* fieldValue = readTheFieldOfTheObject(container, keyText)!;
    if (fieldValue.is_float())
    {
        return fieldValue.f;
    }
    if (fieldValue.is_int())
    {
        return (double)fieldValue.i;
    }
    return JSON_FIELD_NOT_FOUND~;
}

fn Object*? readTheArrayFromTheObject(Object* container, String keyText)
{
    Object* fieldValue = readTheFieldOfTheObject(container, keyText)!;
    return fieldValue.is_array() ? fieldValue : JSON_FIELD_NOT_FOUND~;
}

fn Object*? readTheObjectFromTheObject(Object* container, String keyText)
{
    Object* fieldValue = readTheFieldOfTheObject(container, keyText)!;
    return fieldValue.is_map() ? fieldValue : JSON_FIELD_NOT_FOUND~;
}

/* ---- the public document doors -------------------------------------------
   Found answers the value; every not-found cause faults JSON_FIELD_NOT_FOUND
   (the module does not try to tell them apart). */

fn String? getTheTextFromTheJson(Object* document, String keyText)
{
    return readTheTextFromTheObject(document, keyText);
}

/* The raw presence question: the key is held even when its value is null —
   the typed getters fold the kind check into their fault, so serde's
   "present-but-null is not missing" distinction needs this door. */
fn bool checkIfTheJsonHoldsTheKey(Object* document, String keyText)
{
    return @ok(findTheFieldInTheDocument(document, keyText));
}

fn long? getTheNumberFromTheJson(Object* document, String keyText)
{
    return readTheWholeNumberFromTheObject(document, keyText);
}

fn bool? getTheBooleanFromTheJson(Object* document, String keyText)
{
    return readTheBooleanFromTheObject(document, keyText);
}

fn double? getTheRealNumberFromTheJson(Object* document, String keyText)
{
    return readTheRealNumberFromTheObject(document, keyText);
}

fn Object*? getTheArrayFromTheJson(Object* document, String keyText)
{
    return readTheArrayFromTheObject(document, keyText);
}

fn Object*? getTheObjectFromTheJson(Object* document, String keyText)
{
    return readTheObjectFromTheObject(document, keyText);
}

/* The object-view twins — one level down, same rules. */
fn String? getTheTextFromTheJsonObject(Object* objectValues, String keyText)
{
    return readTheTextFromTheObject(objectValues, keyText);
}

fn long? getTheNumberFromTheJsonObject(Object* objectValues, String keyText)
{
    return readTheWholeNumberFromTheObject(objectValues, keyText);
}

fn bool? getTheBooleanFromTheJsonObject(Object* objectValues, String keyText)
{
    return readTheBooleanFromTheObject(objectValues, keyText);
}

fn double? getTheRealNumberFromTheJsonObject(Object* objectValues, String keyText)
{
    return readTheRealNumberFromTheObject(objectValues, keyText);
}

fn Object*? getTheArrayFromTheJsonObject(Object* objectValues, String keyText)
{
    return readTheArrayFromTheObject(objectValues, keyText);
}

/* ---- the shared empty views ----------------------------------------------
   A caller that wants never-null ergonomics folds one of these in:
   getTheArrayFromTheJson(...) ?? getTheEmptyJsonArray(). Fresh per call:
   pool memory, zero length, dies with the scope. */
fn Object* getTheEmptyJsonArray()
{
    return object::new_array(tmem);
}

fn Object* getTheEmptyJsonObject()
{
    return object::new_obj(tmem);
}

/* Counts the elements of one parsed array; zero for the empty array — and
   zero for a non-array view. */
fn sz getTheValueCountFromTheJsonArray(Object* arrayValues)
{
    if (!arrayValues.is_array())
    {
        return 0;
    }
    return arrayValues.get_len();
}

/* Counts the keys of one parsed object; zero for an absent object. */
fn sz getTheValueCountFromTheJsonObject(Object* objectValues)
{
    if (!objectValues.is_map())
    {
        return 0;
    }
    return objectValues.len();
}

/* ---- the array element doors ---------------------------------------------
   The default-answer shape: out of range or wrong kind reads as empty/
   zero/false, so array walks never fault. */

fn String getTheTextFromTheJsonArray(Object* arrayValues, sz elementIndex)
{
    if (!arrayValues.is_array() || elementIndex >= arrayValues.get_len())
    {
        return "";
    }
    Object* elementValue = arrayValues.get_at(elementIndex);
    return elementValue.is_string() ? elementValue.s : "";
}

fn long getTheNumberFromTheJsonArray(Object* arrayValues, sz elementIndex)
{
    if (!arrayValues.is_array() || elementIndex >= arrayValues.get_len())
    {
        return 0;
    }
    Object* elementValue = arrayValues.get_at(elementIndex);
    return elementValue.is_int() ? (long)elementValue.i : 0;
}

fn bool getTheBooleanFromTheJsonArray(Object* arrayValues, sz elementIndex)
{
    if (!arrayValues.is_array() || elementIndex >= arrayValues.get_len())
    {
        return false;
    }
    Object* elementValue = arrayValues.get_at(elementIndex);
    return elementValue.is_bool() ? elementValue.b : false;
}

/* Reads one nested array element of a parsed array; the empty array when out
   of range or not an array. */
fn Object* getTheArrayFromTheJsonArray(Object* arrayValues, sz elementIndex)
{
    if (!arrayValues.is_array() || elementIndex >= arrayValues.get_len())
    {
        return getTheEmptyJsonArray();
    }
    Object* elementValue = arrayValues.get_at(elementIndex);
    return elementValue.is_array() ? elementValue : getTheEmptyJsonArray();
}

/* Reads one object element of a parsed array; faults when the index is out
   of range or the element is not an object. */
fn Object*? getTheObjectFromTheJsonArray(Object* arrayValues, sz elementIndex)
{
    if (!arrayValues.is_array() || elementIndex >= arrayValues.get_len())
    {
        return JSON_FIELD_NOT_FOUND~;
    }
    Object* elementValue = arrayValues.get_at(elementIndex);
    if (!elementValue.is_map())
    {
        return JSON_FIELD_NOT_FOUND~;
    }
    return elementValue;
}

/* Reads one key name of a parsed object by position; empty text when out of
   range. The std DOM map iterates in bucket order — position means walk
   order here, not document order (see the header's key-order note). */
fn String getTheKeyNameFromTheJsonObject(Object* objectValues, sz keyElementIndex)
{
    if (!objectValues.is_map())
    {
        return "";
    }
    String keyNameText = "";
    bool foundTheKey = false;
    sz walkedIndex = 0;
    objectValues.@each_entry(; String keyText, Object* memberValue)
    {
        if (!foundTheKey && walkedIndex == keyElementIndex)
        {
            keyNameText = keyText;
            foundTheKey = true;
        }
        walkedIndex += 1;
    };
    return keyNameText;
}

/* ---- the width contract ---------------------------------------------------
   The one width-cap body behind the two public width getters: trims, refuses
   blank, cuts at the caller's CHARACTER width on a UTF-8 boundary, so a
   multi-byte character is never split and an oversized field never travels
   at full length. A field already inside the width reads as itself (the
   byte-length fast path: bytes <= characters, so a byte count within the
   character budget can never need a cut). A caller must NOT grow its own
   trim/clip twin. */
fn String? cutTheTextWithinWidth(String valueText, long maximumCharacters)
{
    String trimmedText = valueText.trim();
    if (trimmedText.len == 0)
    {
        return JSON_FIELD_NOT_FOUND~;
    }
    if ((long)trimmedText.len <= maximumCharacters)
    {
        return trimmedText;
    }
    StringIterator textIterator = trimmedText.iterator();
    long seenCharacterCount = 0;
    while (seenCharacterCount < maximumCharacters && textIterator.has_next())
    {
        Char32? consumedCharacter = textIterator.next();
        if (@catch(consumedCharacter))
        {
            return JSON_FIELD_NOT_FOUND~;
        }
        seenCharacterCount += 1;
    }
    return trimmedText[:textIterator.current];
}

fn String? getTheTextWithinWidthFromTheJson(Object* document, String keyText, long maximumCharacters)
{
    Object* fieldValue = readTheFieldOfTheObject(document, keyText)!;
    return fieldValue.is_string() ? cutTheTextWithinWidth(fieldValue.s, maximumCharacters) : JSON_FIELD_NOT_FOUND~;
}

fn String? getTheTextWithinWidthFromTheJsonObject(Object* objectValues, String keyText, long maximumCharacters)
{
    return getTheTextWithinWidthFromTheJson(objectValues, keyText, maximumCharacters);
}

/* ---- the render gates -----------------------------------------------------
   Passthrough callers hold JSON text (from a stored column, a cache, a
   third party) that must reach their own output the way serde_json prints
   the same Value: compact separators, shortest-double number text — and,
   for the sorted door, every object's keys sorted bytewise (the Value map is
   a BTreeMap). The stored text itself (spaces, original key order) is NOT
   what comes back. The render rides the JsonWriter of this module: strings
   through the serde-exact escape table, whole numbers as exact digits,
   doubles through formatTheRealNumberAsResponseText (the DOUBLE TEXT LAW's
   stdlib spelling — see the writer header; "null" for non-finite), floats
   appended through the raw-JSON door so the stdlib text ("1e+20" included)
   travels verbatim as a number. containerNestingDepth counts the container
   the value sits in (the root value's container is level 1); the render
   faults the moment it would not be faithful — a container deeper than the
   writer's stack. */

fn void? renderTheJsonValueToTheJsonWriter(JsonWriter* writer, String keyText, Object* jsonValue, sz containerNestingDepth, bool sortObjectKeys)
{
    /* A scalar at the ROOT of a render sits outside any container: the
       public value doors refuse naked values by contract (a caller bug there
       is invalid JSON), but a render owns its root — serde_json prints the
       scalar Value 42 as 42, and a raw render answers the same. */
    bool isRootScalar = writer.nestingDepth == 0 && !jsonValue.is_array() && !jsonValue.is_map();
    if (isRootScalar)
    {
        writeTheScalarTokensToTheJsonWriter(writer, jsonValue)!;
        return;
    }
    if (jsonValue.is_null())
    {
        writer.writeNullToTheJsonObject(keyText);
        return;
    }
    if (jsonValue.is_bool())
    {
        writer.writeBooleanToTheJsonObject(keyText, jsonValue.b);
        return;
    }
    if (jsonValue.is_string())
    {
        writer.writeTextToTheJsonObject(keyText, jsonValue.s);
        return;
    }
    if (jsonValue.is_int())
    {
        writer.writeNumberToTheJsonObject(keyText, (long)jsonValue.i);
        return;
    }
    if (jsonValue.is_float())
    {
        /* The stdlib number text verbatim as a number: the raw-JSON door owns
           the emit so the DOUBLE TEXT LAW spellings ("1", "1e+20", "null")
           cannot be mangled by the price-grammar gate. */
        writer.writeRawJsonWithKeyToTheJsonObject(keyText, formatTheRealNumberAsResponseText(jsonValue.f));
        return;
    }
    if (containerNestingDepth > JSON_MAXIMUM_WRITER_NESTING_DEPTH)
    {
        return JSON_RENDER_REFUSED~; // the writer's stack is full: the render would be shallow
    }
    if (jsonValue.is_array())
    {
        writer.startTheJsonArrayWithKey(keyText);
        sz elementCount = jsonValue.get_len();
        for (sz elementIndex = 0; elementIndex < elementCount; elementIndex += 1)
        {
            renderTheJsonValueToTheJsonWriter(writer, "", jsonValue.get_at(elementIndex), containerNestingDepth + 1, sortObjectKeys)!;
        }
        writer.endTheJsonArray();
        return;
    }
    if (jsonValue.is_map())
    {
        writer.startTheJsonObjectWithKey(keyText);
        if (sortObjectKeys)
        {
            /* The Rust BTreeMap order: the SortedMap skip list iterates in
               its built-in bytewise key order, exactly the order serde_json's
               Value map serializes in (verified: aa before zz on mixed keys).
               The std DOM map holds unique keys already (last-wins at parse),
               so the sorted mirror cannot fold anything the document did not
               hold. */
            SortedMap{String, Object*} sortedMembers;
            sortedMembers.tinit();
            jsonValue.@each_entry(; String memberKeyText, Object* memberValue)
            {
                sortedMembers.set(memberKeyText, memberValue);
            };
            foreach (sortedEntry : sortedMembers.iter())
            {
                renderTheJsonValueToTheJsonWriter(writer, sortedEntry.key, sortedEntry.value, containerNestingDepth + 1, sortObjectKeys)!;
            }
        }
        else
        {
            jsonValue.@each_entry(; String memberKeyText, Object* memberValue)
            {
                renderTheJsonValueToTheJsonWriter(writer, memberKeyText, memberValue, containerNestingDepth + 1, sortObjectKeys)!;
            };
        }
        writer.endTheJsonObject();
        return;
    }
    return JSON_RENDER_REFUSED~; // an unhandled DOM kind: never render a value the output cannot carry
}

/* The one scalar-token emitter behind the render: the five scalar kinds as
   compact JSON tokens, no comma/key prefix — the caller owns the prefix (the
   public value doors add it under their open-guard; the root of a render
   carries none). Strings ride the writer's serde-exact escape table; floats
   answer the DOUBLE TEXT LAW stdlib text ("null" included for non-finite).
   Faults on a non-scalar: the container arms belong to the renderer. */
fn void? writeTheScalarTokensToTheJsonWriter(JsonWriter* writer, Object* jsonValue)
{
    if (jsonValue.is_null())
    {
        writer.targetBuffer.append("null");
        return;
    }
    if (jsonValue.is_bool())
    {
        writer.targetBuffer.append(jsonValue.b ? "true" : "false");
        return;
    }
    if (jsonValue.is_string())
    {
        writer.targetBuffer.append("\"");
        writer.appendTheEscapedJsonText(jsonValue.s);
        writer.targetBuffer.append("\"");
        return;
    }
    if (jsonValue.is_int())
    {
        writer.targetBuffer.appendf("%d", (long)jsonValue.i);
        return;
    }
    if (jsonValue.is_float())
    {
        writer.targetBuffer.append(formatTheRealNumberAsResponseText(jsonValue.f));
        return;
    }
    return JSON_RENDER_REFUSED~;
}

/* Parses one JSON text of ANY kind and renders it the way serde_json prints
   the same Value: compact separators, every object's keys sorted bytewise,
   serde-exact string escaping, the stdlib shortest-double number text. This
   is the stored-JSON round trip passthrough fields put on their output. A
   text whose nesting passes 127 levels, that does not parse, or that renders
   deeper than the writer's stack faults — the serde from_str::<Value>
   failure every caller's null arm carries. */
fn String? getTheSortedCompactJsonText(String jsonText)
{
    Object*? parsedDocument = parseTheJsonTextOfAnyKind(jsonText);
    if (@catch(parsedDocument))
    {
        return JSON_BODY_REFUSED~;
    }
    JsonWriter writer = createTheJsonWriter();
    renderTheJsonValueToTheJsonWriter(&writer, "", parsedDocument!!, 1, true)!;
    return writer.getTheJsonText();
}

/* ---- the raw JSON doors ---------------------------------------------------
   Reads one field of ANY JSON kind and hands back its JSON text — the raw
   `serde_json::Value` a write-side caller binds. The
   Option<serde_json::Value> rule: an explicit JSON null deserializes to
   None, so a null (or absent) field reads as not-found and the caller skips
   its write instead of storing a literal null. A present field
   re-serializes compactly in DOCUMENT order (only the sorted door sorts). */

fn String? getTheRawJsonTextFromTheJson(Object* document, String keyText)
{
    Object* fieldValue = readTheFieldOfTheObject(document, keyText)!;
    /* The Option<serde_json::Value> rule: an explicit null deserializes to
       None, so the field reads as not-found and the caller skips its write. */
    if (fieldValue.is_null())
    {
        return JSON_FIELD_NOT_FOUND~;
    }
    JsonWriter writer = createTheJsonWriter();
    renderTheJsonValueToTheJsonWriter(&writer, "", fieldValue, 1, false)!;
    return writer.getTheJsonText();
}

fn String? getTheRawJsonTextFromTheJsonObject(Object* objectValues, String keyText)
{
    return getTheRawJsonTextFromTheJson(objectValues, keyText);
}

/* Reads one OBJECT field as its JSON text with two named keys removed — a
   redaction helper. Faults when the field is absent, null, or not an object.
   Members keep document order; an empty removal key never matches (the
   nil-guard). */
fn String? getTheRawJsonTextWithoutKeysFromTheJsonObject(Object* objectValues, String keyText, String firstRemovedKeyText, String secondRemovedKeyText)
{
    Object*? found = findTheFieldInTheDocument(objectValues, keyText);
    if (@catch(found))
    {
        return JSON_FIELD_NOT_FOUND~;
    }
    Object* fieldValue = found!!;
    if (!fieldValue.is_map())
    {
        return JSON_FIELD_NOT_FOUND~;
    }
    JsonWriter writer = createTheJsonWriter();
    writer.startTheJsonObject();
    fieldValue.@each_entry(; String memberKeyText, Object* memberValue)
    {
        bool removeTheMember = (firstRemovedKeyText.len > 0 && memberKeyText == firstRemovedKeyText)
            || (secondRemovedKeyText.len > 0 && memberKeyText == secondRemovedKeyText);
        if (!removeTheMember)
        {
            renderTheJsonValueToTheJsonWriter(&writer, memberKeyText, memberValue, 2, false)!;
        }
    };
    writer.endTheJsonObject();
    return writer.getTheJsonText();
}
