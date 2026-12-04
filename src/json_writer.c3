// json_writer — the ONE place in this library that emits JSON.
//
// The writer appends compact JSON text (no spaces, exactly like
// serde_json::to_string) into its own DString. The caller reads the finished
// text through getTheJsonText and lets the enclosing @pool (or scope)
// release it — there is no dispose spelling: the builder's memory dies in
// one bulk release with the scope that created it.
//
// FROZEN CONTRACT. String escaping is BYTE-EXACT with serde_json's default
// formatter so documents stay wire-compatible with serde_json producers and
// consumers: the quote and the backslash are escaped, \b \t \n \f \r use
// their short forms, every other control character below 0x20 becomes \u00xx
// with lowercase hex digits, and all other bytes — UTF-8 multibyte sequences
// and DEL included — pass through untouched. This table IS the wire law; do
// not "improve" it.
//
// PRESENCE DOORS. c3c 0.8.6 rejects optional parameters, so presence travels
// as has-flag pairs — the same has-flag shape numbers and booleans need
// anyway (a number has no nil spelling) — and has-flags are the house
// spelling for presence in this library:
//   - writeTextIfPresentToTheJsonObject: skip the field entirely when
//     hasValue is false (serde skip_serializing_if = "Option::is_none");
//   - writeTheTextOrNullToTheJsonObject: an explicit null field when absent,
//     the serde Option that STAYS on the document;
//   - writeTheNumberOrNullToTheJsonObject / writeTheBooleanOrNullToTheJsonObject:
//     has-flag doors, unchanged.
//
// DOUBLE TEXT LAW. formatTheRealNumberAsResponseText is the ONE deliberate
// divergence from serde_json: hand-written shortest-round-trip float
// formatting is out of scope here, so the door answers the double through
// the ONE stdlib spelling — string::tformat "%.17g", measured
// shortest-round-trip digits — and pins whatever it produces. Divergences
// from serde_json's ryu output, all deliberate:
//   - whole numbers print without the ".0" (1.0 -> "1", 0.0 -> "0",
//     -0.0 -> "-0"; serde_json prints "1.0", "0.0", "-0.0");
//   - magnitudes past ~1e15 print in exponent text ("1e+20"; serde_json
//     prints "1e20");
//   - non-finite values still answer "null" exactly like serde_json.
// Prices and coordinates live far inside the decimal range; tests pin the
// exact outputs.

module json_c3;

import std::math;

// The deepest container nesting the writer carries. Both files of this
// module share it: the reader's render gate reads THIS number directly —
// one constant, one ceiling, no mirrored copy to drift.
const sz JSON_MAXIMUM_WRITER_NESTING_DEPTH = 32;

/* Byte-exact with serde_json's escape table: the five short escapes and one
   \u00xx escape with lowercase hex digits for every other control character
   below 0x20. The quote (0x22) and the backslash (0x5C) are the two remaining
   escapes and are handled in the write loop; every byte above 0x1F that is
   not one of those two passes through untouched, spaces included. */
const String[32] JSON_ESCAPE_TEXTS = {
    "\\u0000", "\\u0001", "\\u0002", "\\u0003", "\\u0004", "\\u0005", "\\u0006", "\\u0007", "\\b", "\\t", "\\n", "\\u000b", "\\f", "\\r", "\\u000e", "\\u000f", "\\u0010", "\\u0011", "\\u0012", "\\u0013", "\\u0014", "\\u0015", "\\u0016", "\\u0017", "\\u0018", "\\u0019", "\\u001a", "\\u001b", "\\u001c", "\\u001d", "\\u001e", "\\u001f",
};

/* One writer that appends JSON text into one string builder. The nesting
   stacks carry which kind of container sits at each level and whether it
   already holds a value (the comma law). */
struct JsonWriter
{
    DString targetBuffer;
    bool[32] isObjectNesting;
    bool[32] needsCommaNesting;
    sz nestingDepth;
}

/* Starts one writer over a fresh string builder. */
fn JsonWriter createTheJsonWriter()
{
    JsonWriter writer = { .targetBuffer = dstring::temp() };
    return writer;
}

/* Reads the JSON text written so far. The bytes live in the writer's builder
   and stay valid until the enclosing @pool (or scope) releases them. */
fn String JsonWriter.getTheJsonText(&self)
{
    return self.targetBuffer.str_view();
}

/* Flushes one plain (escape-free) run in a single bulk append; an empty run
   appends nothing. The one home of the run flush the escape loop calls before
   each escape byte and once more at the end — the common case is almost all
   plain bytes, so the bulk append keeps buffer round-trips low with
   byte-identical output. Slices ride the unambiguous length form. */
fn void JsonWriter.flushThePlainJsonRun(&self, String jsonValueText, sz runStartIndex, sz runEndIndexExclusive)
{
    if (runEndIndexExclusive > runStartIndex)
    {
        self.targetBuffer.append(jsonValueText[runStartIndex:runEndIndexExclusive - runStartIndex]);
    }
}

/* Appends the value text with serde_json-exact escaping: only the quote, the
   backslash, and the control characters below 0x20 change; every other byte,
   UTF-8 multibyte sequences included, passes through untouched. */
fn void JsonWriter.appendTheEscapedJsonText(&self, String jsonValueText)
{
    sz runStartIndex = 0;
    sz byteIndex = 0;
    foreach (singleByte : jsonValueText)
    {
        if (singleByte != '"' && singleByte != '\\' && singleByte >= 0x20)
        {
            byteIndex += 1;
            continue;
        }
        self.flushThePlainJsonRun(jsonValueText, runStartIndex, byteIndex);
        switch (singleByte)
        {
            case '"':
                self.targetBuffer.append("\\\"");
            case '\\':
                self.targetBuffer.append("\\\\");
            default:
                self.targetBuffer.append(JSON_ESCAPE_TEXTS[singleByte]);
        }
        byteIndex += 1;
        runStartIndex = byteIndex;
    }
    self.flushThePlainJsonRun(jsonValueText, runStartIndex, byteIndex);
}

/* Writes one comma when the current container already holds a value. */
fn void JsonWriter.writeTheCommaBeforeTheNextValue(&self)
{
    if (self.nestingDepth > 0 && self.needsCommaNesting[self.nestingDepth - 1])
    {
        self.targetBuffer.append(",");
    }
}

/* Writes one `"key":` prefix when the current container is an object; keys
   are meaningless inside an array and are ignored there. An empty key writes
   nothing — the nil-key arm. */
fn void JsonWriter.writeTheFieldKey(&self, String keyText)
{
    if (self.nestingDepth == 0 || !self.isObjectNesting[self.nestingDepth - 1] || keyText.len == 0)
    {
        return;
    }
    self.targetBuffer.append("\"");
    self.appendTheEscapedJsonText(keyText);
    self.targetBuffer.append("\":");
}

/* Remembers that the current container now holds one value, so the next one
   gets a comma in front of it. */
fn void JsonWriter.markTheValueAsWritten(&self)
{
    if (self.nestingDepth > 0)
    {
        self.needsCommaNesting[self.nestingDepth - 1] = true;
    }
}

/* The shared front half of every value writer: comma, key, remember. */
fn void JsonWriter.writeTheValuePrefix(&self, String keyText)
{
    self.writeTheCommaBeforeTheNextValue();
    self.writeTheFieldKey(keyText);
    self.markTheValueAsWritten();
}

/* Opens one container: comma and key in the parent, remember the value in
   the parent, then push the new nesting level and write the opening token.
   A writer already at the stack ceiling accepts no further container — the
   same silent stop the writer always had; the reader's render gate refuses
   depth before it can ever matter for parsed documents. */
fn void JsonWriter.startTheJsonContainer(&self, String keyText, bool isObject)
{
    if (self.nestingDepth >= JSON_MAXIMUM_WRITER_NESTING_DEPTH)
    {
        return;
    }
    self.writeTheValuePrefix(keyText);
    self.isObjectNesting[self.nestingDepth] = isObject;
    self.needsCommaNesting[self.nestingDepth] = false;
    self.nestingDepth += 1;
    self.targetBuffer.append(isObject ? "{" : "[");
}

/* Closes one container. The nesting kinds must match; a mismatch is a caller
   bug and fails loudly. */
fn void JsonWriter.endTheJsonContainer(&self, bool isObject, String closingText)
{
    if (self.nestingDepth == 0)
    {
        return;
    }
    assert(self.isObjectNesting[self.nestingDepth - 1] == isObject, "the nesting kinds must match: close the container you opened");
    self.nestingDepth -= 1;
    self.targetBuffer.append(closingText);
}

/* Opens one JSON object at the top level or as one element of an array. */
fn void JsonWriter.startTheJsonObject(&self)
{
    self.startTheJsonContainer("", true);
}

/* Opens one JSON object as the value of one field. Inside an object the key
   is written ("result":{...}); inside an array the key is ignored. */
fn void JsonWriter.startTheJsonObjectWithKey(&self, String keyText)
{
    self.startTheJsonContainer(keyText, true);
}

/* Writes only the quoted field name and its colon — for the caller whose
   value comes from a nested writer that opens its own container. The parent
   must NOT emit another comma before that container's opening token, so the
   pending-comma flag clears. */
fn void JsonWriter.writeTheFieldNameToTheJsonObject(&self, String keyText)
{
    self.writeTheCommaBeforeTheNextValue();
    self.writeTheFieldKey(keyText);
    if (self.nestingDepth > 0)
    {
        self.needsCommaNesting[self.nestingDepth - 1] = false;
    }
}

/* Closes the most recently opened JSON object. */
fn void JsonWriter.endTheJsonObject(&self)
{
    self.endTheJsonContainer(true, "}");
}

/* Opens one JSON array at the top level or as one element of an array. */
fn void JsonWriter.startTheJsonArray(&self)
{
    self.startTheJsonContainer("", false);
}

/* Opens one JSON array as the value of one field. Inside an object the key
   is written ("photos":[...]); inside an array the key is ignored. */
fn void JsonWriter.startTheJsonArrayWithKey(&self, String keyText)
{
    self.startTheJsonContainer(keyText, false);
}

/* Closes the most recently opened JSON array. */
fn void JsonWriter.endTheJsonArray(&self)
{
    self.endTheJsonContainer(false, "]");
}

/* The one open-guard of every value writer: a writer outside any container
   accepts no value (a naked value is a caller bug and writes nothing instead
   of emitting invalid JSON); an open one takes its comma-and-key prefix and
   the writer proceeds. */
fn bool JsonWriter.checkIfTheWriterAcceptsTheValue(&self, String keyText)
{
    if (self.nestingDepth == 0)
    {
        return false;
    }
    self.writeTheValuePrefix(keyText);
    return true;
}

/* Writes one text field with serde_json-exact escaping. Inside an array the
   key is ignored and only the quoted value is written. */
fn void JsonWriter.writeTextToTheJsonObject(&self, String keyText, String fieldValueText)
{
    if (!self.checkIfTheWriterAcceptsTheValue(keyText))
    {
        return;
    }
    self.targetBuffer.append("\"");
    self.appendTheEscapedJsonText(fieldValueText);
    self.targetBuffer.append("\"");
}

/* Writes one text field, or nothing at all when the caller has no value —
   the answer to serde's skip_serializing_if = "Option::is_none". Presence
   travels through hasValue (c3c rejects optional parameters). */
fn void JsonWriter.writeTextIfPresentToTheJsonObject(&self, String keyText, bool hasValue, String fieldValueText)
{
    if (!hasValue)
    {
        return;
    }
    self.writeTextToTheJsonObject(keyText, fieldValueText);
}

/* Writes one text field, or an explicit JSON null field when the caller has
   no value — the serde Option that STAYS on the document, unlike the
   skip-field twin above, which writes nothing. */
fn void JsonWriter.writeTheTextOrNullToTheJsonObject(&self, String keyText, bool hasValue, String fieldValueText)
{
    if (!hasValue)
    {
        self.writeNullToTheJsonObject(keyText);
        return;
    }
    self.writeTextToTheJsonObject(keyText, fieldValueText);
}

/* Writes one whole-number field. The digits come from the int64 value, never
   from floating-point math. */
fn void JsonWriter.writeNumberToTheJsonObject(&self, String keyText, long fieldValueNumber)
{
    if (!self.checkIfTheWriterAcceptsTheValue(keyText))
    {
        return;
    }
    self.targetBuffer.appendf("%d", fieldValueNumber);
}

/* Writes one whole-number field, or an explicit JSON null field when the
   caller has no value — a number cannot spell absence itself, so the
   presence travels through hasValue. */
fn void JsonWriter.writeTheNumberOrNullToTheJsonObject(&self, String keyText, bool hasValue, long fieldValueNumber)
{
    if (!hasValue)
    {
        self.writeNullToTheJsonObject(keyText);
        return;
    }
    self.writeNumberToTheJsonObject(keyText, fieldValueNumber);
}

/* Writes one true/false field. */
fn void JsonWriter.writeBooleanToTheJsonObject(&self, String keyText, bool fieldValueFlag)
{
    if (!self.checkIfTheWriterAcceptsTheValue(keyText))
    {
        return;
    }
    self.targetBuffer.append(fieldValueFlag ? "true" : "false");
}

/* Writes one true/false field, or an explicit JSON null field when the
   caller has no value — false is a VALUE, so only hasValue can tell an
   absent field from a stored false. */
fn void JsonWriter.writeTheBooleanOrNullToTheJsonObject(&self, String keyText, bool hasValue, bool fieldValueFlag)
{
    if (!hasValue)
    {
        self.writeNullToTheJsonObject(keyText);
        return;
    }
    self.writeBooleanToTheJsonObject(keyText, fieldValueFlag);
}

/* Writes one null field (serde Option::None that stays on the document). */
fn void JsonWriter.writeNullToTheJsonObject(&self, String keyText)
{
    if (!self.checkIfTheWriterAcceptsTheValue(keyText))
    {
        return;
    }
    self.targetBuffer.append("null");
}

/* Reports whether the text is one plain decimal number: an optional minus
   sign, digits, and at most one decimal point followed by digits. Numbers
   arrive here pre-formatted and must reach the output untouched — no float
   math, no exponent, no trailing dot, no surrounding space. */
fn bool checkIfTheTextIsARawNumber(String numberText)
{
    sz cursorIndex = 0;
    if (numberText.starts_with("-"))
    {
        cursorIndex = 1;
    }
    sz wholePartStartIndex = cursorIndex;
    while (cursorIndex < numberText.len && numberText[cursorIndex].is_digit())
    {
        cursorIndex += 1;
    }
    if (cursorIndex == wholePartStartIndex)
    {
        return false; // no whole digits: "", "-", "-abc"
    }
    if (cursorIndex == numberText.len)
    {
        return true; // pure digits with an optional sign: "42", "-3"
    }
    if (numberText[cursorIndex] != '.')
    {
        return false; // "1e5", "1 2", "0x1F"
    }
    cursorIndex += 1;
    sz fractionStartIndex = cursorIndex;
    while (cursorIndex < numberText.len && numberText[cursorIndex].is_digit())
    {
        cursorIndex += 1;
    }
    return cursorIndex == numberText.len && cursorIndex > fractionStartIndex; // "1000.0" yes; "12." no
}

/* Writes one pre-formatted decimal number text verbatim, without any
   floating-point math, so "1000.0" and "12.5" reach the output exactly as
   the caller printed them. Anything outside the plain-decimal grammar writes
   nothing. */
fn void JsonWriter.writeRawNumberToTheJsonObject(&self, String keyText, String numberText)
{
    /* The grammar gate reads and writes nothing, so answering it before the
       delegation keeps the output byte-identical: a plain decimal number IS
       raw JSON, and the raw-JSON door below owns the emit. */
    if (!checkIfTheTextIsARawNumber(numberText))
    {
        return;
    }
    self.writeRawJsonWithKeyToTheJsonObject(keyText, numberText);
}

/* Writes one field whose value is an already-serialized JSON fragment (a
   pre-rendered sub-document, say), verbatim and unescaped. An empty fragment
   writes nothing — the nil-fragment arm. */
fn void JsonWriter.writeRawJsonWithKeyToTheJsonObject(&self, String keyText, String jsonText)
{
    if (jsonText.len == 0)
    {
        return;
    }
    if (!self.checkIfTheWriterAcceptsTheValue(keyText))
    {
        return;
    }
    self.targetBuffer.append(jsonText);
}

/* Writes one whole-number array under one key: the numbers comma-separated
   between the brackets — the shape of every number-list field; an empty
   slice writes []. The count travels in the slice length. */
fn void JsonWriter.writeNumbersToTheJsonArrayWithKey(&self, String keyText, long[] numberValues)
{
    self.startTheJsonArrayWithKey(keyText);
    foreach (numberValue : numberValues)
    {
        self.writeNumberToTheJsonObject("", numberValue);
    }
    self.endTheJsonArray();
}

/* The f64-to-wire-text home of this module — see the DOUBLE TEXT LAW note
   in the file header for the deliberate divergences from serde_json's ryu
   output. One stdlib door, no hand-written shortest-round-trip ladder;
   non-finite answers "null" exactly like serde_json. */
fn String formatTheRealNumberAsResponseText(double realNumberValue)
{
    if (!math::is_finite(realNumberValue))
    {
        return "null";
    }
    return string::tformat("%.17g", realNumberValue);
}
