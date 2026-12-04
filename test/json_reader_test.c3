// json_reader_test.c3 — the merged suite over json_reader.c3.
//
// Every test runs inside @pool and the pool bulk-release is the leak gate by
// construction; the everything-dies-with-the-scope case keeps its @pool shape
// for parity with the rest of the suite.
//
// Deliberate behaviors pinned HERE (documented in the reader header):
//   - a whole number past int64 refuses the WHOLE BODY at parse (the std
//     parse's to_long overflow) — fail-closed earlier;
//   - an embedded \u0000 travels in place (C3 fat-pointer strings), so the
//     round trip is faithful;
//   - duplicate keys are LAST-WIN (std DOM map overwrite; a caller that
//     needs a duplicate refusal owns it above this module);
//   - the C's nil-document getter arms are unrepresentable under C3 typed
//     pointers (a null document cannot even be passed) — the strongest
//     version of that guard;
//   - the parse has no fixed memory ceiling of its own: the std DOM
//     allocates on the caller's pool, and the resource bound belongs to the
//     caller's transport layer.

module json_c3;

import std::io;
import std::collections::object;

// A typical flat payload shape a caller actually reads.
const String THE_REGISTER_PAYLOAD_TEXT = "{\"firstName\":\"Ana\",\"emailAddress\":\"a@b.c\",\"password\":\"x\"}";

// Parses one text body, failing the test when the body should have parsed.
// C3's assert message must be a compile-time literal, so the offending body
// prints through io before the unreachable.
fn Object* parseOrStop(String text)
{
    Object*? parsedDocument = parseTheJsonDocument(text);
    if (@catch(parsedDocument))
    {
        io::printn(text);
        unreachable("the body should have parsed");
    }
    return parsedDocument!!;
}

// Fails the test when the body should have been refused.
fn void assertTheBodyRefuses(String text)
{
    Object*? parsedDocument = parseTheJsonDocument(text);
    if (@ok(parsedDocument))
    {
        io::printn(text);
        unreachable("the body should have been refused");
    }
}

// ---- parsing ----------------------------------------------------------------

fn void pinsTheRegisterPayloadParse() @test
{
    @pool()
    {
        Object* parsedDocument = parseOrStop(THE_REGISTER_PAYLOAD_TEXT);
        String? firstNameText = getTheTextFromTheJson(parsedDocument, "firstName");
        assert(@ok(firstNameText) && firstNameText!! == "Ana", "the firstName reads");
        String? emailAddressText = getTheTextFromTheJson(parsedDocument, "emailAddress");
        assert(@ok(emailAddressText) && emailAddressText!! == "a@b.c", "the emailAddress reads");
        String? passwordText = getTheTextFromTheJson(parsedDocument, "password");
        assert(@ok(passwordText) && passwordText!! == "x", "the password reads");
    };
}

fn void pinsANonObjectTopLevelRejection() @test
{
    @pool()
    {
        // The object-root door refuses every other shape; the any-kind door
        // accepts them all — the asymmetry passthrough fields depend on.
        String[5] nonObjectRoots = { "[1,2,3]", "\"hello\"", "42", "true", "null" };
        foreach (rootText : nonObjectRoots)
        {
            assertTheBodyRefuses(rootText);
            assert(checkIfTheTextIsAJsonValue(rootText), "the any-kind door accepts every non-object root");
        }
        assert(checkIfTheTextIsAJsonValue("{\"a\":1}"), "a root object is an any-kind value");
        assert(checkIfTheTextIsAJsonValue("[]"), "a root array is an any-kind value");
    };
}

fn void pinsTrailingGarbageRejection() @test
{
    @pool()
    {
        assertTheBodyRefuses("{\"a\":1} garbage");
        assertTheBodyRefuses("{\"a\":1}{\"b\":2}");

        // Trailing whitespace is not garbage: serde_json::from_str accepts it,
        // and so must the parser.
        Object* parsedDocument = parseOrStop("{\"a\":1} ");
        long? numberValue = getTheNumberFromTheJson(parsedDocument, "a");
        assert(@ok(numberValue) && numberValue!! == 1, "the field behind trailing whitespace reads");
    };
}

fn void pinsMalformedAndEmptyBodyRejections() @test
{
    @pool()
    {
        assertTheBodyRefuses("{not json");
        assertTheBodyRefuses("{\"a\":}");
        assertTheBodyRefuses("{");
        assertTheBodyRefuses("{\"a\":");
        assertTheBodyRefuses("{\"a\":1,}");
        assertTheBodyRefuses("{\"a\":1} // hi");
        assertTheBodyRefuses("[1,]");
        assertTheBodyRefuses("");
    };
}

// ---- the text getter ----------------------------------------------------------

fn void pinsTheTextGetterFoundSemantics() @test
{
    @pool()
    {
        Object* parsedDocument = parseOrStop("{\"name\":\"Ana\",\"nothing\":null,\"count\":3,\"tags\":[],\"child\":{}}");

        String? nameText = getTheTextFromTheJson(parsedDocument, "name");
        assert(@ok(nameText) && nameText!! == "Ana", "the text reads");

        // Absent, null, and not-a-text all fault — the unwrap-or-default
        // contract, the C3 spelling of (empty, wasFound false).
        assert(@catch(getTheTextFromTheJson(parsedDocument, "absent")), "the absent field is not found");
        assert(@catch(getTheTextFromTheJson(parsedDocument, "nothing")), "the null field is not found");
        assert(@catch(getTheTextFromTheJson(parsedDocument, "count")), "a number is not a text");
        assert(@catch(getTheTextFromTheJson(parsedDocument, "tags")), "an array is not a text");
        assert(@catch(getTheTextFromTheJson(parsedDocument, "child")), "an object is not a text");
    };
}

// The empty-string case deserves its own pin: present-and-empty is never
// folded into the absent arm — callers gate on it for required-field checks.
fn void pinsTheEmptyTextIsFoundAndEmpty() @test
{
    @pool()
    {
        Object* parsedDocument = parseOrStop("{\"a\":\"\",\"b\":null,\"c\":1}");
        String? emptyText = getTheTextFromTheJson(parsedDocument, "a");
        assert(@ok(emptyText) && emptyText!!.len == 0, "the empty text is present and empty");
        assert(@catch(getTheTextFromTheJson(parsedDocument, "b")), "an explicit null is the absent arm");
        assert(@catch(getTheTextFromTheJson(parsedDocument, "c")), "a number is not a text");
    };
}

// ---- the number and boolean getters ---------------------------------------------

fn void pinsTheNumberGetterFoundSemantics() @test
{
    @pool()
    {
        Object* parsedDocument = parseOrStop("{\"count\":3,\"negative\":-12,\"zero\":0,\"real\":1.5,\"asText\":\"5\"}");

        long? countNumber = getTheNumberFromTheJson(parsedDocument, "count");
        assert(@ok(countNumber) && countNumber!! == 3, "the count reads");
        long? negativeNumber = getTheNumberFromTheJson(parsedDocument, "negative");
        assert(@ok(negativeNumber) && negativeNumber!! == -12, "the negative reads");
        long? zeroNumber = getTheNumberFromTheJson(parsedDocument, "zero");
        assert(@ok(zeroNumber) && zeroNumber!! == 0, "zero is a found VALUE, never the absent arm");

        // A whole number is the contract: a real number and a text holding
        // digits read as not-found — never rounded, never parsed out of text.
        assert(@catch(getTheNumberFromTheJson(parsedDocument, "real")), "a real number is not a whole number");
        assert(@catch(getTheNumberFromTheJson(parsedDocument, "asText")), "a text is not a whole number");
        assert(@catch(getTheNumberFromTheJson(parsedDocument, "absent")), "the absent field is not found");
    };
}

// The getter contract is int64: ids and counts travel as int64, so the full
// range must survive the getter.
fn void pinsTheNumberGetterCarriesTheFullInt64Range() @test
{
    @pool()
    {
        Object* parsedDocument = parseOrStop("{\"biggest\":9223372036854775807,\"smallest\":-9223372036854775808,"
            "\"wide\":1234567890123}");
        long? biggestNumber = getTheNumberFromTheJson(parsedDocument, "biggest");
        assert(@ok(biggestNumber) && biggestNumber!! == long::max, "INT64_MAX survives");
        long? smallestNumber = getTheNumberFromTheJson(parsedDocument, "smallest");
        assert(@ok(smallestNumber) && smallestNumber!! == long::min, "INT64_MIN survives");
        long? wideNumber = getTheNumberFromTheJson(parsedDocument, "wide");
        assert(@ok(wideNumber) && wideNumber!! == 1234567890123, "wide ids survive");
    };
}

// BEHAVIOR PIN. A whole number past int64 refuses the WHOLE BODY at parse
// (the std parse reads integers through to_long), where folding to
// not-found inside the getter would hand the caller a silently missing
// field. Fail-closed earlier: the caller's invalid-body arm answers either way.
fn void pinsAWholeNumberPastInt64RefusesTheBody() @test
{
    @pool()
    {
        assertTheBodyRefuses("{\"a\":9223372036854775808}");
        assert(!checkIfTheTextIsAJsonValue("{\"a\":9223372036854775808}"), "the any-kind door refuses it too");
    };
}

fn void pinsTheBooleanGetterKeepsFoundApartFromFalse() @test
{
    @pool()
    {
        Object* parsedDocument = parseOrStop("{\"yes\":true,\"no\":false,\"count\":1,\"word\":\"true\"}");
        bool? yesFlag = getTheBooleanFromTheJson(parsedDocument, "yes");
        assert(@ok(yesFlag) && yesFlag!!, "the true reads");
        bool? noFlag = getTheBooleanFromTheJson(parsedDocument, "no");
        assert(@ok(noFlag) && !noFlag!!, "a real false is not an absent field");
        assert(@catch(getTheBooleanFromTheJson(parsedDocument, "count")), "a number is not a boolean");
        assert(@catch(getTheBooleanFromTheJson(parsedDocument, "word")), "a text is not a boolean");
        assert(@catch(getTheBooleanFromTheJson(parsedDocument, "absent")), "the absent field is not found");
    };
}

// ---- arrays -------------------------------------------------------------------

fn void pinsArrayReading() @test
{
    @pool()
    {
        Object* parsedDocument = parseOrStop("{\"tags\":[\"alpha\",\"beta\"],\"empty\":[],\"mixed\":[7,\"x\",true],"
            "\"nothing\":null,\"word\":\"no\"}");

        Object*? tagList = getTheArrayFromTheJson(parsedDocument, "tags");
        assert(@ok(tagList), "the tag array is found");
        assert(getTheValueCountFromTheJsonArray(tagList!!) == 2, "the tag array counts two");
        assert(getTheTextFromTheJsonArray(tagList!!, 0) == "alpha", "the first tag reads");
        assert(getTheTextFromTheJsonArray(tagList!!, 1) == "beta", "the second tag reads");

        Object*? emptyList = getTheArrayFromTheJson(parsedDocument, "empty");
        assert(@ok(emptyList) && getTheValueCountFromTheJsonArray(emptyList!!) == 0, "the empty array is found and empty");

        Object*? mixedList = getTheArrayFromTheJson(parsedDocument, "mixed");
        assert(@ok(mixedList) && getTheValueCountFromTheJsonArray(mixedList!!) == 3, "the mixed array counts three");
        assert(getTheNumberFromTheJsonArray(mixedList!!, 0) == 7, "the number element reads");
        assert(getTheTextFromTheJsonArray(mixedList!!, 1) == "x", "the text element reads");
        assert(getTheBooleanFromTheJsonArray(mixedList!!, 2), "the boolean element reads");

        // Absent, null, and not-an-array all fault — the caller folds the
        // shared empty view in when it wants never-null ergonomics.
        assert(@catch(getTheArrayFromTheJson(parsedDocument, "absent")), "the absent array faults");
        assert(@catch(getTheArrayFromTheJson(parsedDocument, "nothing")), "the null array faults");
        assert(@catch(getTheArrayFromTheJson(parsedDocument, "word")), "a text is not an array");
        Object* emptyView = getTheArrayFromTheJson(parsedDocument, "absent") ?? getTheEmptyJsonArray();
        assert(getTheValueCountFromTheJsonArray(emptyView) == 0, "the folded empty view counts zero");

        // Out-of-range and wrong-kind elements answer with the defaults —
        // array walks never fault.
        assert(getTheTextFromTheJsonArray(tagList!!, 2) == "", "the out-of-range text answers empty");
        assert(getTheNumberFromTheJsonArray(tagList!!, 0) == 0, "a text element answers zero");
        assert(!getTheBooleanFromTheJsonArray(tagList!!, 0), "a text element answers false");
        assert(getTheValueCountFromTheJsonArray(getTheEmptyJsonArray()) == 0, "the empty view counts zero");
        assert(getTheArrayFromTheJsonArray(tagList!!, 0).is_array(), "a wrong-kind nested element answers an empty array");
    };
}

// ---- objects ------------------------------------------------------------------

fn void pinsObjectReading() @test
{
    @pool()
    {
        Object* parsedDocument = parseOrStop("{\"outer\":{\"label\":\"abcdefghij\",\"gone\":1,\"also\":2},\"word\":\"no\"}");

        Object*? outerObject = getTheObjectFromTheJson(parsedDocument, "outer");
        assert(@ok(outerObject), "the object view is found");
        assert(getTheValueCountFromTheJsonObject(outerObject!!) == 3, "the object counts three keys");
        String? labelText = getTheTextFromTheJsonObject(outerObject!!, "label");
        assert(@ok(labelText) && labelText!! == "abcdefghij", "the nested text reads");
        assert(@catch(getTheTextFromTheJsonObject(outerObject!!, "absent")), "the nested absent field faults");
        assert(@catch(getTheObjectFromTheJson(parsedDocument, "word")), "a text is not an object");
        assert(@catch(getTheObjectFromTheJson(parsedDocument, "absent")), "the absent object faults");

        // Key-by-position walks the map's order; the count is the law here,
        // not the order (see the header's key-order note).
        String firstKeyText = getTheKeyNameFromTheJsonObject(outerObject!!, 0);
        assert(firstKeyText.len > 0, "the first key name reads");
        assert(getTheKeyNameFromTheJsonObject(outerObject!!, 3).len == 0, "the out-of-range key answers empty");

        // The array-inside-object door.
        Object* nestedBody = parseOrStop("{\"windows\":[{\"d\":1},{\"d\":2}]}");
        Object*? windowList = getTheArrayFromTheJsonObject(nestedBody, "windows");
        assert(@ok(windowList) && getTheValueCountFromTheJsonArray(windowList!!) == 2, "the nested array reads");
        Object*? analysisObject = getTheObjectFromTheJsonArray(windowList!!, 1);
        assert(@ok(analysisObject), "the nested object element reads");
        assert(@catch(getTheObjectFromTheJsonArray(windowList!!, 9)), "the out-of-range element faults");
    };
}

// ---- the raw presence and the raw JSON doors ------------------------------------

fn void pinsTheHoldsTheKeyDoor() @test
{
    @pool()
    {
        Object* parsedDocument = parseOrStop("{\"a\":null,\"b\":1}");
        assert(checkIfTheJsonHoldsTheKey(parsedDocument, "a"), "a present-but-null key IS held");
        assert(checkIfTheJsonHoldsTheKey(parsedDocument, "b"), "a present value is held");
        assert(!checkIfTheJsonHoldsTheKey(parsedDocument, "zz"), "an absent key is not held");
    };
}

fn void pinsTheRawJsonTextDoors() @test
{
    @pool()
    {
        Object* parsedDocument = parseOrStop("{\"value\":{\"b\":2,\"a\":[1,true,null]},\"nulled\":null,\"count\":3}");

        // A present field re-serializes compactly in document order.
        String? rawText = getTheRawJsonTextFromTheJson(parsedDocument, "value");
        assert(@ok(rawText) && rawText!! == "{\"b\":2,\"a\":[1,true,null]}", "the raw value re-serializes compactly");

        // A scalar root renders too — a raw render owns its root, so scalars
        // are always raw-renderable.
        String? countRawText = getTheRawJsonTextFromTheJson(parsedDocument, "count");
        assert(@ok(countRawText) && countRawText!! == "3", "a scalar value renders as its token");

        // The Option<serde_json::Value> rule: an explicit null reads as absent.
        assert(@catch(getTheRawJsonTextFromTheJson(parsedDocument, "nulled")), "a null value reads as absent");
        assert(@catch(getTheRawJsonTextFromTheJson(parsedDocument, "absent")), "an absent key reads as absent");

        // The object-view twin, one level down.
        Object*? outerObject = getTheObjectFromTheJson(parseOrStop("{\"outer\":{\"deep\":{\"x\":1}}}"), "outer");
        String? nestedRawText = getTheRawJsonTextFromTheJsonObject(outerObject!!, "deep");
        assert(@ok(nestedRawText) && nestedRawText!! == "{\"x\":1}", "the nested raw value reads");
    };
}

fn void pinsTheRawJsonTextWithoutTwoKeys() @test
{
    @pool()
    {
        // The redaction shape: the field's object with two named keys
        // removed, everything else (and the key order) untouched.
        Object* parsedDocument = parseOrStop("{\"analysis\":{\"note\":\"texto\",\"image\":\"f.jpg\",\"width\":2}}");
        String? redactedText = getTheRawJsonTextWithoutKeysFromTheJsonObject(parsedDocument, "analysis", "note", "image");
        assert(@ok(redactedText) && redactedText!! == "{\"width\":2}", "the two keys leave the render");

        assert(@catch(getTheRawJsonTextWithoutKeysFromTheJsonObject(parsedDocument, "absent", "a", "b")));
        assert(@catch(getTheRawJsonTextWithoutKeysFromTheJsonObject(parsedDocument, "count", "a", "b")));
    };
}

// ---- duplicate keys (LAST-WIN, the documented std behavior) ---------------------

fn void pinsDuplicateKeysResolveLastWin() @test
{
    @pool()
    {
        // The std DOM map overwrite is the module's documented answer:
        // LAST-WIN. A caller that needs a duplicate refusal owns it above
        // this module.
        Object* parsedDocument = parseOrStop("{\"k\":1,\"k\":2}");
        long? numberValue = getTheNumberFromTheJson(parsedDocument, "k");
        assert(@ok(numberValue) && numberValue!! == 2, "the last spelling wins");
    };
}

// ---- the strictness arms the flavor pin enforces ---------------------------------

fn void pinsTheScalarEdgesOfTheStdParse() @test
{
    @pool()
    {
        // A lone surrogate is invalid UTF-8 in a JSON string; the std parse
        // refuses the document (serde_json does too), so it never smuggles a
        // broken byte sequence into a caller buffer.
        assertTheBodyRefuses("{\"a\":\"\\udc00\"}");
        assertTheBodyRefuses("{\"a\":\"\\ud800\"}");
        assert(!checkIfTheTextIsAJsonValue("{\"a\":\"\\udc00\"}"), "the any-kind door refuses the lone surrogate");

        // A well-formed pair is one character and parses fine — the refusal
        // above is about the lone half, not about escapes.
        Object* pairedDocument = parseOrStop("{\"a\":\"\\ud83d\\ude00\"}");
        String? emojiText = getTheTextFromTheJson(pairedDocument, "a");
        assert(@ok(emojiText) && emojiText!!.len == 4, "the pair decodes to one four-byte character");
        assert(@ok(emojiText) && emojiText!! == "\U0001f600", "the pair decodes to the grinning face");

        // 1e999 overflows the double range: the parse refuses the document
        // instead of handing a caller the infinity that would poison a
        // latitude or a price.
        assertTheBodyRefuses("{\"a\":1e999}");
        assert(!checkIfTheTextIsAJsonValue("{\"a\":1e999}"), "the any-kind door refuses it too");
    };
}

// BEHAVIOR PIN. A C3 String is a fat pointer, so an escaped \u0000 travels
// in place: the getter hands back the FULL text and both renders are
// faithful — the writer re-escapes the byte, so the round trip is exact.
fn void pinsAnEmbeddedNulTravelingInPlace() @test
{
    @pool()
    {
        // "bc\u0000de": five bytes in the document, the NUL in the middle.
        String bodyText = "{\"a\":\"bc\\u0000de\"}";
        Object* parsedDocument = parseOrStop(bodyText);

        String? valueText = getTheTextFromTheJson(parsedDocument, "a");
        assert(@ok(valueText), "the field is found");
        assert(valueText!!.len == 5, "the full byte count travels");
        assert(valueText!! == "bc\x00de", "the NUL rides in place, not as truncation");

        // The sorted render is FAITHFUL — the byte round-trips re-escaped.
        String? sortedText = getTheSortedCompactJsonText(bodyText);
        assert(@ok(sortedText) && sortedText!! == bodyText, "the embedded NUL round-trips through the sorted render");

        // The raw door escapes the NUL properly.
        String? rawText = getTheRawJsonTextFromTheJson(parsedDocument, "a");
        assert(@ok(rawText) && rawText!! == "\"bc\\u0000de\"", "the raw door escapes the NUL");
    };
}

// ---- the depth law on every bytes-to-document entry ------------------------------

// <depth> opening brackets, one digit, <depth> closing brackets — built on
// the pool, never hand-typed, so the off-by-one stays honest.
fn String buildTheNestedArrayText(sz depth)
{
    DString text;
    for (sz levelIndex = 0; levelIndex < depth; levelIndex += 1)
    {
        text.append("[");
    }
    text.append("1");
    for (sz levelIndex = 0; levelIndex < depth; levelIndex += 1)
    {
        text.append("]");
    }
    return text.str_view();
}

// {"a":<depth nested arrays around 1>} — a SHALLOW root whose field is deep.
fn String buildTheDeepFieldObjectText(sz depth)
{
    DString text;
    text.append("{\"a\":");
    for (sz levelIndex = 0; levelIndex < depth; levelIndex += 1)
    {
        text.append("[");
    }
    text.append("1");
    for (sz levelIndex = 0; levelIndex < depth; levelIndex += 1)
    {
        text.append("]");
    }
    text.append("}");
    return text.str_view();
}

fn void pinsTheDepthCapOnEveryParseEntry() @test
{
    @pool()
    {
        // The limit is read from the module, never retyped: the suite must
        // fail if JSON_MAXIMUM_NESTING_DEPTH ever drifts from serde's 127.
        assert(JSON_MAXIMUM_NESTING_DEPTH == 127, "the serde recursion law is depth 127");

        // Root-level nesting: the object door refuses a non-object root, so
        // the any-kind door is what answers here; both must respect the cap.
        assert(checkIfTheTextIsAJsonValue(buildTheNestedArrayText(JSON_MAXIMUM_NESTING_DEPTH)));
        assert(!checkIfTheTextIsAJsonValue(buildTheNestedArrayText(JSON_MAXIMUM_NESTING_DEPTH + 1)));

        // The object door on a deep FIELD rooted in a shallow object: the
        // nesting count is structural, so the field's depth is what crosses
        // the limit.
        Object*? allowedBody = parseTheJsonDocument(buildTheDeepFieldObjectText(JSON_MAXIMUM_NESTING_DEPTH - 1));
        assert(@ok(allowedBody), "127 total levels parse behind a shallow object root");
        assertTheBodyRefuses(buildTheDeepFieldObjectText(JSON_MAXIMUM_NESTING_DEPTH));

        // The round trip shares the same gate, so it refuses the same
        // documents; its own (lower) render ceiling is the next test's subject.
        assert(@ok(getTheSortedCompactJsonText(buildTheNestedArrayText(31))), "a renderable depth round-trips");
        assert(@catch(getTheSortedCompactJsonText(buildTheNestedArrayText(JSON_MAXIMUM_NESTING_DEPTH + 1))));
    };
}

// A document the parse gate ADMITS must round-trip faithfully: the sorted
// render can only write what its own writer stack can carry, so every depth
// the reader accepts has to come back with the same shape. A depth-33 array
// that renders as depth 32 would be silent data loss — the failure mode this
// pins (the render faults; it never answers a document of a different shape).
fn void pinsTheSortedRenderIsFaithfulAtEveryAdmittedDepth() @test
{
    @pool()
    {
        // Depth 32 is what the streaming writer's fixed stack carries whole.
        String deepestFaithfulText = buildTheNestedArrayText(32);
        String? renderedText = getTheSortedCompactJsonText(deepestFaithfulText);
        assert(@ok(renderedText) && renderedText!! == deepestFaithfulText, "depth 32 round-trips exactly");

        // Past the writer's stack the round trip must FAIL CLOSED: the fault
        // (the caller's null arm), never a document of a different shape.
        String tooDeepText = buildTheNestedArrayText(33);
        assert(checkIfTheTextIsAJsonValue(tooDeepText), "depth 33 is inside the parse law");
        assert(@catch(getTheSortedCompactJsonText(tooDeepText)), "the render refuses past the writer stack");
    };
}

// The round trip prints the way serde_json prints the same Value: compact
// separators, every object's keys sorted bytewise (the BTreeMap order — the
// stored text's own spaces and key order are NOT these bytes), exact integer
// digits, the stdlib shortest-double number text (the DOUBLE TEXT LAW
// spelling — serde_json's identical shortest digits plus the ryu ".0" on
// whole numbers).
fn void pinsTheSortedCompactTextShape() @test
{
    @pool()
    {
        String? sortedText = getTheSortedCompactJsonText("{\"zz\":1,\"aa\":[true,null],\"mm\":{\"b\":2,\"a\":1}}");
        assert(@ok(sortedText) && sortedText!! == "{\"aa\":[true,null],\"mm\":{\"a\":1,\"b\":2},\"zz\":1}",
            "every object's keys sort bytewise, recursively");

        String? numbersText = getTheSortedCompactJsonText("{\"p\":1.5,\"q\":3,\"r\":0.30000000000000004}");
        assert(@ok(numbersText) && numbersText!! == "{\"p\":1.5,\"q\":3,\"r\":0.30000000000000004}",
            "integers keep exact digits and doubles keep the stdlib shortest digits");

        // A scalar root renders as its token — serde_json::to_string of the
        // Value 42 is 42.
        String? scalarText = getTheSortedCompactJsonText("42");
        assert(@ok(scalarText) && scalarText!! == "42", "a scalar root renders as its token");
    };
}

// ---- the width contract ---------------------------------------------------------

fn void pinsTheWidthDoorCapsAnOversizedField() @test
{
    @pool()
    {
        // A body carrying a field far wider than a typical width-capped
        // column.
        sz fieldByteCount = (sz)128 * 1024;
        DString bodyBuffer;
        bodyBuffer.append("{\"a\":\"");
        bodyBuffer.append_string_repeat("x", fieldByteCount);
        bodyBuffer.append("\"}");
        Object* parsedDocument = parseOrStop(bodyBuffer.str_view());

        String? rawText = getTheTextFromTheJson(parsedDocument, "a");
        assert(@ok(rawText) && rawText!!.len == fieldByteCount, "the raw door is uncapped by design");

        // The capped door: 100 characters in, only 100 out.
        String? cappedText = getTheTextWithinWidthFromTheJson(parsedDocument, "a", 100);
        assert(@ok(cappedText) && cappedText!!.len == 100, "the cap cuts at one hundred characters");

        // The cut lands on a character boundary for multi-byte text too.
        Object* accentedDocument = parseOrStop("{\"b\":\"sala\u00e3o teste\"}");
        String? cutAccentedText = getTheTextWithinWidthFromTheJson(accentedDocument, "b", 5);
        assert(@ok(cutAccentedText) && cutAccentedText!! == "sala\u00e3", "the cut keeps whole characters");

        // A field already inside the width reads as itself.
        Object* shortDocument = parseOrStop("{\"c\":\"curto\"}");
        String? sameText = getTheTextWithinWidthFromTheJson(shortDocument, "c", 100);
        assert(@ok(sameText) && sameText!! == "curto", "a field inside the width reads as itself");

        // Blank, absent, null, and wrong-kind all read as not-found — the
        // door refuses a blank the way the width cap always did.
        Object* blankDocument = parseOrStop("{\"d\":\"   \",\"e\":null,\"f\":7}");
        assert(@catch(getTheTextWithinWidthFromTheJson(blankDocument, "d", 100)), "a blank field is not usable");
        assert(@catch(getTheTextWithinWidthFromTheJson(blankDocument, "e", 100)), "a null field is not usable");
        assert(@catch(getTheTextWithinWidthFromTheJson(blankDocument, "f", 100)), "a number is not usable");
        assert(@catch(getTheTextWithinWidthFromTheJson(blankDocument, "absent", 100)), "an absent field is not usable");
    };
}

fn void pinsTheObjectWidthDoorMatchesTheDocumentDoor() @test
{
    @pool()
    {
        Object* parsedDocument = parseOrStop("{\"outer\":{\"label\":\"abcdefghij\"}}");
        Object*? outerObject = getTheObjectFromTheJson(parsedDocument, "outer");
        assert(@ok(outerObject), "the outer object is found");
        String? cappedText = getTheTextWithinWidthFromTheJsonObject(outerObject!!, "label", 4);
        assert(@ok(cappedText) && cappedText!! == "abcd", "the object twin caps the same way");
        assert(@catch(getTheTextWithinWidthFromTheJsonObject(outerObject!!, "absent", 4)), "the absent nested field faults");
    };
}

// ---- lifetimes ------------------------------------------------------------------

fn void pinsEverythingDiesWithTheRequestPool() @test
{
    @pool()
    {
        // Read every kind of value inside one scope: the document, the
        // strings and the views are all pool memory, so the scope's bulk
        // release is the leak gate here — the pool IS the guarantee.
        Object* parsedDocument = parseOrStop("{\"firstName\":\"Ana\",\"count\":3,\"isOpen\":true,\"tags\":[\"a\",\"b\"]}");
        String? firstNameText = getTheTextFromTheJson(parsedDocument, "firstName");
        assert(@ok(firstNameText) && firstNameText!! == "Ana", "the text reads inside the scope");
        long? countNumber = getTheNumberFromTheJson(parsedDocument, "count");
        assert(@ok(countNumber), "the number reads inside the scope");
        bool? openFlag = getTheBooleanFromTheJson(parsedDocument, "isOpen");
        assert(@ok(openFlag), "the boolean reads inside the scope");
        Object*? tagList = getTheArrayFromTheJson(parsedDocument, "tags");
        assert(@ok(tagList), "the array reads inside the scope");
    };
}
