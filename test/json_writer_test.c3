// json_writer_test.c3 — the suite over json_writer.c3.
//
// The one wire-compatibility law this suite guards: string escaping is
// BYTE-EXACT with serde_json's default formatter (serde_json::to_string),
// so a producer using this library answers with the same bytes a
// serde_json producer would. Every test runs inside @pool and the pool
// bulk-release is the leak gate by construction; the writer has no dispose
// spelling, so the lifecycle case pins the fresh-writer emptiness instead.
// A C3 String has no null spelling, so the nil value-text arm is the empty
// text here.
//
// The suite pins: the escape table byte for byte (all 32 control entries via
// 0x01..0x1F), the quote/backslash short forms, UTF-8 and DEL pass-through,
// keys escaped like values, int64 digit exactness, the raw-number grammar,
// the presence doors, nesting and the comma law, raw-JSON embedding,
// the number array, and the DOUBLE TEXT LAW's stdlib double formatting.

module json_c3;

// ---- lifecycle ------------------------------------------------------------

fn void pinsTheFreshWriterStartsEmpty() @test
{
    @pool()
    {
        JsonWriter writer = createTheJsonWriter();
        assert(writer.getTheJsonText().len == 0, "a fresh writer holds no text");
        writer.startTheJsonObject();
        writer.endTheJsonObject();
        assert(writer.getTheJsonText() == "{}", "the smallest document is the empty object");
    };
}

// ---- text escaping ----------------------------------------------------------

fn void pinsPlainTextAsVerbatim() @test
{
    @pool()
    {
        JsonWriter writer = createTheJsonWriter();
        writer.startTheJsonObject();
        writer.writeTextToTheJsonObject("firstName", "Ana");
        writer.endTheJsonObject();
        assert(writer.getTheJsonText() == "{\"firstName\":\"Ana\"}", "plain text rides verbatim");
    };
}

fn void pinTheFiveShortEscapes() @test
{
    @pool()
    {
        JsonWriter writer = createTheJsonWriter();
        writer.startTheJsonObject();
        writer.writeTextToTheJsonObject("controls", "\b\t\n\f\r");
        writer.endTheJsonObject();
        assert(writer.getTheJsonText() == "{\"controls\":\"\\b\\t\\n\\f\\r\"}", "the five short escapes keep serde_json's spellings");
    };
}

// The escape table below is serde_json's own table (serde_json::format::{
// ESCAPE_BB, ESCAPE_TT, ... }): the five short forms, every other control
// byte below 0x20 as \u00xx with LOWERCASE hex digits, nothing else escaped.
// The NUL byte cannot travel in a source literal's control range, so the walk
// starts at 0x01 and ends at 0x1F; 0x00's \u0000 is the table's first entry
// and is pinned by the embedded-NUL round trip in the reader suite.
fn void pinsEveryControlByteEscapesLikeSerdeJson() @test
{
    @pool()
    {
        for (int controlByte = 0x01; controlByte <= 0x1F; controlByte += 1)
        {
            char[1] controlBytes = { (char)controlByte };
            JsonWriter writer = createTheJsonWriter();
            writer.startTheJsonObject();
            writer.writeTextToTheJsonObject("c", (String)controlBytes[0:1]);
            writer.endTheJsonObject();
            String expectedText = string::tformat("{\"c\":\"%s\"}", JSON_ESCAPE_TEXTS[controlByte]);
            assert(writer.getTheJsonText() == expectedText, "every control byte below 0x20 escapes like serde_json");
        }
    };
}

fn void pinsTheQuoteAndTheBackslashEscapes() @test
{
    @pool()
    {
        JsonWriter writer = createTheJsonWriter();
        writer.startTheJsonObject();
        writer.writeTextToTheJsonObject("quote", "he said \"hi\"");
        writer.writeTextToTheJsonObject("backslash", "C:\\path\\to");
        writer.endTheJsonObject();
        assert(writer.getTheJsonText() == "{\"quote\":\"he said \\\"hi\\\"\",\"backslash\":\"C:\\\\path\\\\to\"}",
            "the quote and the backslash escape with their short forms");
    };
}

fn void pinsUtf8AndDelPassThroughUntouched() @test
{
    @pool()
    {
        // The hex escapes spell UTF-8 directly: \xc3\xa9 = é, \xc3\xbc = ü,
        // \xe2\x80\x94 = em dash, \xe4\xb8\xad = 中, \x7f = DEL. serde_json
        // never escapes non-ASCII and never escapes DEL — every one of these
        // bytes passes through untouched, byte for byte.
        String multiByteText = "caf\xc3\xa9 Fr\xc3\xbc \xe2\x80\x94 \xe4\xb8\xad \x7f end";

        JsonWriter writer = createTheJsonWriter();
        writer.startTheJsonObject();
        writer.writeTextToTheJsonObject("text", multiByteText);
        writer.endTheJsonObject();

        assert(writer.getTheJsonText() == "{\"text\":\"caf\xc3\xa9 Fr\xc3\xbc \xe2\x80\x94 \xe4\xb8\xad \x7f end\"}",
            "UTF-8 and DEL ride untouched");
        assert(writer.getTheJsonText().len == 35, "the byte count matches the wire pin");
    };
}

fn void pinsKeysAreEscapedToo() @test
{
    @pool()
    {
        JsonWriter writer = createTheJsonWriter();
        writer.startTheJsonObject();
        writer.writeTextToTheJsonObject("the \"quoted\" key\n", "value");
        writer.endTheJsonObject();
        assert(writer.getTheJsonText() == "{\"the \\\"quoted\\\" key\\n\":\"value\"}", "keys escape like values");
    };
}

fn void pinsAnEmptyValueTextAsAnEmptyString() @test
{
    @pool()
    {
        // A nil value text writes an empty string; a C3 String has no nil
        // spelling, and the empty text IS that arm.
        JsonWriter writer = createTheJsonWriter();
        writer.startTheJsonObject();
        writer.writeTextToTheJsonObject("empty", "");
        writer.endTheJsonObject();
        assert(writer.getTheJsonText() == "{\"empty\":\"\"}", "the empty value text writes an empty string");
    };
}

// ---- numbers, booleans, null ------------------------------------------------

fn void pinsInt64ExtremesReachTheWireAsDigits() @test
{
    @pool()
    {
        JsonWriter writer = createTheJsonWriter();
        writer.startTheJsonObject();
        writer.writeNumberToTheJsonObject("biggest", long::max);
        writer.writeNumberToTheJsonObject("smallest", long::min);
        writer.writeNumberToTheJsonObject("zero", 0);
        writer.writeNumberToTheJsonObject("negative", -12);
        writer.endTheJsonObject();
        assert(writer.getTheJsonText() == "{\"biggest\":9223372036854775807,\"smallest\":-9223372036854775808,"
            "\"zero\":0,\"negative\":-12}", "int64 digits travel exactly");
    };
}

fn void pinsARawNumberAcceptsOnlyPlainDigits() @test
{
    @pool()
    {
        JsonWriter writer = createTheJsonWriter();
        writer.startTheJsonObject();
        writer.writeRawNumberToTheJsonObject("dailyPrice", "1000.0");
        writer.writeRawNumberToTheJsonObject("weeklyPrice", "12.5");
        writer.writeRawNumberToTheJsonObject("yearlyPrice", "-3.25");
        writer.writeRawNumberToTheJsonObject("count", "42");
        writer.endTheJsonObject();
        assert(writer.getTheJsonText() == "{\"dailyPrice\":1000.0,\"weeklyPrice\":12.5,\"yearlyPrice\":-3.25,"
            "\"count\":42}", "pre-formatted numbers reach the output untouched");

        // Anything that is not [minus] digits [. digits] writes nothing at all:
        // no float math, no exponent, no trailing dot, no empty text, no
        // surrounding space.
        String[14] rejectedTexts = { "1e5", "12.", ".5", "abc", "", "-", "--1", "1.2.3", "1 2", " 1", "12 ", "0x1F", "+1", "nan" };
        foreach (rejectedText : rejectedTexts)
        {
            JsonWriter rejectedWriter = createTheJsonWriter();
            rejectedWriter.startTheJsonObject();
            rejectedWriter.writeRawNumberToTheJsonObject("price", rejectedText);
            rejectedWriter.endTheJsonObject();
            assert(rejectedWriter.getTheJsonText() == "{}", "the raw-number grammar rejects the text");
        }
    };
}

fn void pinsBooleansAndNull() @test
{
    @pool()
    {
        JsonWriter writer = createTheJsonWriter();
        writer.startTheJsonObject();
        writer.writeBooleanToTheJsonObject("isOpen", true);
        writer.writeBooleanToTheJsonObject("isPaid", false);
        writer.writeNullToTheJsonObject("deactivationReason");
        writer.endTheJsonObject();
        assert(writer.getTheJsonText() == "{\"isOpen\":true,\"isPaid\":false,\"deactivationReason\":null}",
            "booleans and null spell serde_json");
    };
}

// ---- the presence doors -------------------------------------------------------

fn void pinsTextIfPresentSkipsTheAbsentField() @test
{
    @pool()
    {
        // Presence travels the has-flag pair (c3c rejects optional
        // parameters); the wire behavior matches serde's
        // skip_serializing_if = "Option::is_none".
        JsonWriter writer = createTheJsonWriter();
        writer.startTheJsonObject();
        writer.writeTextIfPresentToTheJsonObject("gone", false, "");
        writer.writeTextIfPresentToTheJsonObject("kept", true, "here");
        writer.endTheJsonObject();
        assert(writer.getTheJsonText() == "{\"kept\":\"here\"}", "the absent field writes nothing at all");
    };
}

fn void pinsTheTextOrNullPair() @test
{
    @pool()
    {
        // The null-or-text pair: text when the value exists, the explicit
        // null field when it does not — the serde Option that STAYS on the
        // document.
        JsonWriter writer = createTheJsonWriter();
        writer.startTheJsonObject();
        writer.writeTheTextOrNullToTheJsonObject("cardNote", true, "leave at reception");
        writer.writeTheTextOrNullToTheJsonObject("deactivationReason", false, "");
        writer.endTheJsonObject();
        assert(writer.getTheJsonText() == "{\"cardNote\":\"leave at reception\",\"deactivationReason\":null}",
            "the text pair folds presence into text or explicit null");
    };
}

fn void pinsTheNumberAndBooleanOrNullPairs() @test
{
    @pool()
    {
        // A number and a boolean have no nil spelling to test, so presence
        // rides hasValue; zero and false are VALUES, never absence.
        JsonWriter writer = createTheJsonWriter();
        writer.startTheJsonObject();
        writer.writeTheNumberOrNullToTheJsonObject("price", true, 0);
        writer.writeTheNumberOrNullToTheJsonObject("weeklyPrice", false, 0);
        writer.writeTheBooleanOrNullToTheJsonObject("isPaid", true, false);
        writer.writeTheBooleanOrNullToTheJsonObject("isFeatured", false, false);
        writer.endTheJsonObject();
        assert(writer.getTheJsonText() == "{\"price\":0,\"weeklyPrice\":null,\"isPaid\":false,\"isFeatured\":null}",
            "zero and false travel as values; the absent flag lands as null");
    };
}

// ---- nesting ----------------------------------------------------------------

fn void pinsAnObjectWithKeyNestingInsideAnObject() @test
{
    @pool()
    {
        JsonWriter writer = createTheJsonWriter();
        writer.startTheJsonObject();
        writer.startTheJsonObjectWithKey("result");
        writer.writeTextToTheJsonObject("status", "ok");
        writer.endTheJsonObject();
        writer.endTheJsonObject();
        assert(writer.getTheJsonText() == "{\"result\":{\"status\":\"ok\"}}", "objects nest under keys");
    };
}

fn void pinsAnArrayWithKeyNestingInsideAnObject() @test
{
    @pool()
    {
        JsonWriter writer = createTheJsonWriter();
        writer.startTheJsonObject();
        writer.startTheJsonArrayWithKey("photos");
        writer.writeTextToTheJsonObject("ignored", "fotos/1.jpg");
        writer.writeTextToTheJsonObject("alsoIgnored", "fotos/2.jpg");
        writer.endTheJsonArray();
        writer.endTheJsonObject();
        // Inside an array the key is ignored and only the quoted value is written.
        assert(writer.getTheJsonText() == "{\"photos\":[\"fotos/1.jpg\",\"fotos/2.jpg\"]}",
            "array elements ignore their keys");
    };
}

fn void pinsAnObjectInsideAnArrayIgnoringTheKey() @test
{
    @pool()
    {
        JsonWriter writer = createTheJsonWriter();
        writer.startTheJsonArray();
        writer.startTheJsonObjectWithKey("ignored");
        writer.writeNumberToTheJsonObject("id", 7);
        writer.endTheJsonObject();
        writer.startTheJsonObjectWithKey("alsoIgnored");
        writer.writeNumberToTheJsonObject("id", 8);
        writer.endTheJsonObject();
        writer.endTheJsonArray();
        assert(writer.getTheJsonText() == "[{\"id\":7},{\"id\":8}]", "array elements ignore their keys");
    };
}

fn void pinsTheDeepNestedDocumentShape() @test
{
    @pool()
    {
        // A document four levels deep with a page rendered as raw JSON in the
        // middle: commas land between every field of every level, escapes
        // survive the innermost string, and the raw fragment rides verbatim.
        JsonWriter writer = createTheJsonWriter();
        writer.startTheJsonObject();
        writer.writeTextToTheJsonObject("message", "");
        writer.startTheJsonObjectWithKey("result");
        writer.startTheJsonArrayWithKey("items");
        writer.startTheJsonObject();
        writer.writeNumberToTheJsonObject("id", 101);
        writer.writeTextToTheJsonObject("title", "Casa \"Azul\"");
        writer.endTheJsonObject();
        writer.endTheJsonArray();
        writer.endTheJsonObject();
        writer.writeBooleanToTheJsonObject("hasMore", false);
        writer.writeNumberToTheJsonObject("total", 1);
        writer.writeNullToTheJsonObject("savedAt");
        writer.endTheJsonObject();
        assert(writer.getTheJsonText() == "{\"message\":\"\",\"result\":{\"items\":[{\"id\":101,"
            "\"title\":\"Casa \\\"Azul\\\"\"}]},\"hasMore\":false,\"total\":1,"
            "\"savedAt\":null}", "the deep nested shape holds byte for byte");
    };
}

fn void pinsRawJsonEmbeddingAVerbatimFragment() @test
{
    @pool()
    {
        JsonWriter writer = createTheJsonWriter();
        writer.startTheJsonObject();
        writer.writeRawJsonWithKeyToTheJsonObject("page", "[{\"id\":5},{\"id\":6}]");
        writer.writeRawJsonWithKeyToTheJsonObject("gone", "");
        writer.endTheJsonObject();
        assert(writer.getTheJsonText() == "{\"page\":[{\"id\":5},{\"id\":6}]}",
            "the fragment embeds verbatim; the empty fragment writes nothing");
    };
}

fn void pinsAValueOutsideAnyContainerWritingNothing() @test
{
    @pool()
    {
        // Every field writer requires an open container; a naked value is a
        // caller bug and writes nothing instead of emitting invalid JSON.
        JsonWriter writer = createTheJsonWriter();
        writer.writeTextToTheJsonObject("naked", "value");
        writer.writeNumberToTheJsonObject("naked", 1);
        writer.writeBooleanToTheJsonObject("naked", true);
        writer.writeNullToTheJsonObject("naked");
        writer.writeRawNumberToTheJsonObject("naked", "1.5");
        writer.writeRawJsonWithKeyToTheJsonObject("naked", "{}");
        writer.writeTextIfPresentToTheJsonObject("naked", true, "value");
        writer.writeTheTextOrNullToTheJsonObject("naked", true, "value");
        writer.writeTheNumberOrNullToTheJsonObject("naked", true, 1);
        writer.writeTheBooleanOrNullToTheJsonObject("naked", true, true);
        writer.endTheJsonObject(); // nothing open: writes nothing as well
        assert(writer.getTheJsonText().len == 0, "values outside any container write nothing");
    };
}

// ---- the number array ---------------------------------------------------------

fn void pinsTheNumberArrayUnderOneKey() @test
{
    @pool()
    {
        JsonWriter writer = createTheJsonWriter();
        writer.startTheJsonObject();
        long[3] filterNumbers = { 1, 2, 3 };
        writer.writeNumbersToTheJsonArrayWithKey("filters", filterNumbers[0:3]);
        writer.endTheJsonObject();
        assert(writer.getTheJsonText() == "{\"filters\":[1,2,3]}", "the number array rides comma-separated");

        JsonWriter emptyWriter = createTheJsonWriter();
        emptyWriter.startTheJsonObject();
        long[1] noNumbers = { 0 };
        emptyWriter.writeNumbersToTheJsonArrayWithKey("filters", noNumbers[:0]);
        emptyWriter.endTheJsonObject();
        assert(emptyWriter.getTheJsonText() == "{\"filters\":[]}", "the empty number array writes []");
    };
}

// ---- the DOUBLE TEXT LAW double formatting --------------------------------------

fn void pinsTheStdlibDoubleFormattingOfTheRealNumberDoor() @test
{
    @pool()
    {
        // The law: one stdlib spelling, pinned exactly as measured against
        // c3c 0.8.6's string::tformat("%.17g", ...). Divergences from
        // serde_json's ryu output are documented in the writer header: whole
        // numbers print without the ".0", magnitudes past ~1e15 print in
        // exponent text, shortest digits match serde_json elsewhere.
        assert(formatTheRealNumberAsResponseText(1500.5) == "1500.5", "1500.5 keeps serde's digits");
        assert(formatTheRealNumberAsResponseText(0.0) == "0", "0.0 prints without the ryu .0 (documented divergence)");
        assert(formatTheRealNumberAsResponseText(1.0) == "1", "1.0 prints without the ryu .0 (documented divergence)");
        assert(formatTheRealNumberAsResponseText(-23.5505) == "-23.5505", "coordinates keep every digit");
        assert(formatTheRealNumberAsResponseText(0.30000000000000004) == "0.30000000000000004", "the shortest round-trip digits survive");
        assert(formatTheRealNumberAsResponseText(123456.789123) == "123456.789123", "six-decimal precision survives");
        assert(formatTheRealNumberAsResponseText(-0.0) == "-0", "negative zero keeps its sign (documented divergence)");
        assert(formatTheRealNumberAsResponseText(1.0e20) == "1e+20", "huge magnitudes print exponent text (documented divergence)");
        assert(formatTheRealNumberAsResponseText(double::nan) == "null", "nan travels as null, exactly like serde_json");
        assert(formatTheRealNumberAsResponseText(double::inf) == "null", "infinity travels as null, exactly like serde_json");
    };
}
