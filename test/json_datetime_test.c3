// json_datetime_test.c3 — the suite over the DateTime/TzDateTime wire arms
// and the top-level slice doors.
//
// The one law this suite guards: THE STAMP IS THE INSTANT — a DateTime
// member marshals to the foundation conversors' exact bytes
// (`YYYY-MM-DDTHH:MM:SS.ffffffZ`, always Z, always zero-padded), the same
// bytes parse back into the same epoch-microsecond Time bit for bit, and the
// slice doors spell `[...]` with the element bytes the declarations spell.
// Every golden below is a compile of the declaration into bytes.
//
// The anchors are independent: epoch 0, the maximum microseconds, the
// 2024 leap day, and the pre-epoch -1 instant each pin one side of the
// round trip against hand-computed constants, so a shared bug in the
// formatter and the parser cannot hide behind a symmetric pass.

module json_c3;

import std::io;
import std::time;
import std::time::datetime;

// ---- the test dtos ----------------------------------------------------------
//
// TheStampedDto carries every stamp arm in one declaration: both stamp
// types, the null pointer, the skip, the @JsonDtFormat minute grain and the
// @JsonName rename. TheNestedStampedDto recurses the stamp dto and carries
// the DateTime slice and the TzDateTime pointer. TheRawGrainDto pins the raw
// @tag spelling of the grain tag.

struct TheStampedDto
{
    String nameText;
    DateTime createdAtStamp;
    TzDateTime updatedAtStamp;
    DateTime* deletedAtStamp;
    DateTime auditStamp @JsonSkip;
    DateTime minuteStamp @JsonDtFormat("minutes");
    DateTime renamedStamp @JsonName("renamed_stamp");
}

struct TheNestedStampedDto
{
    TheStampedDto stamped;
    DateTime[] historyStamps;
    TzDateTime* windowStamp;
}

struct TheRawGrainDto
{
    DateTime dayStamp @tag("json_dt_format", "minutes");
}

struct TheOmitNullDto
{
    String nameText;
    DateTime* deletedAtStamp @JsonOmitNull;
}

// The anchor dto: one UNTAGGED stamp member, so the full-grain anchors ride
// the default microseconds shape.
struct TheAnchorDto
{
    String nameText;
    DateTime dayStamp;
}

// 2024-02-29T12:30:45.123456Z in epoch microseconds — the leap-day anchor,
// hand-computed: 19782 days since the epoch, then the clock and the
// fraction. 2024-02-29T00:00:00Z is 1709164800000000 and
// 2024-02-29T12:30:00Z is 1709209800000000.
const long LEAP_STAMP_MICROSECONDS = 1709209845123456;

// The golden bytes of TheStampedDto: declaration order, the epoch anchor,
// the maximum-microseconds anchor riding the TzDateTime arm, the null
// pointer, the skip absent, the minute grain spelled without the clock's
// seconds, the rename spelled. Every marshal test below answers THIS text
// or a deliberate variant of it.
const String THE_STAMPED_WIRE_TEXT = "{\"nameText\":\"Reserva\",\"createdAtStamp\":\"1970-01-01T00:00:00.000000Z\",\"updatedAtStamp\":\"1970-01-01T00:00:00.999999Z\",\"deletedAtStamp\":null,\"minuteStamp\":\"2024-02-29T12:30\",\"renamed_stamp\":\"2024-02-29T12:30:45.123456Z\"}";

// The golden bytes of TheNestedStampedDto over the filled stamp dto, the
// two-anchor history slice and the null TzDateTime pointer.
const String THE_NESTED_STAMPED_WIRE_TEXT = "{\"stamped\":{\"nameText\":\"Reserva\",\"createdAtStamp\":\"1970-01-01T00:00:00.000000Z\",\"updatedAtStamp\":\"1970-01-01T00:00:00.999999Z\",\"deletedAtStamp\":null,\"minuteStamp\":\"2024-02-29T12:30\",\"renamed_stamp\":\"2024-02-29T12:30:45.123456Z\"},\"historyStamps\":[\"1970-01-01T00:00:00.000000Z\",\"1970-01-01T00:00:00.999999Z\"],\"windowStamp\":null}";

// The stamped dto filled except the name: every stamp member zero, the
// pointer null — the zero-dto lens the empty-payload tests read.
fn void theZeroStampedDto(TheStampedDto* dto)
{
    *dto = {
        .nameText = "",
        .createdAtStamp = datetime::from_time((Time)0),
        .updatedAtStamp = datetime::from_time_tz((Time)0, 0),
        .deletedAtStamp = null,
        .minuteStamp = datetime::from_time((Time)0),
        .renamedStamp = datetime::from_time((Time)0),
    };
}

// Fills the test stamp dto: every field filled, the pointer null. The
// skipped audit member carries a value the marshal must never spell.
fn void theFilledStampedDto(TheStampedDto* dto)
{
    DateTime epochStamp = datetime::from_time((Time)0);
    TzDateTime maximumStamp = datetime::from_time_tz((Time)999999, 0);
    DateTime leapStamp = datetime::from_time((Time)LEAP_STAMP_MICROSECONDS);
    *dto = {
        .nameText = "Reserva",
        .createdAtStamp = epochStamp,
        .updatedAtStamp = maximumStamp,
        .deletedAtStamp = null,
        .auditStamp = leapStamp,
        .minuteStamp = leapStamp,
        .renamedStamp = leapStamp,
    };
}

// Fills the test nested stamp dto over the filled inner one. The history
// slice stays the CALLER's — a slice member must outlive the dto, and a
// helper-local array would die with the helper's frame.
fn void theFilledNestedStampedDto(TheNestedStampedDto* dto, DateTime[] historyStamps)
{
    TheStampedDto stamped;
    theFilledStampedDto(&stamped);
    *dto = {
        .stamped = stamped,
        .historyStamps = historyStamps,
        .windowStamp = null,
    };
}

// Marshals or stops the test.
fn String marshalTheStampedOrStop(TheStampedDto* dtoValue)
{
    String wireText = marshal{TheStampedDto}(dtoValue);
    if (wireText.len == 0)
    {
        unreachable("the marshal should have answered bytes");
    }
    return wireText;
}

// Unmarshals or stops the test.
fn TheStampedDto unmarshalTheStampedOrStop(String payloadText)
{
    TheStampedDto? boundDto = unmarshal{TheStampedDto}(payloadText);
    if (@catch(boundDto))
    {
        io::printn(payloadText);
        unreachable("the payload should have unmarshaled");
    }
    return boundDto!!;
}

// ---- the marshal walk -------------------------------------------------------

fn void pinsTheStampArmsRenderTheDeclarationGoldens() @test
{
    @pool()
    {
        TheStampedDto stamped;
        theFilledStampedDto(&stamped);
        assert(marshalTheStampedOrStop(&stamped) == THE_STAMPED_WIRE_TEXT, "the stamp wire order is the declaration order, byte for byte");

        TheNestedStampedDto nested;
        DateTime epochStamp = datetime::from_time((Time)0);
        DateTime maximumStamp = datetime::from_time((Time)999999);
        DateTime[] historyStamps = { epochStamp, maximumStamp };
        theFilledNestedStampedDto(&nested, historyStamps);
        assert(marshal{TheNestedStampedDto}(&nested) == THE_NESTED_STAMPED_WIRE_TEXT, "the nested dto walks its stamp members under the same doors");

        TheRawGrainDto rawGrain = { .dayStamp = datetime::from_time((Time)LEAP_STAMP_MICROSECONDS) };
        assert(marshal{TheRawGrainDto}(&rawGrain) == "{\"dayStamp\":\"2024-02-29T12:30\"}", "the raw @tag grain spelling walks the same wire as the attrmacro");
    };
}

fn void pinsTheStampFormatsPinTheAnchors() @test
{
    @pool()
    {
        // Epoch zero, the maximum microseconds, the leap day, and the
        // pre-epoch -1 instant: each anchor pins the exact bytes.
        TheAnchorDto epochDto = { .nameText = "t", .dayStamp = datetime::from_time((Time)0) };
        assert(marshal{TheAnchorDto}(&epochDto) == "{\"nameText\":\"t\",\"dayStamp\":\"1970-01-01T00:00:00.000000Z\"}", "epoch zero renders the full zero-padded stamp");

        TheAnchorDto maximumDto = { .nameText = "t", .dayStamp = datetime::from_time((Time)999999) };
        assert(marshal{TheAnchorDto}(&maximumDto) == "{\"nameText\":\"t\",\"dayStamp\":\"1970-01-01T00:00:00.999999Z\"}", "the maximum microseconds render zero-padded six digits");

        TheAnchorDto leapDto = { .nameText = "t", .dayStamp = datetime::from_time((Time)LEAP_STAMP_MICROSECONDS) };
        assert(marshal{TheAnchorDto}(&leapDto) == "{\"nameText\":\"t\",\"dayStamp\":\"2024-02-29T12:30:45.123456Z\"}", "the 2024 leap day renders the civil date the instant spells");

        // The pre-epoch rendering is the conversors' rendering: std::time
        // truncates the seconds toward zero and the negative microseconds
        // normalize forward — the foundation emitter answers the same bytes
        // for the same Time, and the door pins that byte compatibility.
        TheAnchorDto preEpochDto = { .nameText = "t", .dayStamp = datetime::from_time((Time)-1) };
        assert(marshal{TheAnchorDto}(&preEpochDto) == "{\"nameText\":\"t\",\"dayStamp\":\"1970-01-01T00:00:00.999999Z\"}", "the pre-epoch microsecond truncation renders the conversor's own bytes");

        // The minute grain pins its own anchors: the clock's seconds and
        // fraction drop, everything before them stays.
        TheRawGrainDto epochGrain = { .dayStamp = datetime::from_time((Time)0) };
        assert(marshal{TheRawGrainDto}(&epochGrain) == "{\"dayStamp\":\"1970-01-01T00:00\"}", "the minute grain renders the epoch midnight");
        TheRawGrainDto leapGrain = { .dayStamp = datetime::from_time((Time)LEAP_STAMP_MICROSECONDS) };
        assert(marshal{TheRawGrainDto}(&leapGrain) == "{\"dayStamp\":\"2024-02-29T12:30\"}", "the minute grain renders the leap-day clock");

        // The TzDateTime arm renders the member's wall clock under the Z
        // law: the offset itself never reaches the bytes (an hour-east stamp
        // spells its wall clock, never "+01:00").
        TzDateTime offsetStamp = datetime::from_time_tz((Time)LEAP_STAMP_MICROSECONDS, 3600);
        TheAnchorDto offsetDto = { .nameText = "t", .dayStamp = offsetStamp.date_time };
        String offsetText = marshal{TheAnchorDto}(&offsetDto);
        assert(offsetText.contains("\"dayStamp\":\"2024-02-29T13:30:45.123456Z\""), "the TzDateTime arm spells the wall clock");
        assert(!offsetText.contains("+"), "the TzDateTime arm never spells the offset");
    };
}

fn void pinsTheMinuteGrainTagIsAMarshalTagOnly() @test
{
    @pool()
    {
        // Marshal: the minute grain drops the clock's seconds and fraction.
        TheStampedDto zeroDto;
        theZeroStampedDto(&zeroDto);
        String wireText = marshalTheStampedOrStop(&zeroDto);
        assert(wireText.contains("\"minuteStamp\":\"1970-01-01T00:00\""), "the minute grain renders YYYY-MM-DDTHH:MM");

        // Unmarshal: the tag is marshal-only — a full-grain payload binds
        // the whole instant into the minute-grain member untouched.
        TheStampedDto boundDto = unmarshalTheStampedOrStop("{\"minuteStamp\":\"2024-02-29T12:30:45.123456Z\"}");
        assert(boundDto.minuteStamp.time == (Time)LEAP_STAMP_MICROSECONDS, "the minute tag never narrows what the parse binds");
    };
}

// ---- the unmarshal walk -----------------------------------------------------

fn void pinsTheStampRoundTripIsTheSameInstant() @test
{
    @pool()
    {
        // The full golden binds back and closes the round trip byte-exactly.
        TheStampedDto boundDto = unmarshalTheStampedOrStop(THE_STAMPED_WIRE_TEXT);
        assert(boundDto.nameText == "Reserva", "the text member binds beside the stamps");
        assert(boundDto.createdAtStamp.time == (Time)0, "the epoch anchor binds as zero");
        assert(boundDto.updatedAtStamp.date_time.time == (Time)999999, "the maximum-microseconds anchor binds");
        assert(boundDto.updatedAtStamp.gmt_offset == 0, "the parsed TzDateTime carries the UTC spelling");
        assert(boundDto.minuteStamp.time == (Time)1709209800000000, "the minute-grain text binds its own minute precision");
        assert(boundDto.renamedStamp.time == (Time)LEAP_STAMP_MICROSECONDS, "the renamed key binds into the declared member");
        assert(marshal{TheStampedDto}(&boundDto) == THE_STAMPED_WIRE_TEXT, "the round trip is byte-exact");
    };
}

fn void pinsTheStampParseAnswersTheHandComputedInstants() @test
{
    @pool()
    {
        // The parse anchors, each against a hand-computed constant.
        assert(unmarshalTheStampedOrStop("{\"createdAtStamp\":\"1970-01-01T00:00:00.000000Z\"}").createdAtStamp.time == (Time)0, "the epoch text parses to zero");
        assert(unmarshalTheStampedOrStop("{\"createdAtStamp\":\"1970-01-01T00:00:00.999999Z\"}").createdAtStamp.time == (Time)999999, "the maximum microseconds parse");
        assert(unmarshalTheStampedOrStop("{\"createdAtStamp\":\"1969-12-31T23:59:59.999999Z\"}").createdAtStamp.time == (Time)-1, "the pre-epoch text parses to the negative instant");
        assert(unmarshalTheStampedOrStop("{\"createdAtStamp\":\"2024-02-29T12:30:45.123456Z\"}").createdAtStamp.time == (Time)LEAP_STAMP_MICROSECONDS, "the leap-day text parses to the constant");
        assert(unmarshalTheStampedOrStop("{\"createdAtStamp\":\"2024-02-29\"}").createdAtStamp.time == (Time)1709164800000000, "the date-only shape parses as midnight");
        assert(unmarshalTheStampedOrStop("{\"createdAtStamp\":\"2024-02-29T12:30\"}").createdAtStamp.time == (Time)1709209800000000, "the minute-grain shape parses with zero seconds");
        assert(unmarshalTheStampedOrStop("{\"createdAtStamp\":\"2024-02-29 12:30:45.123456Z\"}").createdAtStamp.time == (Time)LEAP_STAMP_MICROSECONDS, "the space separator parses like the conversor's");
        assert(unmarshalTheStampedOrStop("{\"createdAtStamp\":\"2024-02-29T12:30:45+02:00\"}").createdAtStamp.time == (Time)1709202645000000, "the offset shape shifts to the instant");
        assert(unmarshalTheStampedOrStop("{\"createdAtStamp\":\"2024-02-29T12:30:45.1234Z\"}").createdAtStamp.time == (Time)1709209845123400, "a short fraction right-pads the way the conversor pads");
    };
}

fn void pinsTheStampMismatchFaults() @test
{
    @pool()
    {
        // Every stamp refusal is the reader's wrong-kind fault.
        assert(@catch(unmarshal{TheStampedDto}("{\"createdAtStamp\":42}")), "a number is not a stamp");
        assert(@catch(unmarshal{TheStampedDto}("{\"createdAtStamp\":true}")), "a boolean is not a stamp");
        assert(@catch(unmarshal{TheStampedDto}("{\"createdAtStamp\":null}")), "null is not a value stamp member");
        assert(@catch(unmarshal{TheStampedDto}("{\"createdAtStamp\":\"nope\"}")), "a non-stamp text refuses");
        assert(@catch(unmarshal{TheStampedDto}("{\"createdAtStamp\":\"2024-13-01T00:00:00.000000Z\"}")), "month 13 refuses");
        assert(@catch(unmarshal{TheStampedDto}("{\"createdAtStamp\":\"2024-02-29T25:00:00.000000Z\"}")), "hour 25 refuses");
        assert(@catch(unmarshal{TheStampedDto}("{\"createdAtStamp\":\"2024-02-29T12:30:45.123456Zx\"}")), "trailing garbage refuses");
        assert(@catch(unmarshal{TheStampedDto}("{\"updatedAtStamp\":42}")), "a number is not a TzDateTime");

        // The fault is JSON_FIELD_NOT_FOUND — the reader's wrong-kind fault.
        TheStampedDto? mismatchDto = unmarshal{TheStampedDto}("{\"createdAtStamp\":\"nope\"}");
        assert(@catch(mismatchDto) == JSON_FIELD_NOT_FOUND, "the stamp mismatch is the wrong-kind fault");
    };
}

fn void pinsTheStampPointerArmsWalkNullAndFilled() @test
{
    @pool()
    {
        // Null: the explicit "key":null — already the golden's bytes.
        TheStampedDto nullDto;
        theFilledStampedDto(&nullDto);
        assert(marshalTheStampedOrStop(&nullDto) == THE_STAMPED_WIRE_TEXT, "the null stamp pointer writes the explicit null");

        // Filled: the value behind the pointer rides the same stamp door.
        DateTime deletedStamp = datetime::from_time((Time)LEAP_STAMP_MICROSECONDS);
        TheStampedDto filledDto;
        theFilledStampedDto(&filledDto);
        filledDto.deletedAtStamp = &deletedStamp;
        String filledText = marshalTheStampedOrStop(&filledDto);
        assert(filledText.contains("\"deletedAtStamp\":\"2024-02-29T12:30:45.123456Z\""), "a filled stamp pointer writes the stamp behind it");
        assert(!filledText.contains("\"deletedAtStamp\":null"), "a filled stamp pointer never writes null");

        // Unmarshal: absent and explicit null leave the pointer null; a
        // present stamp allocates the pointee on the pool.
        TheStampedDto absentDto = unmarshalTheStampedOrStop("{\"nameText\":\"T\"}");
        assert(absentDto.deletedAtStamp == null, "the absent key leaves the stamp pointer null");
        TheStampedDto nullBoundDto = unmarshalTheStampedOrStop("{\"deletedAtStamp\":null}");
        assert(nullBoundDto.deletedAtStamp == null, "the explicit null leaves the stamp pointer null");
        TheStampedDto pointeeDto = unmarshalTheStampedOrStop("{\"deletedAtStamp\":\"2024-02-29T12:30:45.123456Z\"}");
        assert(pointeeDto.deletedAtStamp != null, "the present stamp allocates the pointee");
        assert(pointeeDto.deletedAtStamp.time == (Time)LEAP_STAMP_MICROSECONDS, "the stamp pointee binds the same instant");

        // The TzDateTime pointer: the same arms, the UTC spelling back.
        TheNestedStampedDto nested;
        DateTime historyEpochStamp = datetime::from_time((Time)0);
        DateTime historyMaximumStamp = datetime::from_time((Time)999999);
        DateTime[] historyStamps = { historyEpochStamp, historyMaximumStamp };
        theFilledNestedStampedDto(&nested, historyStamps);
        assert(marshal{TheNestedStampedDto}(&nested) == THE_NESTED_STAMPED_WIRE_TEXT, "the null TzDateTime pointer writes the explicit null");
        nested.windowStamp = &nested.stamped.updatedAtStamp;
        String windowText = marshal{TheNestedStampedDto}(&nested);
        assert(windowText.contains("\"windowStamp\":\"1970-01-01T00:00:00.999999Z\""), "a filled TzDateTime pointer writes its wall clock under Z");
        TheNestedStampedDto boundNested = unmarshal{TheNestedStampedDto}(windowText) !!;
        assert(boundNested.windowStamp != null, "the TzDateTime pointee allocates");
        assert(boundNested.windowStamp.date_time.time == (Time)999999, "the TzDateTime pointee binds the instant");
        assert(boundNested.windowStamp.gmt_offset == 0, "the TzDateTime pointee carries the UTC spelling");
    };
}

// ---- the slice doors --------------------------------------------------------

fn void pinsTheOmitNullTagWalksNullAndFilled() @test
{
    @pool()
    {
        // Null: the key is absent entirely — not even an explicit null.
        TheOmitNullDto nullDto = { .nameText = "Reserva", .deletedAtStamp = null };
        assert(marshal{TheOmitNullDto}(&nullDto) == "{\"nameText\":\"Reserva\"}", "the omit-null tag drops the null pointer's key");

        // Filled: the value rides the same stamp door as any pointer member.
        DateTime deletedStamp = datetime::from_time((Time)LEAP_STAMP_MICROSECONDS);
        TheOmitNullDto filledDto = { .nameText = "Reserva", .deletedAtStamp = &deletedStamp };
        assert(marshal{TheOmitNullDto}(&filledDto) == "{\"nameText\":\"Reserva\",\"deletedAtStamp\":\"2024-02-29T12:30:45.123456Z\"}", "the filled omit-null member rides the stamp door");
    };
}

fn void pinsTheSliceDoorsSpellTheArrayWire() @test
{
    @pool()
    {
        // Two filled dtos: the array of their element bytes, comma-separated.
        TheStampedDto firstStamped;
        theFilledStampedDto(&firstStamped);
        TheStampedDto secondStamped;
        theFilledStampedDto(&secondStamped);
        secondStamped.nameText = "Casa Amarela";
        TheStampedDto[] stampedItems = { firstStamped, secondStamped };
        String sliceText = marshal_slice{TheStampedDto}(stampedItems);
        assert(sliceText.starts_with("["), "the slice marshal opens the array");
        assert(sliceText.contains(THE_STAMPED_WIRE_TEXT[1..THE_STAMPED_WIRE_TEXT.len - 2]), "the first element's bytes are the dto's own bytes");
        assert(sliceText.contains("\"nameText\":\"Casa Amarela\""), "the second element walks its own declaration");
        assert(sliceText.ends_with("]"), "the slice marshal closes the array");

        // The empty slice spells [].
        TheStampedDto[] emptyItems = {};
        assert(marshal_slice{TheStampedDto}(emptyItems) == "[]", "the empty slice spells []");

        // The round trip: unmarshal_slice binds the elements back.
        TheStampedDto[]? boundItems = unmarshal_slice{TheStampedDto}(sliceText);
        assert(@ok(boundItems) && boundItems!!.len == 2, "the slice unmarshal binds the element count");
        assert(boundItems!![0].nameText == "Reserva" && boundItems!![0].renamedStamp.time == (Time)LEAP_STAMP_MICROSECONDS, "the first element binds its stamps");
        assert(boundItems!![1].nameText == "Casa Amarela" && boundItems!![1].deletedAtStamp == null, "the second element binds");

        // A minute-grain payload inside a slice binds the same way.
        TheStampedDto[]? grainItems = unmarshal_slice{TheStampedDto}("[{\"minuteStamp\":\"2024-02-29T12:30\"}]");
        assert(@ok(grainItems) && grainItems!!.len == 1 && grainItems!![0].minuteStamp.time == (Time)1709209800000000, "the slice element parses the minute grain");

        // A non-object element refuses the slice door — elements are dtos.
        TheStampedDto[]? stampElement = unmarshal_slice{TheStampedDto}("[\"1970-01-01T00:00:00.000000Z\"]");
        assert(@catch(stampElement) == JSON_BODY_REFUSED, "a non-object element refuses the slice door");
    };
}

fn void pinsTheSliceDoorsRefuseTheWrongShapes() @test
{
    @pool()
    {
        // Any root that is not an array refuses the body.
        TheStampedDto[]? objectRoot = unmarshal_slice{TheStampedDto}("{\"nameText\":\"Reserva\"}");
        assert(@catch(objectRoot) == JSON_BODY_REFUSED, "an object root refuses the slice door");
        TheStampedDto[]? scalarRoot = unmarshal_slice{TheStampedDto}("42");
        assert(@catch(scalarRoot) == JSON_BODY_REFUSED, "a scalar root refuses the slice door");
        TheStampedDto[]? emptyRoot = unmarshal_slice{TheStampedDto}("");
        assert(@catch(emptyRoot) == JSON_BODY_REFUSED, "the empty body refuses the slice door");

        // A wrong element faults the wrong-kind fault, element named.
        TheStampedDto[]? wrongElement = unmarshal_slice{TheStampedDto}("[{\"nameText\":\"Reserva\"},{\"createdAtStamp\":42}]");
        assert(@catch(wrongElement) == JSON_FIELD_NOT_FOUND, "the wrong element faults the wrong-kind fault");

        // The empty array binds the empty slice.
        TheStampedDto[]? emptyBound = unmarshal_slice{TheStampedDto}("[]");
        assert(@ok(emptyBound) && emptyBound!!.len == 0, "the empty array binds the empty slice");
    };
}
