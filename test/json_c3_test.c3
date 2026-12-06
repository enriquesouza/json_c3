module json_c3;

import std::collections;
import std::io;
import std::time;
import std::time::datetime;

struct TheLocationDto
{
    String cityText;
    int zipNumber;
}

struct TheListingDto
{
    String titleText;
    int roomCount;
    double nightlyPrice;
    bool isActiveFlag;
    String* noteText;
    TheLocationDto location;
    String[] photoUrlTexts;
    String internalNoteText @JsonSkip;
    String contractIdText @JsonName("contract_id");
    uint viewCount;
}

struct TheBookingDto
{
    String guestNameText @JsonName("guest");
    String auditText @JsonSkip;
    int nightsCount;
}

struct TheStampedDto
{
    String nameText;
    DateTime createdAtStamp;
    TzDateTime updatedAtStamp;
    DateTime minuteStamp @JsonDtFormat("minutes");
    DateTime* deletedAtStamp;
}

struct TheCollectionsDto
{
    List{long} numbers;
    List{TheBookingDto} bookings;
    SortedMap{String, long} sortedMarks;
    HashMap{String, bool} flags;
    Object* extraDocument;
}

struct ThePresenceDto
{
    double* miles @JsonOmitNull;
    String* result @JsonRaw;
}

alias TheBookingList = List{TheBookingDto};

const String THE_LISTING_WIRE_TEXT = "{\"titleText\":\"Casa Azul\",\"roomCount\":3,\"nightlyPrice\":450.5,\"isActiveFlag\":true,\"noteText\":null,\"location\":{\"cityText\":\"Florianopolis\",\"zipNumber\":88015},\"photoUrlTexts\":[\"a.jpg\",\"b.jpg\"],\"contract_id\":\"CT-12\",\"viewCount\":12}";

const String THE_STAMPED_WIRE_TEXT = "{\"nameText\":\"Reserva\",\"createdAtStamp\":\"1970-01-01T00:00:00.000000Z\",\"updatedAtStamp\":\"1970-01-01T00:00:00.999999Z\",\"minuteStamp\":\"2024-02-29 12:30\",\"deletedAtStamp\":null}";

const long LEAP_STAMP_MICROSECONDS = 1709209845123456;

fn void fillTheListing(TheListingDto* listing, String[] photoUrlTexts) @private
{
    TheLocationDto location = { .cityText = "Florianopolis", .zipNumber = 88015 };
    *listing = {
        .titleText = "Casa Azul",
        .roomCount = 3,
        .nightlyPrice = 450.5,
        .isActiveFlag = true,
        .noteText = null,
        .location = location,
        .photoUrlTexts = photoUrlTexts,
        .internalNoteText = "never publish",
        .contractIdText = "CT-12",
        .viewCount = 12,
    };
}

fn Dto bindOrStop(String payloadText) <Dto> @private
{
    Dto? boundDto = fromJson{Dto}(payloadText);
    if (@catch(boundDto))
    {
        io::printn(payloadText);
        unreachable("the payload should have bound");
    }
    return boundDto!!;
}

fn String buildTheNestedText(int nestingDepth) @private
{
    DString nestedText = dstring::temp();
    for (int nestingIndex = 0; nestingIndex < nestingDepth; nestingIndex += 1)
    {
        nestedText.append("[");
    }
    for (int nestingIndex = 0; nestingIndex < nestingDepth; nestingIndex += 1)
    {
        nestedText.append("]");
    }
    return nestedText.str_view();
}

fn void pinsTheWireOrderIsTheDeclarationOrder() @test
{
    @pool()
    {
        String[2] photoUrlTexts = { "a.jpg", "b.jpg" };
        TheListingDto listing;
        fillTheListing(&listing, photoUrlTexts[..]);
        assert(toJson{TheListingDto}(&listing) == THE_LISTING_WIRE_TEXT, "the wire order is the declaration order, byte for byte");
    };
}

fn void pinsThePointerMemberWritesNullAndFilled() @test
{
    @pool()
    {
        String[2] photoUrlTexts = { "a.jpg", "b.jpg" };
        TheListingDto listing;
        fillTheListing(&listing, photoUrlTexts[..]);
        assert(toJson{TheListingDto}(&listing).contains("\"noteText\":null"), "a null pointer member writes the explicit null");
        String noteText = "handover at 3pm";
        listing.noteText = &noteText;
        String filledText = toJson{TheListingDto}(&listing);
        assert(filledText.contains("\"noteText\":\"handover at 3pm\""), "a filled pointer member writes the value behind it");
        assert(!filledText.contains("\"noteText\":null"), "a filled pointer member never writes null");
    };
}

fn void pinsTheEscapeTableIsSerdeExact() @test
{
    @pool()
    {
        TheListingDto listing;
        fillTheListing(&listing, {});
        listing.titleText = "a\"b\\c\bd";
        listing.location.cityText = "S\bt \"Velha\"";
        String[1] photoUrlTexts = { "café.jpg" };
        listing.photoUrlTexts = photoUrlTexts[..];
        String wireText = toJson{TheListingDto}(&listing);
        assert(wireText.contains("\"titleText\":\"a\\\"b\\\\c\\bd\""), "the title escapes through the serde-exact table");
        assert(wireText.contains("\"cityText\":\"S\\bt \\\"Velha\\\"\""), "the nested string escapes the same way");
        assert(wireText.contains("\"photoUrlTexts\":[\"café.jpg\""), "the UTF-8 multibyte run passes through untouched");
        listing.titleText = "\u0001\u001f";
        assert(toJson{TheListingDto}(&listing).contains("\"titleText\":\"\\u0001\\u001f\""), "the control bytes spell the lowercase hex escapes");
    };
}

fn void pinsZeroFalseAndEmptyAreValues() @test
{
    @pool()
    {
        TheListingDto listing;
        fillTheListing(&listing, {});
        listing.titleText = "";
        listing.roomCount = 0;
        listing.nightlyPrice = 0.0;
        listing.isActiveFlag = false;
        listing.contractIdText = "";
        String wireText = toJson{TheListingDto}(&listing);
        assert(wireText.contains("\"titleText\":\"\""), "the empty text is a value");
        assert(wireText.contains("\"roomCount\":0"), "zero is a value");
        assert(wireText.contains("\"nightlyPrice\":0"), "0.0 prints without the ryu .0");
        assert(wireText.contains("\"isActiveFlag\":false"), "false is a value");
        assert(wireText.contains("\"photoUrlTexts\":[]"), "the empty slice writes []");
        assert(wireText.contains("\"contract_id\":\"\""), "the renamed key spells the tag");
    };
}

fn void pinsTheAttrmacroTagsWalkTheSameWire() @test
{
    @pool()
    {
        TheBookingDto booking = { .guestNameText = "Bia", .auditText = "never", .nightsCount = 2 };
        assert(toJson{TheBookingDto}(&booking) == "{\"guest\":\"Bia\",\"nightsCount\":2}", "the rename and skip tags spell the declared keys only");
    };
}

fn void pinsTheDoubleDoor() @test
{
    @pool()
    {
        TheListingDto listing;
        fillTheListing(&listing, {});
        listing.nightlyPrice = 1.0;
        assert(toJson{TheListingDto}(&listing).contains("\"nightlyPrice\":1,"), "1.0 prints without the ryu .0");
        listing.nightlyPrice = 1e20;
        assert(toJson{TheListingDto}(&listing).contains("\"nightlyPrice\":1e+20,"), "huge magnitudes print exponent text");
        listing.nightlyPrice = 12.5;
        assert(toJson{TheListingDto}(&listing).contains("\"nightlyPrice\":12.5,"), "the fractional price prints shortest");
        listing.nightlyPrice = 0.0 / 0.0;
        assert(toJson{TheListingDto}(&listing).contains("\"nightlyPrice\":null,"), "nan travels as null, exactly like serde_json");
    };
}

fn void pinsTheRoundTripRestoresTheDto() @test
{
    @pool()
    {
        TheListingDto boundListing = bindOrStop{TheListingDto}(THE_LISTING_WIRE_TEXT);
        assert(boundListing.titleText == "Casa Azul", "the title binds");
        assert(boundListing.roomCount == 3, "the room count binds");
        assert(boundListing.nightlyPrice == 450.5, "the nightly price binds");
        assert(boundListing.isActiveFlag, "the active flag binds");
        assert(boundListing.noteText == null, "the explicit null leaves the pointer null");
        assert(boundListing.location.cityText == "Florianopolis", "the nested city binds");
        assert(boundListing.location.zipNumber == 88015, "the nested zip binds");
        assert(boundListing.photoUrlTexts.len == 2, "the array length binds");
        assert(boundListing.photoUrlTexts[0] == "a.jpg" && boundListing.photoUrlTexts[1] == "b.jpg", "the array elements bind");
        assert(boundListing.contractIdText == "CT-12", "the renamed key binds into the declared member");
        assert(boundListing.viewCount == 12, "the unsigned member binds");
        assert(toJson{TheListingDto}(&boundListing) == THE_LISTING_WIRE_TEXT, "the round trip is byte-exact");
    };
}

fn void pinsTheAbsentAndNullKeys() @test
{
    @pool()
    {
        TheListingDto absentListing = bindOrStop{TheListingDto}("{\"titleText\":\"T\",\"contract_id\":\"CT\"}");
        assert(absentListing.noteText == null, "the absent key leaves the pointer null");
        assert(absentListing.titleText == "T", "the bound member binds");
        assert(absentListing.roomCount == 0, "the absent number reads zero");
        assert(absentListing.nightlyPrice == 0.0, "the absent double reads zero");
        assert(absentListing.isActiveFlag == false, "the absent bool reads false");
        assert(absentListing.location.cityText.len == 0, "the absent nested dto reads zero");
        assert(absentListing.photoUrlTexts.len == 0, "the absent array reads empty");
        assert(absentListing.internalNoteText.len == 0, "the skipped member never reads");
        assert(absentListing.contractIdText == "CT", "the renamed key binds");
        TheListingDto nullListing = bindOrStop{TheListingDto}("{\"noteText\":null}");
        assert(nullListing.noteText == null, "the explicit null leaves the pointer null");
        TheListingDto filledListing = bindOrStop{TheListingDto}("{\"noteText\":\"late check-in\"}");
        assert(filledListing.noteText != null, "the present key allocates the pointee");
        assert(*filledListing.noteText == "late check-in", "the pointee binds");
        TheBookingDto booking = bindOrStop{TheBookingDto}("{\"guest\":\"Bia\",\"nightsCount\":2,\"other\":1}");
        assert(booking.guestNameText == "Bia", "the renamed key binds");
        assert(booking.nightsCount == 2, "the plain key binds");
        assert(booking.auditText.len == 0, "the skipped member never reads");
        assert(toJson{TheBookingDto}(&booking) == "{\"guest\":\"Bia\",\"nightsCount\":2}", "unknown payload keys are ignored");
    };
}

fn void pinsTheTypeMismatchFaults() @test
{
    @pool()
    {
        assert(@catch(fromJson{TheListingDto}("{\"roomCount\":\"three\"}")) == JSON_FIELD_NOT_FOUND, "a text is not a number");
        assert(@catch(fromJson{TheListingDto}("{\"roomCount\":true}")) == JSON_FIELD_NOT_FOUND, "a boolean is not a number");
        assert(@catch(fromJson{TheListingDto}("{\"titleText\":12}")) == JSON_FIELD_NOT_FOUND, "a number is not a text");
        assert(@catch(fromJson{TheListingDto}("{\"isActiveFlag\":1}")) == JSON_FIELD_NOT_FOUND, "a number is not a boolean");
        assert(@catch(fromJson{TheListingDto}("{\"isActiveFlag\":\"true\"}")) == JSON_FIELD_NOT_FOUND, "a text is not a boolean");
        assert(@catch(fromJson{TheListingDto}("{\"nightlyPrice\":null}")) == JSON_FIELD_NOT_FOUND, "null is not a value member");
        assert(@catch(fromJson{TheListingDto}("{\"viewCount\":-1}")) == JSON_FIELD_NOT_FOUND, "a negative whole number is not an unsigned member");
        assert(@catch(fromJson{TheListingDto}("{\"location\":\"city\"}")) == JSON_FIELD_NOT_FOUND, "a text is not a nested dto");
        assert(@catch(fromJson{TheListingDto}("{\"photoUrlTexts\":[\"a.jpg\",42]}")) == JSON_FIELD_NOT_FOUND, "a wrong array element faults");
        assert(@catch(fromJson{TheListingDto}("{\"noteText\":3}")) == JSON_FIELD_NOT_FOUND, "a number is not a string pointee");
    };
}

fn void pinsTheFloatMembersAcceptWholeNumbers() @test
{
    @pool()
    {
        assert(bindOrStop{TheListingDto}("{\"nightlyPrice\":450}").nightlyPrice == 450.0, "the whole number reads as the same double");
    };
}

fn void pinsTheRefusedBodies() @test
{
    @pool()
    {
        assert(@catch(fromJson{TheListingDto}("")) == JSON_BODY_REFUSED, "the empty body refuses");
        assert(@catch(fromJson{TheListingDto}("{\"titleText\":")) == JSON_BODY_REFUSED, "the malformed body refuses");
        assert(@catch(fromJson{TheListingDto}("[1,2]")) == JSON_BODY_REFUSED, "an array root refuses a struct dto");
        assert(@catch(fromJson{TheListingDto}("{\"titleText\":\"a\"} // comment")) == JSON_BODY_REFUSED, "the strict flavor refuses comments");
        assert(@catch(fromJson{TheListingDto}("{\"a\":1,}")) == JSON_BODY_REFUSED, "the strict flavor refuses trailing commas");
    };
}

fn void pinsTheDepthLaw() @test
{
    @pool()
    {
        assert(checkIfTheTextIsAJsonValue(buildTheNestedText(127)), "depth 127 parses, the serde recursion limit");
        assert(!checkIfTheTextIsAJsonValue(buildTheNestedText(128)), "depth 128 refuses");
        assert(!checkIfTheTextIsAJsonValue("{]"), "unbalanced brackets refuse");
    };
}

fn void pinsTheSliceDoors() @test
{
    @pool()
    {
        TheBookingDto[2] bookings = { { .guestNameText = "Ana", .nightsCount = 4 }, { .guestNameText = "Bia", .nightsCount = 2 } };
        TheBookingDto[] bookingView = bookings[..];
        assert(toJson{TheBookingDto[]}(&bookingView) == "[{\"guest\":\"Ana\",\"nightsCount\":4},{\"guest\":\"Bia\",\"nightsCount\":2}]", "the slice spells the array wire");
        TheBookingDto[] emptyView = {};
        assert(toJson{TheBookingDto[]}(&emptyView) == "[]", "the empty slice spells []");
        assert(toJson{TheBookingDto[2]}(&bookings) == "[{\"guest\":\"Ana\",\"nightsCount\":4},{\"guest\":\"Bia\",\"nightsCount\":2}]", "the fixed array spells the array wire");
        TheBookingDto[] boundView = bindOrStop{TheBookingDto[]}("[{\"guest\":\"Ana\",\"nightsCount\":4},{\"guest\":\"Bia\",\"nightsCount\":2}]");
        assert(boundView.len == 2, "the top-level array binds");
        assert(boundView[1].guestNameText == "Bia", "the top-level array elements bind");
        assert(toJson{TheBookingDto[]}(&boundView) == "[{\"guest\":\"Ana\",\"nightsCount\":4},{\"guest\":\"Bia\",\"nightsCount\":2}]", "the slice round trip is byte-exact");
        assert(@catch(fromJson{TheBookingDto[]}("{\"guest\":\"Ana\"}")) == JSON_FIELD_NOT_FOUND, "an object root refuses an array dto");
        assert(@catch(fromJson{TheBookingDto[]}("[{\"guest\":1}]")) == JSON_FIELD_NOT_FOUND, "a wrong element faults");
    };
}

fn void pinsTheListDoors() @test
{
    @pool()
    {
        TheBookingList bookings = { .allocator = tmem };
        bookings.push({ .guestNameText = "Ana", .nightsCount = 4 });
        assert(toJson{TheBookingList}(&bookings) == "[{\"guest\":\"Ana\",\"nightsCount\":4}]", "the list spells the array wire");
        TheBookingList emptyBookings = { .allocator = tmem };
        assert(toJson{TheBookingList}(&emptyBookings) == "[]", "the empty list spells []");
        TheBookingList boundList = bindOrStop{TheBookingList}("[{\"guest\":\"Bia\",\"nightsCount\":2}]");
        assert(boundList.len() == 1, "the top-level list binds");
        assert(boundList[0].guestNameText == "Bia", "the top-level list element binds");
    };
}

fn void pinsTheCollectionsMembers() @test
{
    @pool()
    {
        TheCollectionsDto collections = {
            .numbers = { .allocator = tmem },
            .bookings = { .allocator = tmem },
        };
        collections.sortedMarks.tinit();
        collections.flags.tinit();
        collections.numbers.push(3);
        collections.numbers.push(11);
        collections.bookings.push({ .guestNameText = "Ana", .nightsCount = 4 });
        collections.sortedMarks.set("zeta", 2);
        collections.sortedMarks.set("alpha", 1);
        collections.flags.set("wifi", true);
        String wireText = toJson{TheCollectionsDto}(&collections);
        assert(wireText.contains("\"numbers\":[3,11]"), "the number list spells its array");
        assert(wireText.contains("\"bookings\":[{\"guest\":\"Ana\",\"nightsCount\":4}]"), "the dto list spells its array of objects");
        assert(wireText.contains("\"sortedMarks\":{\"alpha\":1,\"zeta\":2}"), "the sorted map spells its keys in order");
        assert(wireText.contains("\"flags\":{\"wifi\":true}"), "the hash map spells its entry");
        assert(wireText.contains("\"extraDocument\":null"), "the absent document pointer spells null");
        Object*? parsedDocument = parseDocument("{\"any\":[1,true,\"x\"]}");
        collections.extraDocument = parsedDocument!!;
        assert(toJson{TheCollectionsDto}(&collections).contains("\"extraDocument\":{\"any\":[1,true,\"x\"]}"), "the document pointer re-emits its DOM verbatim");
        TheCollectionsDto boundCollections = bindOrStop{TheCollectionsDto}("{\"numbers\":[3,11],\"bookings\":[{\"guest\":\"Bia\",\"nightsCount\":2}],\"sortedMarks\":{\"alpha\":1},\"flags\":{\"wifi\":true},\"extraDocument\":{\"any\":null}}");
        assert(boundCollections.numbers.len() == 2, "the number list binds");
        assert(boundCollections.numbers[1] == 11, "the number list elements bind");
        assert(boundCollections.bookings.len() == 1, "the dto list binds");
        assert(boundCollections.bookings[0].guestNameText == "Bia", "the dto list element binds");
        assert(boundCollections.sortedMarks.get("alpha") ?? 0 == 1, "the sorted map binds");
        assert(boundCollections.flags.get("wifi") ?? false, "the hash map binds");
        assert(boundCollections.extraDocument != null, "the document pointer binds");
        assert(@catch(fromJson{TheCollectionsDto}("{\"numbers\":5}")) == JSON_FIELD_NOT_FOUND, "a number is not a list");
        assert(@catch(fromJson{TheCollectionsDto}("{\"flags\":[1]}")) == JSON_FIELD_NOT_FOUND, "an array is not a dynamic object");
    };
}

fn void pinsThePresenceTags() @test
{
    @pool()
    {
        ThePresenceDto absent = { .miles = null, .result = null };
        assert(toJson{ThePresenceDto}(&absent) == "{\"result\":null}", "the omitted null member drops its key and the raw null member spells null");
        double miles = 12.5;
        absent.miles = &miles;
        assert(toJson{ThePresenceDto}(&absent) == "{\"miles\":12.5,\"result\":null}", "the filled omitted member walks back in");
        String resultText = "{\"ok\":true}";
        absent.result = &resultText;
        assert(toJson{ThePresenceDto}(&absent) == "{\"miles\":12.5,\"result\":{\"ok\":true}}", "the raw member embeds its text verbatim");
        String emptyText = "";
        absent.result = &emptyText;
        assert(toJson{ThePresenceDto}(&absent) == "{\"miles\":12.5}", "the empty raw fragment writes nothing");
        ThePresenceDto bound = bindOrStop{ThePresenceDto}("{\"miles\":12.5,\"result\":{\"ok\":true}}");
        assert(*bound.miles == 12.5, "the pointer member binds");
        assert(*bound.result == "{\"ok\":true}", "the raw member binds its embedded value back into text");
        assert(toJson{ThePresenceDto}(&bound) == "{\"miles\":12.5,\"result\":{\"ok\":true}}", "the raw round trip is byte-exact");
        ThePresenceDto nullBound = bindOrStop{ThePresenceDto}("{\"result\":null}");
        assert(nullBound.result == null, "an embedded null leaves the raw pointer null");
        ThePresenceDto arrayBound = bindOrStop{ThePresenceDto}("{\"result\":[1,{\"a\":null}]}");
        assert(*arrayBound.result == "[1,{\"a\":null}]", "an embedded array binds back into its compact text");
    };
}

fn void pinsTheStampArms() @test
{
    @pool()
    {
        TheStampedDto stamped = {
            .nameText = "Reserva",
            .createdAtStamp = datetime::from_time((Time)0),
            .updatedAtStamp = datetime::from_time_tz((Time)999999, 0),
            .minuteStamp = datetime::from_time((Time)1709209800000000),
            .deletedAtStamp = null,
        };
        assert(toJson{TheStampedDto}(&stamped) == THE_STAMPED_WIRE_TEXT, "the stamps render the declaration goldens");
        DateTime leapStamp = datetime::from_time((Time)LEAP_STAMP_MICROSECONDS);
        stamped.deletedAtStamp = &leapStamp;
        assert(toJson{TheStampedDto}(&stamped).contains("\"deletedAtStamp\":\"2024-02-29T12:30:45.123456Z\""), "the leap day renders the civil date the instant spells");
        TheStampedDto boundDto = bindOrStop{TheStampedDto}(THE_STAMPED_WIRE_TEXT);
        assert(boundDto.nameText == "Reserva", "the text member binds beside the stamps");
        assert(boundDto.createdAtStamp.time == (Time)0, "the epoch anchor binds as zero");
        assert(boundDto.updatedAtStamp.date_time.time == (Time)999999, "the maximum-microseconds anchor binds");
        assert(boundDto.updatedAtStamp.gmt_offset == 0, "the parsed TzDateTime carries the UTC spelling");
        assert(boundDto.minuteStamp.time == (Time)1709209800000000, "the minute-grain text binds its own minute precision");
        assert(boundDto.deletedAtStamp == null, "the null stamp pointer stays null");
        assert(toJson{TheStampedDto}(&boundDto) == THE_STAMPED_WIRE_TEXT, "the stamp round trip is byte-exact");
    };
}

fn void pinsTheStampParseShapes() @test
{
    @pool()
    {
        assert(bindOrStop{TheStampedDto}("{\"createdAtStamp\":\"1970-01-01T00:00:00.999999Z\"}").createdAtStamp.time == (Time)999999, "the maximum microseconds parse");
        assert(bindOrStop{TheStampedDto}("{\"createdAtStamp\":\"1969-12-31T23:59:59.999999Z\"}").createdAtStamp.time == (Time)-1, "the pre-epoch text parses to the negative instant");
        assert(bindOrStop{TheStampedDto}("{\"createdAtStamp\":\"2024-02-29T12:30:45.123456Z\"}").createdAtStamp.time == (Time)LEAP_STAMP_MICROSECONDS, "the leap-day text parses to the constant");
        assert(bindOrStop{TheStampedDto}("{\"createdAtStamp\":\"2024-02-29\"}").createdAtStamp.time == (Time)1709164800000000, "the date-only shape parses as midnight");
        assert(bindOrStop{TheStampedDto}("{\"createdAtStamp\":\"2024-02-29 12:30\"}").createdAtStamp.time == (Time)1709209800000000, "the minute-grain shape parses with zero seconds");
        assert(bindOrStop{TheStampedDto}("{\"createdAtStamp\":\"2024-02-29 12:30:45.123456Z\"}").createdAtStamp.time == (Time)LEAP_STAMP_MICROSECONDS, "the space separator parses like the conversor's");
        assert(bindOrStop{TheStampedDto}("{\"createdAtStamp\":\"2024-02-29T12:30:45+02:00\"}").createdAtStamp.time == (Time)1709202645000000, "the offset shape shifts to the instant");
        assert(bindOrStop{TheStampedDto}("{\"createdAtStamp\":\"2024-02-29T12:30:45.1234Z\"}").createdAtStamp.time == (Time)1709209845123400, "a short fraction right-pads the way the conversor pads");
        assert(@catch(fromJson{TheStampedDto}("{\"createdAtStamp\":42}")) == JSON_FIELD_NOT_FOUND, "a number is not a stamp");
        assert(@catch(fromJson{TheStampedDto}("{\"createdAtStamp\":null}")) == JSON_FIELD_NOT_FOUND, "null is not a value stamp member");
        assert(@catch(fromJson{TheStampedDto}("{\"createdAtStamp\":\"nope\"}")) == JSON_FIELD_NOT_FOUND, "a non-stamp text refuses");
        assert(@catch(fromJson{TheStampedDto}("{\"createdAtStamp\":\"2024-13-01T00:00:00.000000Z\"}")) == JSON_FIELD_NOT_FOUND, "month 13 refuses");
        assert(@catch(fromJson{TheStampedDto}("{\"createdAtStamp\":\"2024-02-29T25:00:00.000000Z\"}")) == JSON_FIELD_NOT_FOUND, "hour 25 refuses");
        assert(@catch(fromJson{TheStampedDto}("{\"createdAtStamp\":\"2024-02-29T12:30:45.123456Zx\"}")) == JSON_FIELD_NOT_FOUND, "trailing garbage refuses");
        assert(@catch(fromJson{TheStampedDto}("{\"updatedAtStamp\":42}")) == JSON_FIELD_NOT_FOUND, "a number is not a TzDateTime");
    };
}

fn void pinsTheDayFirstStampArm() @test
{
    @pool()
    {
        TheStampedDto isoBound = bindOrStop{TheStampedDto}("{\"createdAtStamp\":\"2026-03-10T15:20:00Z\"}");
        TheStampedDto dayFirstBound = bindOrStop{TheStampedDto}("{\"createdAtStamp\":\"10/03/2026 15:20\"}");
        assert(dayFirstBound.createdAtStamp.time == isoBound.createdAtStamp.time, "the day-first minute text binds the ISO twin's instant");
        assert(dayFirstBound.createdAtStamp.time == (Time)1773156000000000, "the day-first text lands on the pinned epoch");
        TheStampedDto singleDigitDayBound = bindOrStop{TheStampedDto}("{\"createdAtStamp\":\"10/3/2026 15:20\"}");
        assert(singleDigitDayBound.createdAtStamp.time == isoBound.createdAtStamp.time, "a one-digit day and month bind the same instant");
        TheStampedDto zuluBound = bindOrStop{TheStampedDto}("{\"createdAtStamp\":\"10/03/2026 15:20Z\"}");
        assert(zuluBound.createdAtStamp.time == isoBound.createdAtStamp.time, "the single trailing Z binds the same instant");
        assert(@catch(fromJson{TheStampedDto}("{\"createdAtStamp\":\"10/03/2026 15:20:30Z\"}")) == JSON_FIELD_NOT_FOUND, "the day-first grammar is minutes-only: seconds refuse");
        assert(@catch(fromJson{TheStampedDto}("{\"createdAtStamp\":\"10/03/2026 15:20:60\"}")) == JSON_FIELD_NOT_FOUND, "the day-first grammar is minutes-only: a leap second refuses");
        TheStampedDto tzBoundDto = bindOrStop{TheStampedDto}("{\"updatedAtStamp\":\"10/03/2026 15:20\"}");
        assert(tzBoundDto.updatedAtStamp.time == isoBound.createdAtStamp.time, "the TzDateTime arm binds the day-first text to the same instant");
        assert(tzBoundDto.updatedAtStamp.gmt_offset == 0, "the TzDateTime arm binds the day-first text as UTC");
        assert(@catch(fromJson{TheStampedDto}("{\"createdAtStamp\":\"10/03/2026\"}")) == JSON_FIELD_NOT_FOUND, "a date-only day-first text refuses");
        assert(@catch(fromJson{TheStampedDto}("{\"createdAtStamp\":\"31/02/2026 10:00\"}")) == JSON_FIELD_NOT_FOUND, "february 31 refuses");
        assert(@catch(fromJson{TheStampedDto}("{\"createdAtStamp\":\"29/02/2025 10:00\"}")) == JSON_FIELD_NOT_FOUND, "february 29 of a common year refuses");
        assert(@catch(fromJson{TheStampedDto}("{\"createdAtStamp\":\"13/13/2026 10:00\"}")) == JSON_FIELD_NOT_FOUND, "month 13 refuses");
        assert(@catch(fromJson{TheStampedDto}("{\"createdAtStamp\":\"10/03/2026 24:00\"}")) == JSON_FIELD_NOT_FOUND, "hour 24 refuses");
        assert(@catch(fromJson{TheStampedDto}("{\"createdAtStamp\":\"10/03/2026 15:20:30.5\"}")) == JSON_FIELD_NOT_FOUND, "a fraction refuses");
        assert(@catch(fromJson{TheStampedDto}("{\"createdAtStamp\":\"10/03/2026 15:20:30.5Z\"}")) == JSON_FIELD_NOT_FOUND, "a fraction refuses before the trailing Z");
        assert(@catch(fromJson{TheStampedDto}("{\"createdAtStamp\":\"10/03/2026 15:20+02:00\"}")) == JSON_FIELD_NOT_FOUND, "an offset refuses");
    };
}

fn void pinsTheDocumentDoors() @test
{
    @pool()
    {
        assert(canonicalize("{\"b\":1,\"a\":{\"z\":true,\"y\":[3,1.5,\"q\\\"x\"]}}")!! == "{\"a\":{\"y\":[3,1.5,\"q\\\"x\"],\"z\":true},\"b\":1}", "canonicalize sorts every object's keys bytewise and compacts");
        assert(canonicalize(" {\"n\" : null , \"t\" : \"é\" } ")!! == "{\"n\":null,\"t\":\"é\"}", "canonicalize drops the whitespace and keeps the UTF-8 run");
        assert(canonicalize("[]")!! == "[]", "an empty array canonicalizes");
        assert(canonicalize("{}")!! == "{}", "an empty object canonicalizes");
        assert(@catch(canonicalize("{\"a\":")) == JSON_BODY_REFUSED, "the malformed text refuses");
        Object*? parsedDocument = parseDocument("{\"token\":\"secret\",\"keep\":1}");
        Object* redactedDocument = withoutKeys(parsedDocument!!, { "token" });
        assert(toJson{Object*}(&redactedDocument) == "{\"keep\":1}", "the redaction drops the named keys and keeps the rest");
        long[] numbers = bindOrStop{long[]}("[4,2]");
        assert(numbers.len == 2, "the primitive top-level array binds");
        assert(numbers[0] == 4, "the primitive element binds");
        String? nameText = fromJson{String}("\"Bia\"");
        assert(nameText!! == "Bia", "the primitive top-level text binds");
        long? countNumber = fromJson{long}("42");
        assert(countNumber!! == 42, "the primitive top-level number binds");
    };
}

enum TestKind : int (String wire) { HOURS { "hours" }, DAY { "day" }, WEEK { "week" } }

struct TestEnumDto
{
    TestKind kind;
    TestKind* optionalKind;
}

fn void test_enum_binds_and_renders_by_wire_name() @test
{
    @pool()
    {
        TestEnumDto dto = { .kind = TestKind.DAY, .optionalKind = null };
        String json = toJson{TestEnumDto}(&dto);
        assert(json == "{\"kind\":\"day\",\"optionalKind\":null}", "enum renders its wire name, got %s", json);
        TestEnumDto? back = fromJson{TestEnumDto}(json);
        assert(@ok(back) && back!!.kind == TestKind.DAY, "enum binds by its wire name");
        TestEnumDto? hours = fromJson{TestEnumDto}("{\"kind\":\"hours\"}");
        assert(@ok(hours) && hours!!.kind == TestKind.HOURS, "hours binds to HOURS");
        TestEnumDto? bad = fromJson{TestEnumDto}("{\"kind\":\"nope\"}");
        assert(@catch(bad), "an unknown enum name faults");
        TestEnumDto? wrongType = fromJson{TestEnumDto}("{\"kind\":3}");
        assert(@catch(wrongType), "a non-string enum value faults");
    };
}

struct TestMinute
{
    long minutes;
}

fn void? TestMinute.decode(&self, Object* node)
{
    if (!node.is_string())
    {
        return JSON_FIELD_NOT_FOUND~;
    }
    String text = node.s;
    sz? colon = text.index_of_char(':');
    if (@catch(colon))
    {
        return JSON_FIELD_NOT_FOUND~;
    }
    long? hour = text[:colon!!].to_long();
    long? minute = text[colon!! + 1..].to_long();
    if (@catch(hour) || @catch(minute))
    {
        return JSON_FIELD_NOT_FOUND~;
    }
    self.minutes = hour!! * 60 + minute!!;
}

fn Object* TestMinute.encode(&self)
{
    return object::new_string(tmem, string::tformat("%02d:%02d", self.minutes / 60, self.minutes % 60));
}

struct TestClockDto
{
    TestMinute open;
}

fn void test_custom_codec_binds_and_renders_a_typed_value() @test
{
    @pool()
    {
        TestClockDto dto = { .open = { .minutes = 480 } };
        String json = toJson{TestClockDto}(&dto);
        assert(json == "{\"open\":\"08:00\"}", "codec encodes typed minutes to clock text, got %s", json);
        TestClockDto? back = fromJson{TestClockDto}("{\"open\":\"08:00\"}");
        assert(@ok(back) && back!!.open.minutes == 480, "codec decodes clock text to typed minutes");
        TestClockDto? bad = fromJson{TestClockDto}("{\"open\":\"nope\"}");
        assert(@catch(bad), "a malformed clock faults");
    };
}

struct TestPair
{
    TestMinute open;
    TestMinute close;
}

fn void? TestPair.decode(&self, Object* node)
{
    if (!node.is_array() || node.get_len() != 2)
    {
        return JSON_FIELD_NOT_FOUND~;
    }
    self.open.decode(node.get_at(0))!;
    self.close.decode(node.get_at(1))!;
}

fn Object* TestPair.encode(&self)
{
    Object* pairArray = object::new_array(tmem);
    pairArray.push(self.open.encode());
    pairArray.push(self.close.encode());
    return pairArray;
}

struct TestPairDto
{
    TestPair window;
}

fn void test_custom_codec_renders_and_binds_a_tuple() @test
{
    @pool()
    {
        TestPairDto dto = { .window = { .open = { .minutes = 480 }, .close = { .minutes = 1260 } } };
        String json = toJson{TestPairDto}(&dto);
        assert(json == "{\"window\":[\"08:00\",\"21:00\"]}", "a pair codec renders as an array of clock texts, got %s", json);
        TestPairDto? back = fromJson{TestPairDto}("{\"window\":[\"08:00\",\"21:00\"]}");
        assert(@ok(back) && back!!.window.open.minutes == 480 && back!!.window.close.minutes == 1260, "a pair codec decodes the array to typed minutes");
    };
}


struct TestAnyDto
{
    long* count;
    any* coordinate;
    any* listingIds;
    String* label;
}

fn void test_any_binds_and_renders_the_native_scalar_or_list() @test
{
    @pool()
    {
        TestAnyDto? body = fromJson{TestAnyDto}("{\"count\":3,\"coordinate\":-23.5,\"listingIds\":[7,9],\"label\":\"near\"}");
        assert(@ok(body), "the any members bind");
        TestAnyDto dto = body!!;
        double numberSample = 0.0;
        String textSample = "";
        assert(dto.count != null && *dto.count == 3, "the plain long binds");
        assert(dto.coordinate != null && dto.coordinate.type == @typeid(numberSample), "the number any holds a double");
        assert(dto.coordinate != null && *(double*)dto.coordinate.ptr == -23.5, "the number any carries its value");
        assert(dto.label != null && *dto.label == "near", "the plain text binds beside the anys");
        assert(dto.listingIds != null, "the integer array any binds");
        long[]* ids = (long[]*)dto.listingIds.ptr;
        assert(ids.len == 2 && (*ids)[1] == 9, "the integer array any carries the list");
        TestAnyDto? textBody = fromJson{TestAnyDto}("{\"coordinate\":\"-23,5\"}");
        assert(@ok(textBody) && textBody!!.coordinate != null && textBody!!.coordinate.type == @typeid(textSample), "a text coordinate any holds the text");
        assert(toJson{TestAnyDto}(&dto) == "{\"count\":3,\"coordinate\":-23.5,\"listingIds\":[7,9],\"label\":\"near\"}", "the anys render their held native value");
    };
}

struct TestDateOnlyDto
{
    DateTime day @JsonDtFormat("date");
}

fn void test_date_only_format_renders_the_civil_day() @test
{
    @pool()
    {
        TestDateOnlyDto dto = { .day = datetime::from_time((Time)1772409600000000) };
        String json = toJson{TestDateOnlyDto}(&dto);
        assert(json == "{\"day\":\"2026-03-02\"}", "the date grain renders DATEONLY, got %s", json);
        TestDateOnlyDto? back = fromJson{TestDateOnlyDto}("{\"day\":\"2026-03-02\"}");
        assert(@ok(back) && back!!.day.time == (Time)1772409600000000, "a date-only text binds back to the same midnight");
    };
}
