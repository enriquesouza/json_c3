// json_reflect_test.c3 — the suite over json_reflect.c3.
//
// The one law this suite guards: THE WIRE ORDER IS THE DECLARATION ORDER —
// a dto serialized by reflection answers the exact bytes its member
// declarations spell, in order, with the writer's serde-exact doors, and the
// same declarations bind the payload back. Every golden below is a compile
// of the declaration into bytes, not a table of keys.
//
// Every test runs inside @pool and the pool bulk-release is the leak gate by
// construction — the marshal's text and the unmarshal's strings, slices and
// pointees all live there and die there, nothing freed by hand.

module json_c3;

import std::io;

// ---- the test dtos ----------------------------------------------------------
//
// TheListingDto carries every arm of the tag set and every supported member
// kind in one declaration, so one golden pins the whole walk. The
// TheBookingDto pins the attrmacro spellings (@JsonName / @JsonSkip) walk the
// same wire as the raw @tag spellings.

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
    String* noteText;                       // null -> "noteText":null
    TheLocationDto location;                // nested dto, recursed
    String[] photoUrlTexts;                 // slice -> [...]
    String internalNoteText @tag("json_skip", true);
    String contractIdText @tag("json_name", "contract_id");
    uint viewCount;
}

struct TheBookingDto
{
    String guestNameText @JsonName("guest");
    String auditText @JsonSkip;
    int nightsCount;
}

// The golden bytes of TheListingDto: declaration order, null pointer, skip
// absent, rename spelled, nested recursed, array comma-separated, the
// unsigned member last. Every marshal test below answers THIS text or a
// deliberate variant of it.
const String THE_LISTING_WIRE_TEXT = "{\"titleText\":\"Casa Azul\",\"roomCount\":3,\"nightlyPrice\":450.5,\"isActiveFlag\":true,\"noteText\":null,\"location\":{\"cityText\":\"Florianopolis\",\"zipNumber\":88015},\"photoUrlTexts\":[\"a.jpg\",\"b.jpg\"],\"contract_id\":\"CT-12\",\"viewCount\":12}";

// Fills the test listing: every field filled, the pointer null. The photos
// slice stays the CALLER's — a slice member must outlive the dto, and a
// helper-local array would die with the helper's frame.
fn void theFilledListing(TheListingDto* listing, String[] photoUrlTexts)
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

// Marshals or stops the test.
fn String marshalOrStop(Dto* dtoValue) <Dto>
{
    String wireText = marshal{Dto}(dtoValue);
    if (wireText.len == 0)
    {
        unreachable("the marshal should have answered bytes");
    }
    return wireText;
}

// Unmarshals or stops the test.
fn Dto unmarshalOrStop(String payloadText) <Dto>
{
    Dto? boundDto = unmarshal{Dto}(payloadText);
    if (@catch(boundDto))
    {
        io::printn(payloadText);
        unreachable("the payload should have unmarshaled");
    }
    return boundDto!!;
}

// ---- the marshal walk -------------------------------------------------------

fn void pinsTheMarshalWalksTheDeclarationOrderInGoldenBytes() @test
{
    @pool()
    {
        String[] thePhotos = { "a.jpg", "b.jpg" };
        TheListingDto listing;
        theFilledListing(&listing, thePhotos);
        assert(marshal{TheListingDto}(&listing) == THE_LISTING_WIRE_TEXT, "the wire order is the declaration order, byte for byte");
    };
}

fn void pinsTheMarshalWritesThePointerMemberNullAndFilled() @test
{
    @pool()
    {
        // Null: the explicit "key":null — the serde Option that STAYS.
        String[] thePhotos = { "a.jpg", "b.jpg" };
        TheListingDto nullListing;
        theFilledListing(&nullListing, thePhotos);
        assert(marshal{TheListingDto}(&nullListing) == THE_LISTING_WIRE_TEXT, "a null pointer member writes the explicit null");

        // Filled: the value behind the pointer, never a null.
        String noteText = "handover at 3pm";
        TheListingDto filledListing;
        theFilledListing(&filledListing, thePhotos);
        filledListing.noteText = &noteText;
        String filledText = marshalOrStop{TheListingDto}(&filledListing);
        assert(filledText.contains("\"noteText\":\"handover at 3pm\""), "a filled pointer member writes the value behind it");
        assert(!filledText.contains("\"noteText\":null"), "a filled pointer member never writes null");
    };
}

fn void pinsTheMarshalEscapesStringsThroughTheWriterDoors() @test
{
    @pool()
    {
        // The escaping is the writer's frozen table — the walker spells no
        // JSON of its own, so a quote, a backslash, a control byte and a
        // UTF-8 run ride the exact serde_json spellings.
        TheLocationDto location = { .cityText = "S\bt \"Velha\"", .zipNumber = 1 };
        String[] photos = { "café.jpg" };
        String[] thePhotos = { "a.jpg", "b.jpg" };
        TheListingDto listing;
        theFilledListing(&listing, thePhotos);
        listing.titleText = "a\"b\\c\bd";
        listing.location = location;
        listing.photoUrlTexts = photos;
        String wireText = marshalOrStop{TheListingDto}(&listing);
        assert(wireText.contains("\"titleText\":\"a\\\"b\\\\c\\bd\""), "the title escapes through the writer's serde-exact table");
        assert(wireText.contains("\"cityText\":\"S\\bt \\\"Velha\\\"\""), "the nested string escapes the same way");
        assert(wireText.contains("\"photoUrlTexts\":[\"café.jpg\""), "the UTF-8 multibyte run passes through untouched");
    };
}

fn void pinsTheMarshalWritesZeroFalseAndEmptyAsValues() @test
{
    @pool()
    {
        // Zero, false and the empty array are VALUES, never absence; an
        // empty slice writes [].
        String[] thePhotos = { "a.jpg", "b.jpg" };
        TheListingDto emptyListing;
        theFilledListing(&emptyListing, thePhotos);
        emptyListing.titleText = "";
        emptyListing.roomCount = 0;
        emptyListing.nightlyPrice = 0.0;
        emptyListing.isActiveFlag = false;
        emptyListing.photoUrlTexts = {};
        String wireText = marshalOrStop{TheListingDto}(&emptyListing);
        assert(wireText.contains("\"titleText\":\"\""), "the empty text is a value");
        assert(wireText.contains("\"roomCount\":0"), "zero is a value");
        assert(wireText.contains("\"nightlyPrice\":0"), "0.0 prints without the ryu .0 (the documented divergence)");
        assert(wireText.contains("\"isActiveFlag\":false"), "false is a value");
        assert(wireText.contains("\"photoUrlTexts\":[]"), "the empty slice writes []");
    };
}

fn void pinsTheAttrmacroSpellingsWalkTheSameWire() @test
{
    @pool()
    {
        TheBookingDto booking = { .guestNameText = "Ana", .auditText = "internal", .nightsCount = 4 };
        assert(marshal{TheBookingDto}(&booking) == "{\"guest\":\"Ana\",\"nightsCount\":4}", "the attrmacro rename and skip spell the same bytes as the raw tags");
    };
}

fn void pinsTheDoubleDoorAnswersThroughTheReflectionWalk() @test
{
    @pool()
    {
        // The DOUBLE TEXT LAW holds through the walker: one stdlib spelling,
        // the documented divergences from serde_json's ryu included.
        String[] thePhotos = { "a.jpg", "b.jpg" };
        TheListingDto listing;
        theFilledListing(&listing, thePhotos);
        listing.nightlyPrice = 1.0;
        String wholeText = marshalOrStop{TheListingDto}(&listing);
        assert(wholeText.contains("\"nightlyPrice\":1,"), "1.0 prints without the ryu .0 (documented divergence)");

        listing.nightlyPrice = 1.0e20;
        String exponentText = marshalOrStop{TheListingDto}(&listing);
        assert(exponentText.contains("\"nightlyPrice\":1e+20,"), "huge magnitudes print exponent text (documented divergence)");

        listing.nightlyPrice = double::nan;
        String nanText = marshalOrStop{TheListingDto}(&listing);
        assert(nanText.contains("\"nightlyPrice\":null,"), "nan travels as null, exactly like serde_json");
    };
}

// ---- the unmarshal walk -----------------------------------------------------

fn void pinsTheUnmarshalRoundTripRestoresTheDto() @test
{
    @pool()
    {
        TheListingDto boundListing = unmarshalOrStop{TheListingDto}(THE_LISTING_WIRE_TEXT);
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

        // The round trip closes: marshal(bound) == the wire text.
        assert(marshal{TheListingDto}(&boundListing) == THE_LISTING_WIRE_TEXT, "the round trip is byte-exact");
    };
}

fn void pinsTheUnmarshalBindsByWireNameAndIgnoresUnknownKeys() @test
{
    @pool()
    {
        // Unknown keys and a garbage-typed skipped member are ignored.
        TheBookingDto booking = unmarshalOrStop{TheBookingDto}("{\"guest\":\"Bia\",\"auditText\":42,\"unknownKey\":{\"deep\":[1]},\"nightsCount\":2}");
        assert(booking.guestNameText == "Bia", "the renamed key binds");
        assert(booking.nightsCount == 2, "the plain key binds");
        assert(booking.auditText.len == 0, "the skipped member never reads");

        // The other direction: marshal spells only the declared keys.
        String wireText = marshalOrStop{TheBookingDto}(&booking);
        assert(wireText == "{\"guest\":\"Bia\",\"nightsCount\":2}", "the marshal spells the declared keys only");
    };
}

fn void pinsThePointerMemberStaysNullOnAbsentAndNullKeys() @test
{
    @pool()
    {
        // Absent: the Option arm — the pointer stays null, no fault.
        TheListingDto absentListing = unmarshalOrStop{TheListingDto}("{\"titleText\":\"T\"}");
        assert(absentListing.noteText == null, "the absent key leaves the pointer null");

        // Explicit null: the same arm, by serde law.
        TheListingDto nullListing = unmarshalOrStop{TheListingDto}("{\"titleText\":\"T\",\"noteText\":null}");
        assert(nullListing.noteText == null, "the explicit null leaves the pointer null");

        // Present: the pointee binds — a fresh value, written through the
        // member.
        String noteText = "late check-in";
        String[] thePhotos = { "a.jpg", "b.jpg" };
        TheListingDto filledListing;
        theFilledListing(&filledListing, thePhotos);
        filledListing.noteText = &noteText;
        TheListingDto boundListing = unmarshalOrStop{TheListingDto}(marshalOrStop{TheListingDto}(&filledListing));
        assert(boundListing.noteText != null, "the present key allocates the pointee");
        assert(*boundListing.noteText == "late check-in", "the pointee binds");
    };
}

fn void pinsTheAbsentValueMembersKeepTheirZeroValues() @test
{
    @pool()
    {
        // A member with no nil spelling keeps its value when the payload
        // omits the key — a fresh dto reads zero; the caller may pre-fill
        // and the untouched members survive.
        TheListingDto boundListing = unmarshalOrStop{TheListingDto}("{\"titleText\":\"T\",\"contract_id\":\"CT\"}");
        assert(boundListing.titleText == "T", "the bound member binds");
        assert(boundListing.roomCount == 0, "the absent number reads zero");
        assert(boundListing.nightlyPrice == 0.0, "the absent double reads zero");
        assert(boundListing.isActiveFlag == false, "the absent bool reads false");
        assert(boundListing.location.cityText.len == 0, "the absent nested dto reads zero");
        assert(boundListing.photoUrlTexts.len == 0, "the absent array reads empty");
        assert(boundListing.contractIdText == "CT", "the renamed key binds");
    };
}

fn void pinsTheTypeMismatchFaults() @test
{
    @pool()
    {
        // Every arm is the reader's wrong-kind fault: present, but not the
        // declared kind — never rounded, never parsed out of text.
        assert(@catch(unmarshal{TheListingDto}("{\"roomCount\":\"three\"}")), "a text is not a number");
        assert(@catch(unmarshal{TheListingDto}("{\"roomCount\":true}")), "a boolean is not a number");
        assert(@catch(unmarshal{TheListingDto}("{\"titleText\":12}")), "a number is not a text");
        assert(@catch(unmarshal{TheListingDto}("{\"isActiveFlag\":1}")), "a number is not a boolean");
        assert(@catch(unmarshal{TheListingDto}("{\"isActiveFlag\":\"true\"}")), "a text is not a boolean");
        assert(@catch(unmarshal{TheListingDto}("{\"nightlyPrice\":null}")), "null is not a value member");
        assert(@catch(unmarshal{TheListingDto}("{\"viewCount\":-1}")), "a negative whole number is not an unsigned member");
        assert(@catch(unmarshal{TheListingDto}("{\"location\":\"city\"}")), "a text is not a nested dto");
        assert(@catch(unmarshal{TheListingDto}("{\"location\":{\"zipNumber\":\"zip\"}}")), "the nested member mismatches fault too");
        assert(@catch(unmarshal{TheListingDto}("{\"photoUrlTexts\":\"a.jpg\"}")), "a text is not an array");
        assert(@catch(unmarshal{TheListingDto}("{\"photoUrlTexts\":[\"a.jpg\",42]}")), "a wrong array element faults");
        assert(@catch(unmarshal{TheListingDto}("{\"noteText\":3}")), "a number is not a string pointee");

        // The fault is JSON_FIELD_NOT_FOUND — the reader's wrong-kind fault —
        // not some unnamed refusal.
        TheListingDto? mismatchDto = unmarshal{TheListingDto}("{\"roomCount\":\"three\"}");
        assert(@catch(mismatchDto) == JSON_FIELD_NOT_FOUND, "the mismatch is the wrong-kind fault");

        // The parse arms stay the body refusal.
        TheListingDto? emptyDto = unmarshal{TheListingDto}("");
        assert(@catch(emptyDto) == JSON_BODY_REFUSED, "the empty body refuses");
        TheListingDto? malformedDto = unmarshal{TheListingDto}("{oops");
        assert(@catch(malformedDto) == JSON_BODY_REFUSED, "the malformed body refuses");
        TheListingDto? arrayRootDto = unmarshal{TheListingDto}("[1,2]");
        assert(@catch(arrayRootDto) == JSON_BODY_REFUSED, "an array root refuses — binding needs an object");
    };
}

fn void pinsTheFloatMembersAcceptWholeNumberPayloads() @test
{
    @pool()
    {
        // The reader's real-number law through the binder: prices and
        // coordinates carry whole numbers.
        TheListingDto boundListing = unmarshalOrStop{TheListingDto}("{\"nightlyPrice\":450}");
        assert(boundListing.nightlyPrice == 450.0, "the whole number reads as the same double");
    };
}

fn void pinsTheMarshalAndUnmarshalSurviveEmptyPayloads() @test
{
    @pool()
    {
        // The empty dto: {} both ways.
        TheBookingDto emptyBooking = unmarshalOrStop{TheBookingDto}("{}");
        assert(marshal{TheBookingDto}(&emptyBooking) == "{\"guest\":\"\",\"nightsCount\":0}", "the empty payload binds the zeros, and the walk spells every declared key");

        TheLocationDto emptyLocation = {};
        assert(marshal{TheLocationDto}(&emptyLocation) == "{\"cityText\":\"\",\"zipNumber\":0}", "a dto of only zero members still spells every key");
    };
}

fn void pinsTheConsumerLensIsOneLine() @test
{
    @pool()
    {
        // The C# lens, verbatim: one call, no render doors, the declaration
        // is the contract.
        TheBookingDto booking = { .guestNameText = "Ana", .auditText = "x", .nightsCount = 1 };
        String wireText = marshal{TheBookingDto}(&booking);
        assert(wireText == "{\"guest\":\"Ana\",\"nightsCount\":1}", "the one-line marshal answers the declaration's bytes");
        TheBookingDto? boundDto = unmarshal{TheBookingDto}(wireText);
        assert(@ok(boundDto) && boundDto!!.guestNameText == "Ana", "the one-line unmarshal closes the round trip");
    };
}
