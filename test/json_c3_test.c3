module json_c3;

import std::collections;
import std::io;
import std::time;
import std::time::datetime;

struct TheLocationDto
{
	String city_text;
	int zip_number;
}

struct TheListingDto
{
	String title_text;
	int room_count;
	double nightly_price;
	bool is_active_flag;
	String* note_text;
	TheLocationDto location;
	String[] photo_url_texts;
	String internal_note_text @JsonSkip;
	String contract_id_text @JsonName("contract_id");
	uint view_count;
}

struct TheBookingDto
{
	String guest_name_text @JsonName("guest");
	String audit_text @JsonSkip;
	int nights_count;
}

struct TheStampedDto
{
	String name_text;
	DateTime created_at_stamp;
	TzDateTime updated_at_stamp;
	DateTime minute_stamp @JsonDtFormat("minutes");
	DateTime* deleted_at_stamp;
}

struct TheCollectionsDto
{
	List{long} numbers;
	List{TheBookingDto} bookings;
	SortedMap{String, long} sorted_marks;
	HashMap{String, bool} flags;
	Object* extra_document;
}

struct ThePresenceDto
{
	double* miles @JsonOmitNull;
	String* result @JsonRaw;
}

struct TheMaybeDto
{
	String title_text;
	Maybe{String} note_text;
	Maybe{double} nightly_price;
	Maybe{long} view_count;
	Maybe{DateTime} deleted_at_stamp;
	Maybe{String[]} photo_url_texts;
}

struct TheMaybeTagsDto
{
	Maybe{double} miles @JsonOmitNull;
	Maybe{String} result @JsonRaw;
}

alias TheBookingList = List{TheBookingDto};

const String THE_LISTING_WIRE_TEXT = "{\"title_text\":\"Casa Azul\",\"room_count\":3,\"nightly_price\":450.5,\"is_active_flag\":true,\"note_text\":null,\"location\":{\"city_text\":\"Florianopolis\",\"zip_number\":88015},\"photo_url_texts\":[\"a.jpg\",\"b.jpg\"],\"contract_id\":\"CT-12\",\"view_count\":12}";

const String THE_STAMPED_WIRE_TEXT = "{\"name_text\":\"Reserva\",\"created_at_stamp\":\"1970-01-01T00:00:00.000000Z\",\"updated_at_stamp\":\"1970-01-01T00:00:00.999999Z\",\"minute_stamp\":\"2024-02-29 12:30\",\"deleted_at_stamp\":null}";

const String THE_MAYBE_WIRE_TEXT = "{\"title_text\":\"Casa Verde\",\"note_text\":\"vista para o mar\",\"nightly_price\":320.5,\"view_count\":7,\"deleted_at_stamp\":\"2024-02-29T12:30:00.000000Z\",\"photo_url_texts\":[\"c.jpg\"]}";

const String THE_MAYBE_NULLS_WIRE_TEXT = "{\"title_text\":\"Casa Verde\",\"note_text\":null,\"nightly_price\":null,\"view_count\":null,\"deleted_at_stamp\":null,\"photo_url_texts\":null}";

const String THE_MAYBE_TAGS_PRESENT_WIRE_TEXT = "{\"miles\":18.5,\"result\":{\"inner\":42}}";

const String THE_MAYBE_TAGS_ABSENT_WIRE_TEXT = "{\"result\":null}";

const long LEAP_STAMP_MICROSECONDS = 1709209845123456;

fn void fill_the_listing(TheListingDto* listing, String[] photo_url_texts) @private
{
	TheLocationDto location = { .city_text = "Florianopolis", .zip_number = 88015 };
	*listing = {
		.title_text = "Casa Azul",
		.room_count = 3,
		.nightly_price = 450.5,
		.is_active_flag = true,
		.note_text = null,
		.location = location,
		.photo_url_texts = photo_url_texts,
		.internal_note_text = "never publish",
		.contract_id_text = "CT-12",
		.view_count = 12,
	};
}

fn Dto bind_or_stop(String payload_text)<Dto> @private
{
	Dto? bound_dto = from_json{Dto}(payload_text);
	if (@catch(bound_dto))
	{
		io::printn(payload_text);
		unreachable("the payload should have bound");
	}
	return bound_dto!!;
}

fn String build_the_nested_text(int nesting_depth) @private
{
	DString nested_text = dstring::temp();
	for (int nesting_index = 0; nesting_index < nesting_depth; nesting_index += 1)
	{
		nested_text.append("[");
	}
	for (int nesting_index = 0; nesting_index < nesting_depth; nesting_index += 1)
	{
		nested_text.append("]");
	}
	return nested_text.str_view();
}

fn void pins_the_wire_order_is_the_declaration_order() @test
{
	@pool()
	{
		String[2] photo_url_texts = { "a.jpg", "b.jpg" };
		TheListingDto listing;
		fill_the_listing(&listing, photo_url_texts[..]);
		assert(to_json{TheListingDto}(
			&listing
		) == THE_LISTING_WIRE_TEXT, "the wire order is the declaration order, byte for byte");
	};
}

fn void pins_the_pointer_member_writes_null_and_filled() @test
{
	@pool()
	{
		String[2] photo_url_texts = { "a.jpg", "b.jpg" };
		TheListingDto listing;
		fill_the_listing(&listing, photo_url_texts[..]);
		assert(to_json{TheListingDto}(&listing)
			.contains("\"note_text\":null"), "a null pointer member writes the explicit null");
		String note_text = "handover at 3pm";
		listing.note_text = &note_text;
		String filled_text = to_json{TheListingDto}(&listing);
		assert(filled_text.contains(
			"\"note_text\":\"handover at 3pm\""
		), "a filled pointer member writes the value behind it");
		assert(!filled_text.contains("\"note_text\":null"), "a filled pointer member never writes null");
	};
}

fn void pins_the_escape_table_is_serde_exact() @test
{
	@pool()
	{
		TheListingDto listing;
		fill_the_listing(&listing, { });
		listing.title_text = "a\"b\\c\bd";
		listing.location.city_text = "S\bt \"Velha\"";
		String[1] photo_url_texts = { "café.jpg" };
		listing.photo_url_texts = photo_url_texts[..];
		String wire_text = to_json{TheListingDto}(&listing);
		assert(wire_text.contains(
			"\"title_text\":\"a\\\"b\\\\c\\bd\""
		), "the title escapes through the serde-exact table");
		assert(wire_text.contains("\"city_text\":\"S\\bt \\\"Velha\\\"\""), "the nested string escapes the same way");
		assert(wire_text.contains(
			"\"photo_url_texts\":[\"café.jpg\""
		), "the UTF-8 multibyte run passes through untouched");
		listing.title_text = "\u0001\u001f";
		assert(to_json{TheListingDto}(&listing)
			.contains("\"title_text\":\"\\u0001\\u001f\""), "the control bytes spell the lowercase hex escapes");
	};
}

fn void pins_zero_false_and_empty_are_values() @test
{
	@pool()
	{
		TheListingDto listing;
		fill_the_listing(&listing, { });
		listing.title_text = "";
		listing.room_count = 0;
		listing.nightly_price = 0.0;
		listing.is_active_flag = false;
		listing.contract_id_text = "";
		String wire_text = to_json{TheListingDto}(&listing);
		assert(wire_text.contains("\"title_text\":\"\""), "the empty text is a value");
		assert(wire_text.contains("\"room_count\":0"), "zero is a value");
		assert(wire_text.contains("\"nightly_price\":0"), "0.0 prints without the ryu .0");
		assert(wire_text.contains("\"is_active_flag\":false"), "false is a value");
		assert(wire_text.contains("\"photo_url_texts\":[]"), "the empty slice writes []");
		assert(wire_text.contains("\"contract_id\":\"\""), "the renamed key spells the tag");
	};
}

fn void pins_the_attrmacro_tags_walk_the_same_wire() @test
{
	@pool()
	{
		TheBookingDto booking = { .guest_name_text = "Bia", .audit_text = "never", .nights_count = 2 };
		assert(to_json{TheBookingDto}(
			&booking
		) == "{\"guest\":\"Bia\",\"nights_count\":2}", "the rename and skip tags spell the declared keys only");
	};
}

fn void pins_the_double_door() @test
{
	@pool()
	{
		TheListingDto listing;
		fill_the_listing(&listing, { });
		listing.nightly_price = 1.0;
		assert(to_json{TheListingDto}(&listing).contains("\"nightly_price\":1.0,"), "integral doubles keep the ryu .0");
		listing.nightly_price = 1e20;
		assert(to_json{TheListingDto}(&listing)
			.contains("\"nightly_price\":1e20,"), "huge magnitudes print the ryu exponent without plus or padding");
		listing.nightly_price = 12.5;
		assert(to_json{TheListingDto}(&listing)
			.contains("\"nightly_price\":12.5,"), "the fractional price prints shortest");
		listing.nightly_price = 0.0 / 0.0;
		assert(to_json{TheListingDto}(&listing)
			.contains("\"nightly_price\":null,"), "nan travels as null, exactly like serde_json");
	};
}

fn void pins_the_round_trip_restores_the_dto() @test
{
	@pool()
	{
		TheListingDto bound_listing = bind_or_stop{TheListingDto}(THE_LISTING_WIRE_TEXT);
		assert(bound_listing.title_text == "Casa Azul", "the title binds");
		assert(bound_listing.room_count == 3, "the room count binds");
		assert(bound_listing.nightly_price == 450.5, "the nightly price binds");
		assert(bound_listing.is_active_flag, "the active flag binds");
		assert(bound_listing.note_text == null, "the explicit null leaves the pointer null");
		assert(bound_listing.location.city_text == "Florianopolis", "the nested city binds");
		assert(bound_listing.location.zip_number == 88015, "the nested zip binds");
		assert(bound_listing.photo_url_texts.len == 2, "the array length binds");
		assert(bound_listing.photo_url_texts[0] == "a.jpg"
			&& bound_listing.photo_url_texts[1] == "b.jpg", "the array elements bind");
		assert(bound_listing.contract_id_text == "CT-12", "the renamed key binds into the declared member");
		assert(bound_listing.view_count == 12, "the unsigned member binds");
		assert(to_json{TheListingDto}(&bound_listing) == THE_LISTING_WIRE_TEXT, "the round trip is byte-exact");
	};
}

fn void pins_the_absent_and_null_keys() @test
{
	@pool()
	{
		TheListingDto absent_listing = bind_or_stop{TheListingDto}("{\"title_text\":\"T\",\"contract_id\":\"CT\"}");
		assert(absent_listing.note_text == null, "the absent key leaves the pointer null");
		assert(absent_listing.title_text == "T", "the bound member binds");
		assert(absent_listing.room_count == 0, "the absent number reads zero");
		assert(absent_listing.nightly_price == 0.0, "the absent double reads zero");
		assert(absent_listing.is_active_flag == false, "the absent bool reads false");
		assert(absent_listing.location.city_text.len == 0, "the absent nested dto reads zero");
		assert(absent_listing.photo_url_texts.len == 0, "the absent array reads empty");
		assert(absent_listing.internal_note_text.len == 0, "the skipped member never reads");
		assert(absent_listing.contract_id_text == "CT", "the renamed key binds");
		TheListingDto null_listing = bind_or_stop{TheListingDto}("{\"note_text\":null}");
		assert(null_listing.note_text == null, "the explicit null leaves the pointer null");
		TheListingDto filled_listing = bind_or_stop{TheListingDto}("{\"note_text\":\"late check-in\"}");
		assert(filled_listing.note_text != null, "the present key allocates the pointee");
		assert(*filled_listing.note_text == "late check-in", "the pointee binds");
		TheBookingDto booking = bind_or_stop{TheBookingDto}("{\"guest\":\"Bia\",\"nights_count\":2,\"other\":1}");
		assert(booking.guest_name_text == "Bia", "the renamed key binds");
		assert(booking.nights_count == 2, "the plain key binds");
		assert(booking.audit_text.len == 0, "the skipped member never reads");
		assert(to_json{TheBookingDto}(
			&booking
		) == "{\"guest\":\"Bia\",\"nights_count\":2}", "unknown payload keys are ignored");
	};
}

fn void pins_the_type_mismatch_faults() @test
{
	@pool()
	{
		assert(@catch(
			from_json{TheListingDto}("{\"room_count\":\"three\"}")
		) == JSON_FIELD_NOT_FOUND, "a text is not a number");
		assert(@catch(
			from_json{TheListingDto}("{\"room_count\":true}")
		) == JSON_FIELD_NOT_FOUND, "a boolean is not a number");
		assert(@catch(
			from_json{TheListingDto}("{\"title_text\":12}")
		) == JSON_FIELD_NOT_FOUND, "a number is not a text");
		assert(@catch(
			from_json{TheListingDto}("{\"is_active_flag\":1}")
		) == JSON_FIELD_NOT_FOUND, "a number is not a boolean");
		assert(@catch(
			from_json{TheListingDto}("{\"is_active_flag\":\"true\"}")
		) == JSON_FIELD_NOT_FOUND, "a text is not a boolean");
		assert(@catch(
			from_json{TheListingDto}("{\"nightly_price\":null}")
		) == JSON_FIELD_NOT_FOUND, "null is not a value member");
		assert(@catch(
			from_json{TheListingDto}("{\"view_count\":-1}")
		) == JSON_FIELD_NOT_FOUND, "a negative whole number is not an unsigned member");
		assert(@catch(
			from_json{TheListingDto}("{\"location\":\"city\"}")
		) == JSON_FIELD_NOT_FOUND, "a text is not a nested dto");
		assert(@catch(
			from_json{TheListingDto}("{\"photo_url_texts\":[\"a.jpg\",42]}")
		) == JSON_FIELD_NOT_FOUND, "a wrong array element faults");
		assert(@catch(
			from_json{TheListingDto}("{\"note_text\":3}")
		) == JSON_FIELD_NOT_FOUND, "a number is not a string pointee");
	};
}

fn void pins_the_float_members_accept_whole_numbers() @test
{
	@pool()
	{
		assert(bind_or_stop{TheListingDto}(
			"{\"nightly_price\":450}"
		).nightly_price == 450.0, "the whole number reads as the same double");
	};
}

fn void pins_the_refused_bodies() @test
{
	@pool()
	{
		assert(@catch(from_json{TheListingDto}("")) == JSON_BODY_REFUSED, "the empty body refuses");
		assert(@catch(from_json{TheListingDto}("{\"title_text\":")) == JSON_BODY_REFUSED, "the malformed body refuses");
		assert(@catch(from_json{TheListingDto}("[1,2]")) == JSON_BODY_REFUSED, "an array root refuses a struct dto");
		assert(@catch(
			from_json{TheListingDto}("{\"title_text\":\"a\"} // comment")
		) == JSON_BODY_REFUSED, "the strict flavor refuses comments");
		assert(@catch(
			from_json{TheListingDto}("{\"a\":1,}")
		) == JSON_BODY_REFUSED, "the strict flavor refuses trailing commas");
	};
}

fn void pins_the_depth_law() @test
{
	@pool()
	{
		assert(check_if_the_text_is_a_json_value(
			build_the_nested_text(127)
		), "depth 127 parses, the serde recursion limit");
		assert(!check_if_the_text_is_a_json_value(build_the_nested_text(128)), "depth 128 refuses");
		assert(!check_if_the_text_is_a_json_value("{]"), "unbalanced brackets refuse");
	};
}

fn void pins_the_slice_doors() @test
{
	@pool()
	{
		TheBookingDto[2] bookings    = {
			{ .guest_name_text = "Ana", .nights_count = 4 },
			{ .guest_name_text = "Bia", .nights_count = 2 }
		};
		TheBookingDto[] booking_view = bookings[..];
		assert(to_json{TheBookingDto[]}(
			&booking_view
		) == "[{\"guest\":\"Ana\",\"nights_count\":4},{\"guest\":\"Bia\",\"nights_count\":2}]", "the slice spells the array wire");
		TheBookingDto[] empty_view = { };
		assert(to_json{TheBookingDto[]}(&empty_view) == "[]", "the empty slice spells []");
		assert(to_json{TheBookingDto[2]}(
			&bookings
		) == "[{\"guest\":\"Ana\",\"nights_count\":4},{\"guest\":\"Bia\",\"nights_count\":2}]", "the fixed array spells the array wire");
		TheBookingDto[] bound_view = bind_or_stop{TheBookingDto[]}(
			"[{\"guest\":\"Ana\",\"nights_count\":4},{\"guest\":\"Bia\",\"nights_count\":2}]"
		);
		assert(bound_view.len == 2, "the top-level array binds");
		assert(bound_view[1].guest_name_text == "Bia", "the top-level array elements bind");
		assert(to_json{TheBookingDto[]}(
			&bound_view
		) == "[{\"guest\":\"Ana\",\"nights_count\":4},{\"guest\":\"Bia\",\"nights_count\":2}]", "the slice round trip is byte-exact");
		assert(@catch(
			from_json{TheBookingDto[]}("{\"guest\":\"Ana\"}")
		) == JSON_FIELD_NOT_FOUND, "an object root refuses an array dto");
		assert(@catch(from_json{TheBookingDto[]}("[{\"guest\":1}]")) == JSON_FIELD_NOT_FOUND, "a wrong element faults");
	};
}

fn void pins_the_list_doors() @test
{
	@pool()
	{
		TheBookingList bookings = { .allocator = tmem };
		bookings.push({ .guest_name_text = "Ana", .nights_count = 4 });
		assert(to_json{TheBookingList}(
			&bookings
		) == "[{\"guest\":\"Ana\",\"nights_count\":4}]", "the list spells the array wire");
		TheBookingList empty_bookings = { .allocator = tmem };
		assert(to_json{TheBookingList}(&empty_bookings) == "[]", "the empty list spells []");
		TheBookingList bound_list = bind_or_stop{TheBookingList}("[{\"guest\":\"Bia\",\"nights_count\":2}]");
		assert(bound_list.len() == 1, "the top-level list binds");
		assert(bound_list[0].guest_name_text == "Bia", "the top-level list element binds");
	};
}

fn void pins_the_collections_members() @test
{
	@pool()
	{
		TheCollectionsDto collections = {
			.numbers = { .allocator = tmem },
			.bookings = { .allocator = tmem },
		};
		collections.sorted_marks.tinit();
		collections.flags.tinit();
		collections.numbers.push(3);
		collections.numbers.push(11);
		collections.bookings.push({ .guest_name_text = "Ana", .nights_count = 4 });
		collections.sorted_marks.set("zeta", 2);
		collections.sorted_marks.set("alpha", 1);
		collections.flags.set("wifi", true);
		String wire_text = to_json{TheCollectionsDto}(&collections);
		assert(wire_text.contains("\"numbers\":[3,11]"), "the number list spells its array");
		assert(wire_text.contains(
			"\"bookings\":[{\"guest\":\"Ana\",\"nights_count\":4}]"
		), "the dto list spells its array of objects");
		assert(wire_text.contains(
			"\"sorted_marks\":{\"alpha\":1,\"zeta\":2}"
		), "the sorted map spells its keys in order");
		assert(wire_text.contains("\"flags\":{\"wifi\":true}"), "the hash map spells its entry");
		assert(wire_text.contains("\"extra_document\":null"), "the absent document pointer spells null");
		Object*? parsed_document = parse_document("{\"any\":[1,true,\"x\"]}");
		collections.extra_document = parsed_document!!;
		assert(to_json{TheCollectionsDto}(&collections)
			.contains("\"extra_document\":{\"any\":[1,true,\"x\"]}"), "the document pointer re-emits its DOM verbatim");
		TheCollectionsDto bound_collections = bind_or_stop{TheCollectionsDto}(
			"{\"numbers\":[3,11],\"bookings\":[{\"guest\":\"Bia\",\"nights_count\":2}],\"sorted_marks\":{\"alpha\":1},\"flags\":{\"wifi\":true},\"extra_document\":{\"any\":null}}"
		);
		assert(bound_collections.numbers.len() == 2, "the number list binds");
		assert(bound_collections.numbers[1] == 11, "the number list elements bind");
		assert(bound_collections.bookings.len() == 1, "the dto list binds");
		assert(bound_collections.bookings[0].guest_name_text == "Bia", "the dto list element binds");
		assert(bound_collections.sorted_marks.get("alpha") ?? 0 == 1, "the sorted map binds");
		assert(bound_collections.flags.get("wifi") ?? false, "the hash map binds");
		assert(bound_collections.extra_document != null, "the document pointer binds");
		assert(@catch(
			from_json{TheCollectionsDto}("{\"numbers\":5}")
		) == JSON_FIELD_NOT_FOUND, "a number is not a list");
		assert(@catch(
			from_json{TheCollectionsDto}("{\"flags\":[1]}")
		) == JSON_FIELD_NOT_FOUND, "an array is not a dynamic object");
	};
}

struct TheClockWindowWeekDto
{
	DateTime[2][] mon;
}

struct TheClockScheduleDto
{
	TheClockWindowWeekDto* windows @JsonDtFormat("time");
}

fn void pins_the_clock_date_time_and_fixed_array_doors() @test
{
	@pool()
	{
		DateTime? morning = from_json{DateTime}("\"09:00\"");
		assert(!@catch(morning), "short clock parses into DateTime");
		if (try m = morning)
		{
			assert(m.hour == 9 && m.min == 0 && m.day == 1, "morning hour and minute match");
		}
		DateTime? midnight_end = from_json{DateTime}("\"24:00\"");
		assert(!@catch(midnight_end), "24:00 parses into end-of-day DateTime");
		if (try e = midnight_end)
		{
			assert(e.year == 1970 && e.month == Month.JANUARY && e.day == 2 && e.hour == 0 && e.min == 0, "24:00 lands on 1970-01-02 00:00");
		}
		assert(@catch(from_json{DateTime}("\"99:00\"")) == JSON_FIELD_NOT_FOUND, "invalid hour refuses");
		assert(@catch(from_json{DateTime}("\"25:00\"")) == JSON_FIELD_NOT_FOUND, "hour 25 refuses");
		assert(@catch(from_json{DateTime}("\"24:01\"")) == JSON_FIELD_NOT_FOUND, "24:01 refuses");
		assert(@catch(from_json{DateTime}("123")) == JSON_FIELD_NOT_FOUND, "number refuses as DateTime");
		assert(@catch(from_json{DateTime[2]}("[\"09:00\"]")) == JSON_FIELD_NOT_FOUND, "short fixed array refuses");
		assert(@catch(from_json{DateTime[2]}("[\"09:00\",\"12:00\",\"14:00\"]")) == JSON_FIELD_NOT_FOUND, "long fixed array refuses");
		TheClockScheduleDto? schedule = from_json{TheClockScheduleDto}(
			"{\"windows\":{\"mon\":[[\"09:00\",\"12:30\"],[\"14:00\",\"24:00\"]]}}"
		);
		assert(!@catch(schedule), "nested schedule binds through DateTime[2] reflection");
		if (try s = schedule)
		{
			assert(s.windows != null && s.windows.mon.len == 2, "two monday windows bind");
			assert(s.windows.mon[0][0].hour == 9 && s.windows.mon[0][1].min == 30, "first window binds");
			assert(s.windows.mon[1][1].day == 2 && s.windows.mon[1][1].hour == 0, "24:00 end binds");
			assert(to_json{TheClockScheduleDto}(&s) == "{\"windows\":{\"mon\":[[\"09:00\",\"12:30\"],[\"14:00\",\"24:00\"]]}}", "time format propagates through nested structs");
		}
	};
}

fn void pins_the_presence_tags() @test
{
	@pool()
	{
		ThePresenceDto absent = { .miles = null, .result = null };
		assert(to_json{ThePresenceDto}(
			&absent
		) == "{\"result\":null}", "the omitted null member drops its key and the raw null member spells null");
		double miles = 12.5;
		absent.miles = &miles;
		assert(to_json{ThePresenceDto}(
			&absent
		) == "{\"miles\":12.5,\"result\":null}", "the filled omitted member walks back in");
		String result_text = "{\"ok\":true}";
		absent.result = &result_text;
		assert(to_json{ThePresenceDto}(
			&absent
		) == "{\"miles\":12.5,\"result\":{\"ok\":true}}", "the raw member embeds its text verbatim");
		String empty_text = "";
		absent.result = &empty_text;
		assert(to_json{ThePresenceDto}(&absent) == "{\"miles\":12.5}", "the empty raw fragment writes nothing");
		ThePresenceDto bound = bind_or_stop{ThePresenceDto}("{\"miles\":12.5,\"result\":{\"ok\":true}}");
		assert(*bound.miles == 12.5, "the pointer member binds");
		assert(*bound.result == "{\"ok\":true}", "the raw member binds its embedded value back into text");
		assert(to_json{ThePresenceDto}(
			&bound
		) == "{\"miles\":12.5,\"result\":{\"ok\":true}}", "the raw round trip is byte-exact");
		ThePresenceDto null_bound = bind_or_stop{ThePresenceDto}("{\"result\":null}");
		assert(null_bound.result == null, "an embedded null leaves the raw pointer null");
		ThePresenceDto array_bound = bind_or_stop{ThePresenceDto}("{\"result\":[1,{\"a\":null}]}");
		assert(*array_bound.result == "[1,{\"a\":null}]", "an embedded array binds back into its compact text");
	};
}

fn void pins_the_stamp_arms() @test
{
	@pool()
	{
		TheStampedDto stamped = {
			.name_text = "Reserva",
			.created_at_stamp = datetime::from_time((Time)0),
			.updated_at_stamp = datetime::from_time_tz((Time)999999, 0),
			.minute_stamp = datetime::from_time((Time)1709209800000000),
			.deleted_at_stamp = null,
		};
		assert(to_json{TheStampedDto}(&stamped) == THE_STAMPED_WIRE_TEXT, "the stamps render the declaration goldens");
		DateTime leap_stamp = datetime::from_time((Time)LEAP_STAMP_MICROSECONDS);
		stamped.deleted_at_stamp = &leap_stamp;
		assert(to_json{TheStampedDto}(&stamped)
			.contains(
				"\"deleted_at_stamp\":\"2024-02-29T12:30:45.123456Z\""
			), "the leap day renders the civil date the instant spells");
		TheStampedDto bound_dto = bind_or_stop{TheStampedDto}(THE_STAMPED_WIRE_TEXT);
		assert(bound_dto.name_text == "Reserva", "the text member binds beside the stamps");
		assert(bound_dto.created_at_stamp.time == (Time)0, "the epoch anchor binds as zero");
		assert(bound_dto.updated_at_stamp.date_time.time == (Time)999999, "the maximum-microseconds anchor binds");
		assert(bound_dto.updated_at_stamp.gmt_offset == 0, "the parsed TzDateTime carries the UTC spelling");
		assert(bound_dto.minute_stamp.time
			== (Time)1709209800000000, "the minute-grain text binds its own minute precision");
		assert(bound_dto.deleted_at_stamp == null, "the null stamp pointer stays null");
		assert(to_json{TheStampedDto}(&bound_dto) == THE_STAMPED_WIRE_TEXT, "the stamp round trip is byte-exact");
	};
}

fn void pins_the_stamp_parse_shapes() @test
{
	@pool()
	{
		assert(bind_or_stop{TheStampedDto}(
			"{\"created_at_stamp\":\"1970-01-01T00:00:00.999999Z\"}"
		).created_at_stamp.time == (Time)999999, "the maximum microseconds parse");
		assert(bind_or_stop{TheStampedDto}(
			"{\"created_at_stamp\":\"1969-12-31T23:59:59.999999Z\"}"
		).created_at_stamp.time == (Time)-1, "the pre-epoch text parses to the negative instant");
		assert(bind_or_stop{TheStampedDto}(
			"{\"created_at_stamp\":\"2024-02-29T12:30:45.123456Z\"}"
		).created_at_stamp.time == (Time)LEAP_STAMP_MICROSECONDS, "the leap-day text parses to the constant");
		assert(bind_or_stop{TheStampedDto}(
			"{\"created_at_stamp\":\"2024-02-29\"}"
		).created_at_stamp.time == (Time)1709164800000000, "the date-only shape parses as midnight");
		assert(bind_or_stop{TheStampedDto}(
			"{\"created_at_stamp\":\"2024-02-29 12:30\"}"
		).created_at_stamp.time == (Time)1709209800000000, "the minute-grain shape parses with zero seconds");
		assert(bind_or_stop{TheStampedDto}(
			"{\"created_at_stamp\":\"2024-02-29 12:30:45.123456Z\"}"
		).created_at_stamp.time == (Time)LEAP_STAMP_MICROSECONDS, "the space separator parses like the conversor's");
		assert(bind_or_stop{TheStampedDto}(
			"{\"created_at_stamp\":\"2024-02-29T12:30:45+02:00\"}"
		).created_at_stamp.time == (Time)1709202645000000, "the offset shape shifts to the instant");
		assert(bind_or_stop{TheStampedDto}(
			"{\"created_at_stamp\":\"2024-02-29T12:30:45.1234Z\"}"
		).created_at_stamp.time == (Time)1709209845123400, "a short fraction right-pads the way the conversor pads");
		assert(@catch(
			from_json{TheStampedDto}("{\"created_at_stamp\":42}")
		) == JSON_FIELD_NOT_FOUND, "a number is not a stamp");
		assert(@catch(
			from_json{TheStampedDto}("{\"created_at_stamp\":null}")
		) == JSON_FIELD_NOT_FOUND, "null is not a value stamp member");
		assert(@catch(
			from_json{TheStampedDto}("{\"created_at_stamp\":\"nope\"}")
		) == JSON_FIELD_NOT_FOUND, "a non-stamp text refuses");
		assert(@catch(
			from_json{TheStampedDto}("{\"created_at_stamp\":\"2024-13-01T00:00:00.000000Z\"}")
		) == JSON_FIELD_NOT_FOUND, "month 13 refuses");
		assert(@catch(
			from_json{TheStampedDto}("{\"created_at_stamp\":\"2024-02-29T25:00:00.000000Z\"}")
		) == JSON_FIELD_NOT_FOUND, "hour 25 refuses");
		assert(@catch(
			from_json{TheStampedDto}("{\"created_at_stamp\":\"2024-02-29T12:30:45.123456Zx\"}")
		) == JSON_FIELD_NOT_FOUND, "trailing garbage refuses");
		assert(@catch(
			from_json{TheStampedDto}("{\"updated_at_stamp\":42}")
		) == JSON_FIELD_NOT_FOUND, "a number is not a TzDateTime");
	};
}

fn void pins_the_day_first_stamp_arm() @test
{
	@pool()
	{
		TheStampedDto iso_bound       = bind_or_stop{TheStampedDto}("{\"created_at_stamp\":\"2026-03-10T15:20:00Z\"}");
		TheStampedDto day_first_bound = bind_or_stop{TheStampedDto}("{\"created_at_stamp\":\"10/03/2026 15:20\"}");
		assert(day_first_bound.created_at_stamp.time
			== iso_bound.created_at_stamp.time, "the day-first minute text binds the ISO twin's instant");
		assert(day_first_bound.created_at_stamp.time
			== (Time)1773156000000000, "the day-first text lands on the pinned epoch");
		TheStampedDto single_digit_day_bound = bind_or_stop{TheStampedDto}(
			"{\"created_at_stamp\":\"10/3/2026 15:20\"}"
		);
		assert(single_digit_day_bound.created_at_stamp.time
			== iso_bound.created_at_stamp.time, "a one-digit day and month bind the same instant");
		TheStampedDto zulu_bound = bind_or_stop{TheStampedDto}("{\"created_at_stamp\":\"10/03/2026 15:20Z\"}");
		assert(zulu_bound.created_at_stamp.time
			== iso_bound.created_at_stamp.time, "the single trailing Z binds the same instant");
		assert(@catch(
			from_json{TheStampedDto}("{\"created_at_stamp\":\"10/03/2026 15:20:30Z\"}")
		) == JSON_FIELD_NOT_FOUND, "the day-first grammar is minutes-only: seconds refuse");
		assert(@catch(
			from_json{TheStampedDto}("{\"created_at_stamp\":\"10/03/2026 15:20:60\"}")
		) == JSON_FIELD_NOT_FOUND, "the day-first grammar is minutes-only: a leap second refuses");
		TheStampedDto tz_bound_dto = bind_or_stop{TheStampedDto}("{\"updated_at_stamp\":\"10/03/2026 15:20\"}");
		assert(tz_bound_dto.updated_at_stamp.time
			== iso_bound.created_at_stamp.time, "the TzDateTime arm binds the day-first text to the same instant");
		assert(tz_bound_dto.updated_at_stamp.gmt_offset == 0, "the TzDateTime arm binds the day-first text as UTC");
		assert(@catch(
			from_json{TheStampedDto}("{\"created_at_stamp\":\"10/03/2026\"}")
		) == JSON_FIELD_NOT_FOUND, "a date-only day-first text refuses");
		assert(@catch(
			from_json{TheStampedDto}("{\"created_at_stamp\":\"31/02/2026 10:00\"}")
		) == JSON_FIELD_NOT_FOUND, "february 31 refuses");
		assert(@catch(
			from_json{TheStampedDto}("{\"created_at_stamp\":\"29/02/2025 10:00\"}")
		) == JSON_FIELD_NOT_FOUND, "february 29 of a common year refuses");
		assert(@catch(
			from_json{TheStampedDto}("{\"created_at_stamp\":\"13/13/2026 10:00\"}")
		) == JSON_FIELD_NOT_FOUND, "month 13 refuses");
		assert(@catch(
			from_json{TheStampedDto}("{\"created_at_stamp\":\"10/03/2026 24:00\"}")
		) == JSON_FIELD_NOT_FOUND, "hour 24 refuses");
		assert(@catch(
			from_json{TheStampedDto}("{\"created_at_stamp\":\"10/03/2026 15:20:30.5\"}")
		) == JSON_FIELD_NOT_FOUND, "a fraction refuses");
		assert(@catch(
			from_json{TheStampedDto}("{\"created_at_stamp\":\"10/03/2026 15:20:30.5Z\"}")
		) == JSON_FIELD_NOT_FOUND, "a fraction refuses before the trailing Z");
		assert(@catch(
			from_json{TheStampedDto}("{\"created_at_stamp\":\"10/03/2026 15:20+02:00\"}")
		) == JSON_FIELD_NOT_FOUND, "an offset refuses");
	};
}

fn void pins_the_document_doors() @test
{
	@pool()
	{
		assert(canonicalize(
			"{\"b\":1,\"a\":{\"z\":true,\"y\":[3,1.5,\"q\\\"x\"]}}"
		)!! == "{\"a\":{\"y\":[3,1.5,\"q\\\"x\"],\"z\":true},\"b\":1}", "canonicalize sorts every object's keys bytewise and compacts");
		assert(canonicalize(
			" {\"n\" : null , \"t\" : \"é\" } "
		)!! == "{\"n\":null,\"t\":\"é\"}", "canonicalize drops the whitespace and keeps the UTF-8 run");
		assert(canonicalize("[]")!! == "[]", "an empty array canonicalizes");
		assert(canonicalize("{}")!! == "{}", "an empty object canonicalizes");
		assert(@catch(canonicalize("{\"a\":")) == JSON_BODY_REFUSED, "the malformed text refuses");
			Object*? parsed_document  = parse_document("{\"token\":\"secret\",\"keep\":1}");
			Object* redacted_document = without_keys(parsed_document!!, { "token" });
			assert(to_json{Object*}(
				&redacted_document
			) == "{\"keep\":1}", "the redaction drops the named keys and keeps the rest");
			assert(without_keys_in_json(
				"{\"visible_text\":\"ocr\",\"raw_text\":\"x\",\"room\":\"sala\"}",
				{ "visible_text", "raw_text" }
			)!! == "{\"room\":\"sala\"}", "without_keys_in_json drops named keys from raw JSON text");
			assert(@catch(without_keys_in_json("[1,2]", { "a" })) == JSON_BODY_REFUSED, "without_keys_in_json refuses non-object JSON");
			assert(@catch(from_json{DateTime}("\"2024-02-31T00:00:00Z\"")) == JSON_FIELD_NOT_FOUND, "the year-first stamp refuses a nonexistent day");
			assert(from_json{DateTime}("\"2024-02-29T00:00:00Z\"")!!.format(tmem, DateTimeFormat.DATEONLY) == "2024-02-29", "the year-first stamp accepts the leap day");
			assert(@catch(from_json{DateTime}("\"2023-02-29T00:00:00Z\"")) == JSON_FIELD_NOT_FOUND, "the year-first stamp refuses February 29 off a leap year");
			DateTime pre_epoch_value = from_json{DateTime}("\"1969-12-31T23:59:58.5Z\"")!!;
			assert(to_json{DateTime}(&pre_epoch_value) == "\"1969-12-31T23:59:58.500000Z\"", "the pre-epoch fractional stamp renders the true fraction");
		long[] numbers = bind_or_stop{long[]}("[4,2]");
		assert(numbers.len == 2, "the primitive top-level array binds");
		assert(numbers[0] == 4, "the primitive element binds");
		String? name_text = from_json{String}("\"Bia\"");
		assert(name_text!! == "Bia", "the primitive top-level text binds");
		long? count_number = from_json{long}("42");
		assert(count_number!! == 42, "the primitive top-level number binds");
	};
}

enum TestKind : int (String wire)
{
	HOURS { "hours" },
	DAY   { "day" },
	WEEK  { "week" }
}

struct TestEnumDto
{
	TestKind kind;
	TestKind* optional_kind;
}

fn void test_enum_binds_and_renders_by_wire_name() @test
{
	@pool()
	{
		TestEnumDto dto = { .kind = TestKind.DAY, .optional_kind = null };
		String json     = to_json{TestEnumDto}(&dto);
		assert(json == "{\"kind\":\"day\",\"optional_kind\":null}", "enum renders its wire name, got %s", json);
		TestEnumDto? back = from_json{TestEnumDto}(json);
		assert(@ok(back) && back!!.kind == TestKind.DAY, "enum binds by its wire name");
		TestEnumDto? hours = from_json{TestEnumDto}("{\"kind\":\"hours\"}");
		assert(@ok(hours) && hours!!.kind == TestKind.HOURS, "hours binds to HOURS");
		TestEnumDto? bad = from_json{TestEnumDto}("{\"kind\":\"nope\"}");
		assert(@catch(bad), "an unknown enum name faults");
		TestEnumDto? wrong_type = from_json{TestEnumDto}("{\"kind\":3}");
		assert(@catch(wrong_type), "a non-string enum value faults");
	};
}

struct TestMinute
{
	long minutes;
}

fn void? TestMinute.json_decode(&self, Object* node)
{
	if (!node.is_string())
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	String text = node.s;
	sz? colon   = text.index_of_char(':');
	if (@catch(colon))
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	long? hour   = text[:colon!!].to_long();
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
		String json      = to_json{TestClockDto}(&dto);
		assert(json == "{\"open\":\"08:00\"}", "codec encodes typed minutes to clock text, got %s", json);
		TestClockDto? back = from_json{TestClockDto}("{\"open\":\"08:00\"}");
		assert(@ok(back) && back!!.open.minutes == 480, "codec decodes clock text to typed minutes");
		TestClockDto? bad = from_json{TestClockDto}("{\"open\":\"nope\"}");
		assert(@catch(bad), "a malformed clock faults");
	};
}

struct TestPair
{
	TestMinute open;
	TestMinute close;
}

fn void? TestPair.json_decode(&self, Object* node)
{
	if (!node.is_array() || node.get_len() != 2)
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	self.open.json_decode(node.get_at(0))!;
	self.close.json_decode(node.get_at(1))!;
}

fn Object* TestPair.encode(&self)
{
	Object* pair_array = object::new_array(tmem);
	pair_array.push(self.open.encode());
	pair_array.push(self.close.encode());
	return pair_array;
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
		String json     = to_json{TestPairDto}(&dto);
		assert(json
			== "{\"window\":[\"08:00\",\"21:00\"]}", "a pair codec renders as an array of clock texts, got %s", json);
		TestPairDto? back = from_json{TestPairDto}("{\"window\":[\"08:00\",\"21:00\"]}");
		assert(@ok(
			back
		) && back!!.window.open.minutes
			== 480 && back!!.window.close.minutes == 1260, "a pair codec decodes the array to typed minutes");
	};
}


struct TestAnyDto
{
	long* count;
	any* coordinate;
	any* listing_ids;
	String* label;
}

fn void test_any_binds_and_renders_the_native_scalar_or_list() @test
{
	@pool()
	{
		TestAnyDto? body = from_json{TestAnyDto}(
			"{\"count\":3,\"coordinate\":-23.5,\"listing_ids\":[7,9],\"label\":\"near\"}"
		);
		assert(@ok(body), "the any members bind");
		TestAnyDto dto       = body!!;
		double number_sample = 0.0;
		String text_sample   = "";
		assert(dto.count != null && *dto.count == 3, "the plain long binds");
		assert(dto.coordinate != null && dto.coordinate.type == @typeid(
			number_sample
		), "the number any holds a double");
		assert(dto.coordinate != null && *(double*)dto.coordinate.ptr == -23.5, "the number any carries its value");
		assert(dto.label != null && *dto.label == "near", "the plain text binds beside the anys");
		assert(dto.listing_ids != null, "the integer array any binds");
		long[]* ids = (long[]*)dto.listing_ids.ptr;
		assert(ids.len == 2 && (*ids)[1] == 9, "the integer array any carries the list");
		TestAnyDto? text_body = from_json{TestAnyDto}("{\"coordinate\":\"-23,5\"}");
		assert(@ok(
			text_body
		) && text_body!!.coordinate != null && text_body!!.coordinate.type == @typeid(
			text_sample
		), "a text coordinate any holds the text");
		assert(to_json{TestAnyDto}(
			&dto
		) == "{\"count\":3,\"coordinate\":-23.5,\"listing_ids\":[7,9],\"label\":\"near\"}", "the anys render their held native value");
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
		String json         = to_json{TestDateOnlyDto}(&dto);
		assert(json == "{\"day\":\"2026-03-02\"}", "the date grain renders DATEONLY, got %s", json);
		TestDateOnlyDto? back = from_json{TestDateOnlyDto}("{\"day\":\"2026-03-02\"}");
		assert(@ok(
			back
		) && back!!.day.time == (Time)1772409600000000, "a date-only text binds back to the same midnight");
	};
}
fn void pins_the_maybe_members_write_values_and_nulls() @test
{
	@pool()
	{
		String[1] photos_storage = { "c.jpg" };
		DateTime deleted_stamp = { .year = 2024, .month = Month.FEBRUARY, .day = 29, .hour = 12, .min = 30 };
		TheMaybeDto filled = {
			.title_text = "Casa Verde",
			.note_text = { .value = "vista para o mar", .has_value = true },
			.nightly_price = { .value = 320.5, .has_value = true },
			.view_count = { .value = 7, .has_value = true },
			.deleted_at_stamp = { .value = deleted_stamp, .has_value = true },
			.photo_url_texts = { .value = photos_storage[..], .has_value = true },
		};
		String filled_json = to_json{TheMaybeDto}(&filled);
		assert(filled_json == THE_MAYBE_WIRE_TEXT, "the filled maybe members render the golden, got %s", filled_json);

		TheMaybeDto cleared = { .title_text = "Casa Verde" };
		String cleared_json = to_json{TheMaybeDto}(&cleared);
		assert(cleared_json == THE_MAYBE_NULLS_WIRE_TEXT, "the absent maybe members render null, got %s", cleared_json);
	};
}

fn void pins_the_maybe_round_trip_is_byte_exact() @test
{
	@pool()
	{
		TheMaybeDto bound_dto = bind_or_stop{TheMaybeDto}(THE_MAYBE_WIRE_TEXT);
		assert(to_json{TheMaybeDto}(&bound_dto) == THE_MAYBE_WIRE_TEXT, "the maybe round trip is byte-exact");
		assert(bound_dto.note_text.has_value, "the present string stays present");
		assert(bound_dto.view_count.value == 7, "the present long binds the value");

		TheMaybeDto nulls_dto = bind_or_stop{TheMaybeDto}(THE_MAYBE_NULLS_WIRE_TEXT);
		assert(to_json{TheMaybeDto}(&nulls_dto) == THE_MAYBE_NULLS_WIRE_TEXT, "the null round trip is byte-exact");
		assert(!nulls_dto.note_text.has_value, "an explicit null clears the slot");
		assert(!nulls_dto.deleted_at_stamp.has_value, "an explicit null clears the stamp");

		TheMaybeDto absent_dto = bind_or_stop{TheMaybeDto}("{\"title_text\":\"Casa Verde\"}");
		assert(!absent_dto.nightly_price.has_value, "an absent key leaves the slot absent");
		assert(!absent_dto.photo_url_texts.has_value, "an absent key leaves the slice absent");
	};
}

fn void pins_the_maybe_tags_walk_the_same_wire() @test
{
	@pool()
	{
		TheMaybeTagsDto present = {
			.miles = { .value = 18.5, .has_value = true },
			.result = { .value = "{\"inner\":42}", .has_value = true },
		};
		String present_json = to_json{TheMaybeTagsDto}(&present);
		assert(present_json == THE_MAYBE_TAGS_PRESENT_WIRE_TEXT, "the maybe tags render the golden, got %s", present_json);

		TheMaybeTagsDto absent = { };
		String absent_json = to_json{TheMaybeTagsDto}(&absent);
		assert(absent_json == THE_MAYBE_TAGS_ABSENT_WIRE_TEXT, "the absent maybe tags vanish, got %s", absent_json);

		TheMaybeTagsDto bound_tags = bind_or_stop{TheMaybeTagsDto}(THE_MAYBE_TAGS_PRESENT_WIRE_TEXT);
		assert(bound_tags.miles.value == 18.5, "the tagged maybe binds the number");
		assert(bound_tags.result.has_value, "the tagged maybe binds the raw text");
	};
}

struct TheRangeDto
{
	int room_count;
	uint view_count;
	short floor_count;
	ushort gate_count;
	int[2] window_numbers;
	List{int} extra_numbers;
	Maybe{int} late_count;
	Maybe{uint} bonus_count;
}

fn void pins_the_out_of_range_whole_numbers_refuse() @test
{
	@pool()
	{
		assert(@catch(
			from_json{TheRangeDto}("{\"room_count\":4294967298}")
		) == JSON_FIELD_NOT_FOUND, "a whole number past the int slot refuses");
		assert(@catch(
			from_json{TheRangeDto}("{\"room_count\":2147483648}")
		) == JSON_FIELD_NOT_FOUND, "int max plus one refuses");
		assert(@catch(
			from_json{TheRangeDto}("{\"room_count\":-2147483649}")
		) == JSON_FIELD_NOT_FOUND, "int min minus one refuses");
		assert(@catch(
			from_json{TheRangeDto}("{\"view_count\":-1}")
		) == JSON_FIELD_NOT_FOUND, "a negative whole number refuses on the unsigned slot");
		assert(@catch(
			from_json{TheRangeDto}("{\"view_count\":4294967296}")
		) == JSON_FIELD_NOT_FOUND, "uint max plus one refuses");
		assert(@catch(
			from_json{TheRangeDto}("{\"floor_count\":32768}")
		) == JSON_FIELD_NOT_FOUND, "a whole number past the short slot refuses");
		assert(@catch(
			from_json{TheRangeDto}("{\"gate_count\":65536}")
		) == JSON_FIELD_NOT_FOUND, "a whole number past the ushort slot refuses");
		assert(@catch(
			from_json{TheRangeDto}("{\"window_numbers\":[1,2147483648]}")
		) == JSON_FIELD_NOT_FOUND, "an out-of-range element refuses inside the fixed array");
		assert(@catch(
			from_json{TheRangeDto}("{\"extra_numbers\":[2147483648]}")
		) == JSON_FIELD_NOT_FOUND, "an out-of-range element refuses inside the list");
		assert(@catch(
			from_json{TheRangeDto}("{\"late_count\":2147483648}")
		) == JSON_FIELD_NOT_FOUND, "an out-of-range value refuses inside the maybe");
		assert(@catch(
			from_json{TheRangeDto}("{\"bonus_count\":4294967296}")
		) == JSON_FIELD_NOT_FOUND, "an out-of-range unsigned value refuses inside the maybe");
		assert(@catch(
			from_json{int[]}("[2147483648]")
		) == JSON_FIELD_NOT_FOUND, "an out-of-range element refuses inside the slice");
		TheRangeDto bound_dto = bind_or_stop{TheRangeDto}(
			"{\"room_count\":2147483647,\"view_count\":4294967295,\"floor_count\":32767,\"gate_count\":65535,\"window_numbers\":[2147483647,-2147483648],\"extra_numbers\":[2147483646],\"late_count\":-2147483648,\"bonus_count\":4294967295}"
		);
		assert(bound_dto.room_count == 2147483647, "int max binds");
		assert(bound_dto.view_count == 4294967295, "uint max binds");
		assert(bound_dto.floor_count == 32767 && bound_dto.gate_count == 65535, "the narrow slots bind their maxima");
		assert(bound_dto.window_numbers[0] == 2147483647
			&& bound_dto.window_numbers[1] == -2147483648, "the fixed array binds the int extremes");
		assert(bound_dto.extra_numbers.len() == 1
			&& bound_dto.extra_numbers[0] == 2147483646, "the list binds an in-range element");
		assert(bound_dto.late_count.value == -2147483648, "int min binds inside the maybe");
		assert(bound_dto.bonus_count.value == 4294967295, "uint max binds inside the maybe");
		int[] bound_view = bind_or_stop{int[]}("[2147483647]");
		assert(bound_view.len == 1 && bound_view[0] == 2147483647, "the slice binds an in-range element");
	};
}

fn void pins_the_stamp_range_laws_refuse() @test
{
	@pool()
	{
		assert(@catch(
			from_json{TheStampedDto}("{\"created_at_stamp\":\"99999-01-01T00:00:00Z\"}")
		) == JSON_FIELD_NOT_FOUND, "a five-digit year refuses");
		assert(@catch(
			from_json{TheStampedDto}("{\"created_at_stamp\":\"2024-02-29T12:00:00+25:00\"}")
		) == JSON_FIELD_NOT_FOUND, "offset hour 25 refuses");
		assert(@catch(
			from_json{TheStampedDto}("{\"created_at_stamp\":\"2024-02-29T12:00:00+23:60\"}")
		) == JSON_FIELD_NOT_FOUND, "offset minute 60 refuses");
		TheStampedDto far_bound_dto = bind_or_stop{TheStampedDto}(
			"{\"created_at_stamp\":\"9999-12-31T23:59:59+23:59\"}"
		);
		assert(far_bound_dto.created_at_stamp.time
			== (Time)253402214459000000, "the maximum year and offset bind the pinned instant");
	};
}
