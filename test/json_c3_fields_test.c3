module json_c3;

import std::collections::object;

fn void pins_the_first_absent_field_walk() @test
{
	@pool()
	{
		Object*? document = parse_document("{\"check_in_date\":1,\"client_id\":3}");
		if (catch document)
		{
			unreachable("the document parses");
		}
		String absent_field = "";
		assert(find_the_first_absent_field(document, { "check_in_date", "listing_id", "client_id" }, &absent_field), "the walk finds the absent field");
		assert(absent_field == "listing_id", "the first absent field in order wins");
		assert(!find_the_first_absent_field(document, { "check_in_date", "client_id" }, &absent_field), "the full field set passes");
		assert(!find_the_first_absent_field(document, { "", "check_in_date" }, &absent_field), "the empty name never counts as absent");
		Object*? null_document = parse_document("{\"listing_id\":null}");
		if (catch null_document)
		{
			unreachable("the null document parses");
		}
		assert(!find_the_first_absent_field(null_document, { "listing_id" }, &absent_field), "the explicit null counts as present");
		Object*? array_document = parse_document("[1,2]");
		if (catch array_document)
		{
			unreachable("the array parses");
		}
		assert(find_the_first_absent_field(array_document, { "listing_id" }, &absent_field), "a non-object document lacks every required field");
		assert(absent_field == "listing_id", "the non-object walk names the first required field");
	};
}

fn void pins_the_first_absent_field_walk_from_the_text() @test
{
	@pool()
	{
		String absent_field = "";
		assert(find_the_first_absent_field_in_json("{\"check_in_date\":1,\"client_id\":3}", { "check_in_date", "listing_id", "client_id" }, &absent_field), "the text walk finds the absent field");
		assert(absent_field == "listing_id", "the first absent field in order wins");
		assert(!find_the_first_absent_field_in_json("{\"listing_id\":null}", { "listing_id" }, &absent_field), "the explicit null counts as present");
		assert(find_the_first_absent_field_in_json("not json", { "", "listing_id" }, &absent_field), "text that does not parse lacks every field");
		assert(absent_field == "listing_id", "the unparsable walk names the first named field");
	};
}

fn void pins_the_missing_field_error_text() @test
{
	@pool()
	{
		assert(missing_field_error_text("listing_id", "{\"a\":1}") == "missing field `listing_id` at line 1 column 7", "the one line position is the text length");
		assert(missing_field_error_text("listing_id", "{\"a\":1}  \r\n") == "missing field `listing_id` at line 1 column 7", "the trailing blanks never count");
		assert(missing_field_error_text("listing_id", "{\n  \"a\": 1\n}") == "missing field `listing_id` at line 3 column 1", "the line and column follow the last newline");
	};
}
