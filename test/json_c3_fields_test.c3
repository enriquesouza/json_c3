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
