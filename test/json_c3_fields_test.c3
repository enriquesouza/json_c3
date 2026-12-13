module json_c3;

import std::collections::object;

fn void pins_the_first_absent_field_walk() @test
{
	@pool()
	{
		Object*? document = parse_document(tmem, "{\"delivery_date\":1,\"client_id\":3}");
		if (catch document)
		{
			unreachable("the document parses");
		}
		assert((find_the_first_absent_field(document, { "delivery_date", "product_id", "client_id" }) ?? "") == "product_id", "the first absent field in order wins");
		assert(@catch(find_the_first_absent_field(document, { "delivery_date", "client_id" })) == NOT_FOUND, "the full field set passes");
		assert(@catch(find_the_first_absent_field(document, { "", "delivery_date" })) == NOT_FOUND, "the empty name never counts as absent");
		Object*? null_document = parse_document(tmem, "{\"product_id\":null}");
		if (catch null_document)
		{
			unreachable("the null document parses");
		}
		assert(@catch(find_the_first_absent_field(null_document, { "product_id" })) == NOT_FOUND, "the explicit null counts as present");
		Object*? array_document = parse_document(tmem, "[1,2]");
		if (catch array_document)
		{
			unreachable("the array parses");
		}
		assert((find_the_first_absent_field(array_document, { "product_id" }) ?? "") == "product_id", "a non-object document lacks every required field");
	};
}

fn void pins_the_first_absent_field_walk_from_the_text() @test
{
	@pool()
	{
		String absent_field = "";
		assert(find_the_first_absent_field_in_json("{\"delivery_date\":1,\"client_id\":3}", { "delivery_date", "product_id", "client_id" }, &absent_field), "the text walk finds the absent field");
		assert(absent_field == "product_id", "the first absent field in order wins");
		assert(!find_the_first_absent_field_in_json("{\"product_id\":null}", { "product_id" }, &absent_field), "the explicit null counts as present");
		assert(find_the_first_absent_field_in_json("not json", { "", "product_id" }, &absent_field), "text that does not parse lacks every field");
		assert(absent_field == "product_id", "the unparsable walk names the first named field");
	};
}

fn void pins_the_missing_field_error_text() @test
{
	@pool()
	{
		assert(missing_field_error_text("product_id", "{\"a\":1}") == "missing field `product_id` at line 1 column 7", "the one line position is the text length");
		assert(missing_field_error_text("product_id", "{\"a\":1}  \r\n") == "missing field `product_id` at line 1 column 7", "the trailing blanks never count");
		assert(missing_field_error_text("product_id", "{\n  \"a\": 1\n}") == "missing field `product_id` at line 3 column 1", "the line and column follow the last newline");
	};
}
