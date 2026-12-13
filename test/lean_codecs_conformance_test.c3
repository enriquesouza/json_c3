module json_c3;

import std::math;
import std::time;
import std::collections::object;

struct LeanCodecsRealNormVector
{
	String input_text;
	String expected_output;
}

struct LeanCodecsWithoutKeysVector
{
	String input_text;
	String removed_key;
	bool expect_err;
	String expected_canonical;
}

struct LeanCodecsRawHolder
{
	String* raw_val @JsonRaw;
}

struct LeanCodecsZeroInitHolder
{
	int count;
	String label;
}

const LeanCodecsRealNormVector[12] LEAN_CODECS_REAL_NORM_VECTORS = {
	{ .input_text = "42", .expected_output = "42.0" },
	{ .input_text = "-7", .expected_output = "-7.0" },
	{ .input_text = "0", .expected_output = "0.0" },
	{ .input_text = "3.14", .expected_output = "3.14" },
	{ .input_text = "-0.001", .expected_output = "-0.001" },
	{ .input_text = "1e+05", .expected_output = "1e5" },
	{ .input_text = "1E+05", .expected_output = "1e5" },
	{ .input_text = "1e-05", .expected_output = "1e-5" },
	{ .input_text = "1E-00", .expected_output = "1e-0" },
	{ .input_text = "1e+00", .expected_output = "1e0" },
	{ .input_text = "1.5e+00", .expected_output = "1.5e0" },
	{ .input_text = "-1.25E-03", .expected_output = "-1.25e-3" }
};

const LeanCodecsWithoutKeysVector[6] LEAN_CODECS_WITHOUT_KEYS_VECTORS = {
	{ .input_text = "", .removed_key = "password", .expect_err = true, .expected_canonical = "" },
	{ .input_text = "[1,2]", .removed_key = "password", .expect_err = true, .expected_canonical = "" },
	{ .input_text = "\"text\"", .removed_key = "password", .expect_err = true, .expected_canonical = "" },
	{ .input_text = "{\"password\":\"secret\",\"user\":\"alice\"}", .removed_key = "password", .expect_err = false, .expected_canonical = "{\"user\":\"alice\"}" },
	{ .input_text = "{\"password\":\"secret\",\"nested\":{\"password\":\"inner\"},\"user\":\"alice\"}", .removed_key = "password", .expect_err = false, .expected_canonical = "{\"nested\":{\"password\":\"inner\"},\"user\":\"alice\"}" },
	{ .input_text = "{\"a\":1,\"b\":2}", .removed_key = "missing", .expect_err = false, .expected_canonical = "{\"a\":1,\"b\":2}" }
};

fn void lean_codecs_normalize_real_conformance() @test
{
	@pool()
	{
		foreach (idx, vec : LEAN_CODECS_REAL_NORM_VECTORS)
		{
			String actual = normalize_the_real_number_wire_text(vec.input_text);
			assert(actual == vec.expected_output, "real norm vector %d mismatch", idx);
			String second = normalize_the_real_number_wire_text(actual);
			assert(second == actual, "real norm idempotence vector %d failed", idx);
		}
		assert(the_real_number_wire_text(bitcast((ulong)0x7ff8000000000000, double)) == "null", "NaN wire text mismatch");
		assert(the_real_number_wire_text(bitcast((ulong)0x7ff0000000000000, double)) == "null", "+Inf wire text mismatch");
		assert(the_real_number_wire_text(bitcast((ulong)0xfff0000000000000, double)) == "null", "-Inf wire text mismatch");
		double[6] finites = { 0.0, -0.0, 1.0, 0.1, 1e20, -1e-5 };
		foreach (idx, v : finites)
		{
			String wire = the_real_number_wire_text(v);
			assert(check_if_the_text_is_a_json_value(wire), "finite float %d invalid json", idx);
			if (try parsed = wire.to_double())
			{
				assert(parsed == v, "finite float %d roundtrip mismatch", idx);
			}
			else
			{
				assert(false, "finite float %d to_double failed", idx);
			}
		}
	};
}

fn void lean_codecs_stamps_and_tz_conformance() @test
{
	@pool()
	{
		TzDateTime tz_plus = read_the_tz_date_time_from_the_stamp_text("2024-01-01T12:30:45+05:30")!!;
		assert(tz_plus.gmt_offset == 0, "TzDateTime parser must discard offset");
		DateTime neg_sub = read_the_date_time_from_the_stamp_text("1969-12-31T23:59:59.500000Z")!!;
		assert(neg_sub.year == 1969 && neg_sub.month == Month.DECEMBER && neg_sub.day == 31, "negative sub-second floors to the previous second year/month/day");
		assert(neg_sub.hour == 23 && neg_sub.min == 59 && neg_sub.sec == 59 && neg_sub.usec == 500000, "negative sub-second floors to a non-negative usec");
		DString out = dstring::temp();
		append_the_json_stamp(&out, neg_sub, JsonDtFormat.DEFAULT);
		assert(out.str_view() == "\"1969-12-31T23:59:59.500000Z\"", "append DEFAULT negative usec normalization");
		DateTime boundary_neg = read_the_date_time_from_the_stamp_text("0000-01-01T00:00:00+23:59")!!;
		assert(boundary_neg.year == -1, "0000+23:59 shifts into year -1");
		DateTime boundary_hi = read_the_date_time_from_the_stamp_text("9999-12-31T23:59:59-23:59")!!;
		assert(boundary_hi.year == 10000, "9999-23:59 shifts into year 10000");
		out.clear();
		DateTime dt_time = read_the_date_time_from_the_stamp_text("2024-05-06T12:30:45Z")!!;
		append_the_json_stamp(&out, dt_time, JsonDtFormat.TIME);
		assert(out.str_view() == "\"12:30\"", "TIME format drops seconds");
	};
}

fn void lean_codecs_json_raw_and_canonicalize_conformance() @test
{
	@pool()
	{
		LeanCodecsRawHolder raw_null = { .raw_val = null };
		assert(to_json{LeanCodecsRawHolder}(&raw_null) == "{\"raw_val\":null}", "JsonRaw null mismatch");
		String empty_str = "";
		LeanCodecsRawHolder raw_empty = { .raw_val = &empty_str };
		assert(to_json{LeanCodecsRawHolder}(&raw_empty) == "{}", "JsonRaw empty string must omit member");
		String inj_str = "1,\"admin\":true";
		LeanCodecsRawHolder raw_inj = { .raw_val = &inj_str };
		String inj_json = to_json{LeanCodecsRawHolder}(&raw_inj);
		Object* inj_doc = parse_document(tmem, inj_json)!!;
		assert(inj_doc.has_key("raw_val") && inj_doc.has_key("admin"), "JsonRaw injection vector mismatch");
		String c1 = canonicalize(tmem, "{\"b\":1,\"a\":2}")!!;
		assert(c1 == "{\"a\":2,\"b\":1}", "canonicalize sort mismatch");
		String c2 = canonicalize(tmem, c1)!!;
		assert(c2 == c1, "canonicalize idempotence mismatch");
		String c_dup = canonicalize(tmem, "{\"a\":1,\"a\":2}")!!;
		assert(c_dup == "{\"a\":2}", "canonicalize last-wins mismatch");
		String? c_bad = canonicalize(tmem, "{");
		assert(@catch(c_bad) == JSON_BODY_REFUSED, "canonicalize must refuse invalid JSON");
	};
}

fn void lean_codecs_without_keys_and_narrowing_conformance() @test
{
	@pool()
	{
		foreach (idx, vec : LEAN_CODECS_WITHOUT_KEYS_VECTORS)
		{
			String[1] keys = { vec.removed_key };
			String? redacted = without_keys_in_json(vec.input_text, keys[..]);
			if (vec.expect_err)
			{
				assert(@catch(redacted) == JSON_BODY_REFUSED, "without_keys err vector %d mismatch", idx);
			}
			else
			{
				String canon = canonicalize(tmem, redacted!!)!!;
				assert(canon == vec.expected_canonical, "without_keys vector %d mismatch", idx);
			}
		}
		assert((from_json{ichar}("-128") ?? 0) == -128, "ichar min");
		assert(@catch(from_json{ichar}("-129")) == JSON_FIELD_NOT_FOUND, "ichar underflow");
		assert(@catch(from_json{ichar}("128")) == JSON_FIELD_NOT_FOUND, "ichar overflow");
		assert((from_json{char}("255") ?? 0) == 255, "uchar max");
		assert(@catch(from_json{char}("-1")) == JSON_FIELD_NOT_FOUND, "uchar neg");
		assert(@catch(from_json{char}("256")) == JSON_FIELD_NOT_FOUND, "uchar overflow");
		assert(@catch(from_json{int}("2147483648")) == JSON_FIELD_NOT_FOUND, "int overflow");
		assert(@catch(from_json{LeanCodecsZeroInitHolder}("[]")) == JSON_BODY_REFUSED, "struct requires map");
		LeanCodecsZeroInitHolder zero_val = from_json{LeanCodecsZeroInitHolder}("{}")!!;
		assert(zero_val.count == 0 && zero_val.label.len == 0, "missing fields zero init");
	};
}
