module json_c3;

import std::collections;
import std::collections::object;
import std::collections::list;
import std::encoding::json;
import std::sort;
import std::time;
import std::time::datetime;

excuse { JSON_BODY_REFUSED, JSON_FIELD_NOT_FOUND, }
const sz JSON_MAXIMUM_NESTING_DEPTH = 127;

const long JSON_ONE_DAY_IN_SECONDS  = 86400;
const long JSON_ONE_HOUR_IN_SECONDS = 3600;

macro bool has_json_codec($Ty) @const
{
	$if $Ty::kind == TypeKind.STRUCT || $Ty::kind == TypeKind.TYPEDEF:
		$foreach $method : $Ty::methods:
			$if $method == "json_decode":
				return true;
			$endif
		$endforeach
	$endif
	return false;
}

macro Value? from_json(String json_text) <Value>
{
	Object*? document = parse_document(json_text);
	if (catch document)
	{
		return JSON_BODY_REFUSED~;
	}
	Value bound_value;
	$if Value::kind == TypeKind.STRUCT && !Value::is_generic(
		List
	) && !Value::is_generic(HashMap) && !Value::is_generic(SortedMap) && Value != Object && Value != DateTime && Value != TzDateTime && !has_json_codec(Value):
		if (!document.is_map())
		{
			return JSON_BODY_REFUSED~;
		}
	$endif
	bind_the_json_value{Value}(document, &bound_value)!;
	return bound_value;
}

fn Object*? parse_document(String json_text)
{
	if (json_text.len == 0 || !stays_within_the_nesting_law(json_text))
	{
		return JSON_BODY_REFUSED~;
	}
	json::max_depth = (int)(JSON_MAXIMUM_NESTING_DEPTH + 1);
	Object*? document = json::parse(tmem, json_text, JsonFlavor.JSON);
	if (@catch(document))
	{
		return JSON_BODY_REFUSED~;
	}
	return document;
}

fn bool check_if_the_text_is_a_json_value(String json_text)
{
	return @ok(parse_document(json_text));
}

fn bool find_the_first_absent_field(Object* document, String[] required_fields, String* out_absent_field)
{
	if (document == null)
	{
		return false;
	}
	foreach (String field : required_fields)
	{
		if (field.len == 0)
		{
			continue;
		}
		if (document.has_key(field))
		{
			continue;
		}
		if (out_absent_field != null)
		{
			*out_absent_field = field;
		}
		return true;
	}
	return false;
}

fn bool find_the_first_absent_field_in_json(String json_text, String[] required_fields, String* out_absent_field)
{
	Object*? document = parse_document(json_text);
	if (catch document)
	{
		Object* empty_document = object::new_obj(tmem);
		return find_the_first_absent_field(empty_document, required_fields, out_absent_field);
	}
	return find_the_first_absent_field(document, required_fields, out_absent_field);
}

fn String missing_field_error_text(String field_name, String json_text)
{
	String consumed_text = json_text.trim_right();
	long line_number = 1 + (long)consumed_text.count("\n");
	sz line_start_index = 0;
	if (try last_newline_index = consumed_text.rindex_of_char('\n'))
	{
		line_start_index = last_newline_index + 1;
	}
	return string::tformat("missing field `%s` at line %d column %d", field_name, line_number, consumed_text.len - line_start_index);
}

fn String? canonicalize(String json_text)
{
	Object*? document = parse_document(json_text);
	if (catch document)
	{
		return JSON_BODY_REFUSED~;
	}
	DString out = dstring::temp();
	write_the_document_value(&out, document, true);
	return out.str_view();
}

fn Object* without_keys(Object* document, String[] removed_key_texts)
{
	Object* redacted_document = object::new_obj(tmem);
	document.@each_entry(; String key_text, Object* member_value)
	{
		if (!array::contains(removed_key_texts, key_text))
		{
			redacted_document.set(key_text, member_value);
		}
	};
	return redacted_document;
}

fn String? without_keys_in_json(String json_text, String[] removed_key_texts)
{
	Object*? document = parse_document(json_text);
	if (catch document)
	{
		return JSON_BODY_REFUSED~;
	}
	if (!document.is_map())
	{
		return JSON_BODY_REFUSED~;
	}
	Object* redacted_document = without_keys(document, removed_key_texts);
	return to_json{Object*}(&redacted_document);
}

fn int compare_the_texts_bytewise(String first_text, String second_text)
{
	return first_text.compare_to(second_text);
}

fn bool stays_within_the_nesting_law(String text)
{
	sz nesting_depth               = 0;
	bool inside_string_flag        = false;
	bool next_byte_is_escaped_flag = false;
	foreach (single_byte : text)
	{
		if (inside_string_flag)
		{
			if (next_byte_is_escaped_flag)
			{
				next_byte_is_escaped_flag = false;
			}
			else if (single_byte == '\\')
			{
				next_byte_is_escaped_flag = true;
			}
			else if (single_byte == '"')
			{
				inside_string_flag = false;
			}
			continue;
		}
		if (single_byte == '"')
		{
			inside_string_flag = true;
		}
		else if (single_byte == '[' || single_byte == '{')
		{
			nesting_depth += 1;
			if (nesting_depth > JSON_MAXIMUM_NESTING_DEPTH)
			{
				return false;
			}
		}
		else if (single_byte == ']' || single_byte == '}')
		{
			if (nesting_depth == 0)
			{
				return false;
			}
			nesting_depth -= 1;
		}
	}
	return true;
}

fn void write_the_document_value(DString* out, Object* node, bool sort_keys_flag)
{
	if (node.is_null())
	{
		out.append("null");
		return;
	}
	if (node.is_string())
	{
		append_the_json_string(out, node.s);
		return;
	}
	if (node.is_bool())
	{
		out.append(node.b ? "true" : "false");
		return;
	}
	if (node.is_float())
	{
		out.append(the_real_number_wire_text(node.f));
		return;
	}
	if (node.is_int())
	{
		out.appendf("%d", node.i);
		return;
	}
	if (node.is_array())
	{
		out.append("[");
		sz element_count = node.get_len();
		for (sz element_index = 0; element_index < element_count; element_index += 1)
		{
			if (element_index > 0)
			{
				out.append(",");
			}
			write_the_document_value(out, node.get_at(element_index), sort_keys_flag);
		}
		out.append("]");
		return;
	}
	out.append("{");
	if (sort_keys_flag)
	{
		List{String} key_texts = { .allocator = tmem };
		node.@each_entry(; String key_text, Object* member_value)
		{
			key_texts.push(key_text);
		};
		sort::insertionsort(key_texts.array_view());
		foreach (key_index, key_text : key_texts.array_view())
		{
			if (key_index > 0)
			{
				out.append(",");
			}
			append_the_json_string(out, key_text);
			out.append(":");
			Object*? member_value = node.get(key_text);
			if (catch member_value)
			{
				out.append("null");
			}
			else
			{
				write_the_document_value(out, member_value, sort_keys_flag);
			}
		}
	}
	else
	{
		bool first_entry_flag = true;
		node.@each_entry(; String key_text, Object* member_value)
		{
			if (!first_entry_flag)
			{
				out.append(",");
			}
			first_entry_flag = false;
			append_the_json_string(out, key_text);
			out.append(":");
			write_the_document_value(out, member_value, sort_keys_flag);
		};
	}
	out.append("}");
}

macro void? @bind_the_json_members($Type, Object* node, #slot)
{
	$foreach $field : $Type::members:
		{
			$if !$field.has_tag("json_skip"):
				if (try Object* found_value = node.get(@the_wire_key_of_the_member($field)))
				{
					$if $field.has_tag("json_raw"):
						if (!found_value.is_null())
						{
							Object* raw_node = found_value;
							String raw_text  = to_json{Object*}(&raw_node);
							var $FieldType = $field.type;
							$if $FieldType::is_generic(Maybe):
								Maybe{String}* raw_maybe_slot = &#slot.$field;
								raw_maybe_slot.set(raw_text);
							$else
								String* raw_text_slot = alloc::clone(tmem, raw_text);
								String** raw_slot = &#slot.$field;
								*raw_slot = raw_text_slot;
							$endif
						}
					$else
						bind_the_json_value{$field.type}(found_value, &#slot.$field)!;
					$endif
				}
			$endif
		}
	$endforeach
}

fn void? bind_the_json_maybe(Object* node, MaybeSlot* slot)<MaybeSlot>
{
	if (node.is_null())
	{
		slot.reset();
		return;
	}
	var $Inner = MaybeSlot::generic_args[0];
	$Inner inner_value;
	bind_the_json_value{$Inner}(node, &inner_value)!;
	slot.set(inner_value);
}

fn void? bind_the_json_value(Object* node, Slot* slot)<Slot>
{
	$if has_json_codec(Slot):
		slot.json_decode(node)!;
		return;
	$endif
	$switch Slot::kind:
		$case CONSTDEF:
		$case TYPEDEF:
			$if Slot == String:
				if (!node.is_string())
				{
					return JSON_FIELD_NOT_FOUND~;
				}
				*slot = node.s;
			$else
				var $Inner = Slot::inner;
				bind_the_json_value{$Inner}(node, ($Inner*)slot)!;
			$endif
		$case SIGNED_INT:
			if (!node.is_int())
			{
				return JSON_FIELD_NOT_FOUND~;
			}
			Slot narrowed_value = (Slot)node.i;
			if ((long)narrowed_value != node.i)
			{
				return JSON_FIELD_NOT_FOUND~;
			}
			*slot = narrowed_value;
		$case UNSIGNED_INT:
			if (!node.is_int() || node.i < 0)
			{
				return JSON_FIELD_NOT_FOUND~;
			}
			Slot narrowed_value = (Slot)node.i;
			if ((long)narrowed_value != node.i)
			{
				return JSON_FIELD_NOT_FOUND~;
			}
			*slot = narrowed_value;
		$case FLOAT:
			if (!node.is_float() && !node.is_int())
			{
				return JSON_FIELD_NOT_FOUND~;
			}
			*slot = (Slot)(node.is_float() ? node.f : (double)(long)node.i);
		$case BOOL:
			if (!node.is_bool())
			{
				return JSON_FIELD_NOT_FOUND~;
			}
			*slot = node.b;
		$case ENUM:
			if (!node.is_string())
			{
				return JSON_FIELD_NOT_FOUND~;
			}
			Slot? matched_enum = Slot::lookup_field(wire, node.s);
			if (catch matched_enum)
			{
				return JSON_FIELD_NOT_FOUND~;
			}
			*slot = matched_enum;
		$case STRUCT:
			$if Slot::is_generic(Maybe):
				bind_the_json_maybe{Slot}(node, slot)!;
			$else
			$if Slot::is_generic(List):
				bind_the_json_value_list{Slot}(node, slot)!;
			$else
				bind_the_json_value_structure{Slot}(node, slot)!;
			$endif
			$endif
			return;
		$case ANY:
			if (node.is_int())
			{
				*slot = alloc::clone(tmem, (double)node.i);
				return;
			}
			if (node.is_float())
			{
				*slot = alloc::clone(tmem, node.f);
				return;
			}
			if (node.is_string())
			{
				*slot = alloc::clone(tmem, node.s);
				return;
			}
			if (node.is_bool())
			{
				*slot = alloc::clone(tmem, node.b);
				return;
			}
			if (node.is_array())
			{
				sz element_count     = node.get_len();
				long[] numbers = alloc::new_array(tmem, long, element_count);
				for (sz element_index = 0; element_index < element_count; element_index += 1)
				{
					Object* element = node.get_at(element_index);
					if (!element.is_int())
					{
						return JSON_FIELD_NOT_FOUND~;
					}
					numbers[element_index] = (long)element.i;
				}
				*slot = alloc::clone(tmem, numbers);
				return;
			}
			return JSON_FIELD_NOT_FOUND~;
		$case POINTER:
			if (node.is_null())
			{
				return;
			}
			$if Slot::inner == Object:
				*slot = node;
			$else
				bind_the_json_pointer{Slot}(node, slot)!;
			$endif
		$case SLICE:
		$case ARRAY:
			if (!node.is_array())
			{
				return JSON_FIELD_NOT_FOUND~;
			}
			var $Element = Slot::inner;
			sz element_count = node.get_len();
			$if Slot::kind == TypeKind.SLICE:
				*slot = alloc::new_array(tmem, $Element, element_count);
			$else
				if (element_count != Slot::len)
				{
					return JSON_FIELD_NOT_FOUND~;
				}
			$endif
			for (sz element_index = 0; element_index < element_count; element_index += 1)
			{
				bind_the_json_value{$Element}(node.get_at(element_index), &(*slot)[element_index])!;
			}
		$default:
			$error "json_c3::fromJson: the member type is not bindable";
	$endswitch
}

fn void? bind_the_json_value_list(Object* node, Slot* slot)<Slot>
{
	(void)node;
	(void)slot;
	$if Slot::is_generic(List):
		if (!node.is_array())
		{
			return JSON_FIELD_NOT_FOUND~;
		}
		var $Element = Slot::generic_args[0];
		slot.tinit();
		sz element_count = node.get_len();
		for (sz element_index = 0; element_index < element_count; element_index += 1)
		{
			$Element* element_slot = alloc::new(tmem, $Element);
			bind_the_json_value{$Element}(node.get_at(element_index), element_slot)!;
			slot.push(*element_slot);
		}
	$endif
}

fn void? bind_the_json_value_structure(Object* node, Slot* slot)<Slot>
{
	(void)node;
	(void)slot;
	$if Slot::kind == TypeKind.STRUCT && !Slot::is_generic(List):
		$if Slot::is_generic(HashMap):
			bind_the_json_value_map{Slot}(node, slot)!;
		$else
			$if Slot::is_generic(SortedMap):
				bind_the_json_value_map{Slot}(node, slot)!;
			$else
				$if Slot == DateTime:
					if (!node.is_string())
					{
						return JSON_FIELD_NOT_FOUND~;
					}
					*slot = read_the_date_time_from_the_stamp_text(node.s)!;
				$else
					$if Slot == TzDateTime:
						if (!node.is_string())
						{
							return JSON_FIELD_NOT_FOUND~;
						}
						*slot = read_the_tz_date_time_from_the_stamp_text(node.s)!;
					$else
						if (!node.is_map())
						{
							return JSON_FIELD_NOT_FOUND~;
						}
						@bind_the_json_members(Slot, node, slot)!;
					$endif
				$endif
			$endif
		$endif
	$endif
}

fn void? bind_the_json_value_map(Object* node, Slot* slot)<Slot>
{
	(void)node;
	(void)slot;
	$if Slot::is_generic(HashMap) || Slot::is_generic(SortedMap):
		var $Key = Slot::generic_args[0];
		$if $Key != String:
			$error "json_c3::fromJson: a dynamic object needs text keys";
		$endif
		if (!node.is_map())
		{
			return JSON_FIELD_NOT_FOUND~;
		}
		var $Mapped = Slot::generic_args[1];
		slot.tinit();
		node.@each_entry(; String key_text, Object* mapped_value)
		{
			$if Slot::is_generic(HashMap):
				$Mapped* mapped_slot = slot.get_or_create_ref(key_text);
				bind_the_json_value{$Mapped}(mapped_value, mapped_slot)!;
			$else
				$Mapped mapped_value_bound;
				bind_the_json_value{$Mapped}(mapped_value, &mapped_value_bound)!;
				slot.set(key_text, mapped_value_bound);
			$endif
		};
	$endif
}

fn void? bind_the_json_pointer(Object* node, Slot* slot)<Slot>
{
	(void)node;
	(void)slot;
	$if Slot::kind == TypeKind.POINTER:
		$if !(Slot::inner == Object):
			var $Pointee = Slot::inner;
			$Pointee* pointee_slot = alloc::new(tmem, $Pointee);
			bind_the_json_value{$Pointee}(node, pointee_slot)!;
			*slot = pointee_slot;
		$endif
	$endif
}

const sz JSON_MAXIMUM_YEAR_DIGIT_COUNT    = 4;
const long JSON_MAXIMUM_STAMP_FIELD_VALUE = 9223372036854775807;

fn bool read_the_stamp_digits_at_the_cursor_index(String stamp_text, sz* cursor_index_pointer, long* out_field_value)
{
	long whole_number = 0;
	while (*cursor_index_pointer < stamp_text.len && stamp_text[*cursor_index_pointer].is_digit())
	{
		long digit_value = (long)(stamp_text[*cursor_index_pointer] - '0');
		long? next_value = whole_number.overflow_mul(10).overflow_add(digit_value);
		if (catch next_value)
		{
			return false;
		}
		whole_number = next_value;
		*cursor_index_pointer += 1;
	}
	*out_field_value = whole_number;
	return true;
}

fn bool read_the_year_stamp_digits_at_the_cursor_index(
	String stamp_text,
	sz* cursor_index_pointer,
	long* out_year_value
)
{
	sz year_start_index = *cursor_index_pointer;
	if (!read_the_stamp_digits_at_the_cursor_index(stamp_text, cursor_index_pointer, out_year_value))
	{
		return false;
	}
	return *cursor_index_pointer - year_start_index <= JSON_MAXIMUM_YEAR_DIGIT_COUNT;
}

fn bool read_the_year_stamp_field_and_separator(String stamp_text, sz* cursor_index_pointer, long* out_year_value)
{
	if (!read_the_year_stamp_digits_at_the_cursor_index(stamp_text, cursor_index_pointer, out_year_value))
	{
		return false;
	}
	if (*cursor_index_pointer >= stamp_text.len || stamp_text[*cursor_index_pointer] != '-')
	{
		return false;
	}
	*cursor_index_pointer += 1;
	return true;
}

fn bool read_the_stamp_field_and_separator(
	String stamp_text,
	sz* cursor_index_pointer,
	char field_separator_byte,
	long* out_field_value
)
{
	if (!read_the_stamp_digits_at_the_cursor_index(stamp_text, cursor_index_pointer, out_field_value))
	{
		return false;
	}
	if (*cursor_index_pointer >= stamp_text.len || stamp_text[*cursor_index_pointer] != field_separator_byte)
	{
		return false;
	}
	*cursor_index_pointer += 1;
	return true;
}

fn long count_the_days_since_the_unix_epoch(long year_value, long month_value, long day_value)
{
	long shifted_year                  = year_value - (month_value <= 2 ? 1 : 0);
	long four_hundred_year_block_count = (shifted_year >= 0 ? shifted_year : shifted_year - 399) / 400;
	long year_inside_the_block         = shifted_year - four_hundred_year_block_count * 400;
	long day_of_the_year               = (153 * (month_value + (month_value > 2 ? -3 : 9)) + 2) / 5 + day_value - 1;
	long day_inside_the_block          = year_inside_the_block * 365 + year_inside_the_block / 4
		- year_inside_the_block / 100
		+ day_of_the_year;
	return four_hundred_year_block_count * 146097 + day_inside_the_block - 719468;
}

fn bool parse_the_stamp_text_as_time(String stamp_text, Time* out_time_value)
{
	if (stamp_text.len == 0 || out_time_value == null)
	{
		return false;
	}
	sz cursor_index = 0;
	long year_value = 0;
	if (!read_the_year_stamp_field_and_separator(stamp_text, &cursor_index, &year_value))
	{
		return false;
	}
	long month_value = 0;
	if (!read_the_stamp_field_and_separator(stamp_text, &cursor_index, '-', &month_value))
	{
		return false;
	}
	long day_value    = 0;
	long hour_value   = 0;
	long minute_value = 0;
	long second_value = 0;
	if (!read_the_stamp_digits_at_the_cursor_index(stamp_text, &cursor_index, &day_value))
	{
		return false;
	}
	if (cursor_index < stamp_text.len && (stamp_text[cursor_index] == 'T' || stamp_text[cursor_index] == ' '))
	{
		cursor_index += 1;
		if (!read_the_stamp_digits_at_the_cursor_index(stamp_text, &cursor_index, &hour_value))
		{
			return false;
		}
		if (cursor_index >= stamp_text.len || stamp_text[cursor_index] != ':')
		{
			return false;
		}
		cursor_index += 1;
		if (!read_the_stamp_digits_at_the_cursor_index(stamp_text, &cursor_index, &minute_value))
		{
			return false;
		}
		if (cursor_index < stamp_text.len && stamp_text[cursor_index] == ':')
		{
			cursor_index += 1;
			if (!read_the_stamp_digits_at_the_cursor_index(stamp_text, &cursor_index, &second_value))
			{
				return false;
			}
		}
	}
	long fraction_microseconds = 0;
	if (cursor_index < stamp_text.len && stamp_text[cursor_index] == '.')
	{
		int fraction_digit_count = 0;
		cursor_index += 1;
		while (cursor_index < stamp_text.len && stamp_text[cursor_index].is_digit())
		{
			if (fraction_digit_count < 6)
			{
				fraction_microseconds = fraction_microseconds * 10 + (long)(stamp_text[cursor_index] - '0');
				fraction_digit_count += 1;
			}
			cursor_index += 1;
		}
		while (fraction_digit_count < 6)
		{
			fraction_microseconds = fraction_microseconds * 10;
			fraction_digit_count += 1;
		}
	}
	long offset_seconds = 0;
	if (cursor_index < stamp_text.len && stamp_text[cursor_index] == 'Z')
	{
		cursor_index += 1;
	}
	else if (cursor_index < stamp_text.len && (stamp_text[cursor_index] == '+' || stamp_text[cursor_index] == '-'))
	{
		bool is_negative_offset_flag = stamp_text[cursor_index] == '-';
		cursor_index += 1;
		long offset_hours   = 0;
		long offset_minutes = 0;
		if (!read_the_stamp_digits_at_the_cursor_index(stamp_text, &cursor_index, &offset_hours))
		{
			return false;
		}
		if (cursor_index < stamp_text.len && stamp_text[cursor_index] == ':')
		{
			cursor_index += 1;
		}
		if (cursor_index < stamp_text.len && stamp_text[cursor_index].is_digit())
		{
			if (!read_the_stamp_digits_at_the_cursor_index(stamp_text, &cursor_index, &offset_minutes))
			{
				return false;
			}
		}
		if (offset_hours > 23 || offset_minutes > 59)
		{
			return false;
		}
		offset_seconds = offset_hours * 3600 + offset_minutes * 60;
		if (is_negative_offset_flag)
		{
			offset_seconds = -offset_seconds;
		}
	}
	if (cursor_index != stamp_text.len)
	{
		return false;
	}
	if (month_value < 1 || month_value > 12 || day_value < 1 || day_value > (long)get_the_days_in_the_stamp_month(year_value, month_value))
	{
		return false;
	}
	if (hour_value > 23 || minute_value > 59 || second_value > 60)
	{
		return false;
	}
	long day_count    = count_the_days_since_the_unix_epoch(year_value, month_value, day_value);
	*out_time_value = (Time)(
		time::day(day_count)
		+ time::hour(hour_value)
		+ time::min(minute_value)
		+ time::sec(second_value - offset_seconds)
		+ time::us(fraction_microseconds)
	);
	return true;
}

fn sz skip_the_day_first_stamp_blanks(String stamp_text, sz cursor_index)
{
	if (cursor_index >= stamp_text.len)
	{
		return cursor_index;
	}
	return stamp_text.len - stamp_text[cursor_index..].trim_left(" \t").len;
}

fn bool read_the_day_first_stamp_number(
	String stamp_text,
	sz* cursor_index_pointer,
	sz maximum_digit_count,
	long* out_number_value
)
{
	sz digit_start_index = skip_the_day_first_stamp_blanks(stamp_text, *cursor_index_pointer);
	sz digit_count = 0;
	while (digit_count < maximum_digit_count && digit_start_index + digit_count < stamp_text.len
		&& stamp_text[digit_start_index + digit_count].is_digit())
	{
		digit_count += 1;
	}
	if (digit_count == 0)
	{
		return false;
	}
	long? parsed_value = stamp_text[digit_start_index : digit_count].to_long();
	if (catch parsed_value)
	{
		return false;
	}
	*out_number_value = parsed_value;
	*cursor_index_pointer = digit_start_index + digit_count;
	return true;
}

fn bool read_the_day_first_stamp_separator(String stamp_text, sz* cursor_index_pointer, char expected_byte)
{
	if (*cursor_index_pointer >= stamp_text.len || stamp_text[*cursor_index_pointer] != expected_byte)
	{
		return false;
	}
	*cursor_index_pointer += 1;
	return true;
}

fn int get_the_days_in_the_stamp_month(long year_value, long month_value)
{
	Month month = Month::from_ordinal((int)month_value - 1);
	if (month.leap && ((year_value % 4 == 0 && year_value % 100 != 0) || year_value % 400 == 0))
	{
		return 29;
	}
	return month.days;
}

fn bool check_the_day_first_stamp_numbers(
	long day_value,
	long month_value,
	long year_value,
	long hour_value,
	long minute_value,
	long second_value
)
{
	if (month_value < 1 || month_value > 12)
	{
		return false;
	}
	if (hour_value > 23 || minute_value > 59 || second_value > 60)
	{
		return false;
	}
	return day_value >= 1 && day_value <= (long)get_the_days_in_the_stamp_month(year_value, month_value);
}

fn bool read_the_time_from_the_day_first_stamp_text(String stamp_text, Time* out_time_value)
{
	if (stamp_text.len == 0 || out_time_value == null)
	{
		return false;
	}
	String trimmed_stamp_text = stamp_text.trim_charset();
	String stamp = trimmed_stamp_text.strip_suffix("Z");
	sz cursor_index  = 0;
	long day_value   = 0;
	long month_value = 0;
	long year_value  = 0;
	if (!read_the_day_first_stamp_number(
		stamp,
		&cursor_index,
		2,
		&day_value
	) || !read_the_day_first_stamp_separator(
		stamp,
		&cursor_index,
		'/'
	) || !read_the_day_first_stamp_number(
		stamp,
		&cursor_index,
		2,
		&month_value
	) || !read_the_day_first_stamp_separator(
		stamp,
		&cursor_index,
		'/'
	) || !read_the_day_first_stamp_number(stamp, &cursor_index, 4, &year_value))
	{
		return false;
	}
	cursor_index = skip_the_day_first_stamp_blanks(stamp, cursor_index);
	long hour_value   = 0;
	long minute_value = 0;
	if (!read_the_day_first_stamp_number(
		stamp,
		&cursor_index,
		2,
		&hour_value
	) || !read_the_day_first_stamp_separator(
		stamp,
		&cursor_index,
		':'
	) || !read_the_day_first_stamp_number(stamp, &cursor_index, 2, &minute_value))
	{
		return false;
	}
	cursor_index = skip_the_day_first_stamp_blanks(stamp, cursor_index);
	if (cursor_index != stamp.len || !check_the_day_first_stamp_numbers(
		day_value,
		month_value,
		year_value,
		hour_value,
		minute_value,
		0
	))
	{
		return false;
	}
	long day_count    = count_the_days_since_the_unix_epoch(year_value, month_value, day_value);
	*out_time_value = (Time)(time::day(day_count) + time::hour(hour_value) + time::min(minute_value));
	return true;
}

fn bool read_the_time_from_the_clock_stamp_text(String stamp_text, Time* out_time_value)
{
	if (stamp_text.len == 0 || out_time_value == null)
	{
		return false;
	}
	String trimmed = stamp_text.trim_charset();
	String[] parts = trimmed.tsplit(":");
	if (parts.len != 2 && parts.len != 3)
	{
		return false;
	}
	foreach (String part : parts)
	{
		if (part.len == 0 || part.len > 2)
		{
			return false;
		}
		foreach (char digit_byte : part)
		{
			if (!digit_byte.is_digit())
			{
				return false;
			}
		}
	}
	long hour_value   = parts[0].to_long() ?? -1;
	long minute_value = parts[1].to_long() ?? -1;
	long second_value = parts.len == 3 ? (parts[2].to_long() ?? -1) : 0;
	if (hour_value < 0 || hour_value > 24 || minute_value < 0 || minute_value > 59 || second_value < 0 || second_value > 59)
	{
		return false;
	}
	if (hour_value == 24 && (minute_value != 0 || second_value != 0))
	{
		return false;
	}
	*out_time_value = (Time)(time::hour(hour_value) + time::min(minute_value) + time::sec(second_value));
	return true;
}

fn bool parse_the_stamp_text_as_accepted_time(String stamp_text, Time* out_time_value)
{
	if (read_the_time_from_the_day_first_stamp_text(stamp_text, out_time_value))
	{
		return true;
	}
	if (parse_the_stamp_text_as_time(stamp_text, out_time_value))
	{
		return true;
	}
	return read_the_time_from_the_clock_stamp_text(stamp_text, out_time_value);
}

fn DateTime? read_the_date_time_from_the_stamp_text(String stamp_text)
{
	Time parsed_time;
	if (!parse_the_stamp_text_as_accepted_time(stamp_text, &parsed_time))
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	return datetime::from_time(parsed_time);
}

fn TzDateTime? read_the_tz_date_time_from_the_stamp_text(String stamp_text)
{
	Time parsed_time;
	if (!parse_the_stamp_text_as_accepted_time(stamp_text, &parsed_time))
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	return datetime::from_time_tz(parsed_time, 0);
}