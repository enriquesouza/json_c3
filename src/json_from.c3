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
	Object*? document = parse_document(tmem, json_text);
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
	bind_the_json_value{Value}(tmem, document, &bound_value)!;
	return bound_value;
}

fn Object*? parse_document(Allocator allocator, String json_text)
{
	if (json_text.len == 0 || !stays_within_the_nesting_law(json_text))
	{
		return JSON_BODY_REFUSED~;
	}
	json::max_depth = (int)(JSON_MAXIMUM_NESTING_DEPTH + 1);
	Object*? document = json::parse(allocator, json_text, JsonFlavor.JSON);
	if (@catch(document))
	{
		return JSON_BODY_REFUSED~;
	}
	return document;
}

fn bool check_if_the_text_is_a_json_value(String json_text) => @pool()
{
	return @ok(parse_document(tmem, json_text));
}

fn String? find_the_first_absent_field(Object* document, String[] required_fields)
{
	if (document == null)
	{
		return NOT_FOUND~;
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
		return field;
	}
	return NOT_FOUND~;
}

fn bool find_the_first_absent_field_in_json(String json_text, String[] required_fields, String* out_absent_field) => @pool()
{
	Object*? document = parse_document(tmem, json_text);
	if (catch document)
	{
		foreach (String field : required_fields)
		{
			if (field.len == 0)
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
	if (try absent_field = find_the_first_absent_field(document, required_fields))
	{
		if (out_absent_field != null)
		{
			*out_absent_field = absent_field;
		}
		return true;
	}
	return false;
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

fn String? canonicalize(Allocator allocator, String json_text) => @pool()
{
	Object*? document = parse_document(tmem, json_text);
	if (catch document)
	{
		return JSON_BODY_REFUSED~;
	}
	DString out = dstring::temp();
	write_the_document_value(&out, document, true);
	return out.copy_str(allocator);
}

fn Object* without_keys(Allocator allocator, Object* document, String[] removed_key_texts)
{
	Object* redacted_document = object::new_obj(allocator);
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
	Object*? document = parse_document(tmem, json_text);
	if (catch document)
	{
		return JSON_BODY_REFUSED~;
	}
	if (!document.is_map())
	{
		return JSON_BODY_REFUSED~;
	}
	Object* redacted_document = without_keys(tmem, document, removed_key_texts);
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
		if (node.b)
		{
			out.append("true");
		}
		else
		{
			out.append("false");
		}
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

macro void? @bind_the_json_members($Type, Allocator allocator, Object* node, #slot)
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
								String* raw_text_slot = alloc::clone(allocator, raw_text);
								String** raw_slot = &#slot.$field;
								*raw_slot = raw_text_slot;
							$endif
						}
					$else
						bind_the_json_value{$field.type}(allocator, found_value, &#slot.$field)!;
					$endif
				}
			$endif
		}
	$endforeach
}

fn void? bind_the_json_maybe(Allocator allocator, Object* node, MaybeSlot* slot)<MaybeSlot>
{
	if (node.is_null())
	{
		slot.reset();
		return;
	}
	var $Inner = MaybeSlot::generic_args[0];
	$Inner inner_value;
	bind_the_json_value{$Inner}(allocator, node, &inner_value)!;
	slot.set(inner_value);
}

fn void? bind_the_json_value(Allocator allocator, Object* node, Slot* slot)<Slot>
{
	$if has_json_codec(Slot):
		slot.json_decode(node)!;
		return;
	$else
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
				bind_the_json_value{$Inner}(allocator, node, ($Inner*)slot)!;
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
			if (node.is_float())
			{
				*slot = (Slot)node.f;
				return;
			}
			if (node.is_int())
			{
				*slot = (Slot)(double)(long)node.i;
				return;
			}
			return JSON_FIELD_NOT_FOUND~;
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
				bind_the_json_maybe{Slot}(allocator, node, slot)!;
			$else
			$if Slot::is_generic(List):
				bind_the_json_value_list{Slot}(allocator, node, slot)!;
			$else
				bind_the_json_value_structure{Slot}(allocator, node, slot)!;
			$endif
			$endif
			return;
		$case ANY:
			if (node.is_int())
			{
				*slot = alloc::clone(allocator, (double)node.i);
				return;
			}
			if (node.is_float())
			{
				*slot = alloc::clone(allocator, node.f);
				return;
			}
			if (node.is_string())
			{
				*slot = alloc::clone(allocator, node.s);
				return;
			}
			if (node.is_bool())
			{
				*slot = alloc::clone(allocator, node.b);
				return;
			}
			if (node.is_array())
			{
				long[] numbers = alloc::new_array(allocator, long, node.array.len());
				foreach (element_index, element : node.array)
				{
					if (!element.is_int())
					{
						return JSON_FIELD_NOT_FOUND~;
					}
					numbers[element_index] = (long)element.i;
				}
				*slot = alloc::clone(allocator, numbers);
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
				bind_the_json_pointer{Slot}(allocator, node, slot)!;
			$endif
		$case SLICE:
		$case ARRAY:
			if (!node.is_array())
			{
				return JSON_FIELD_NOT_FOUND~;
			}
			var $Element = Slot::inner;
			sz element_count = node.array.len();
			$if Slot::kind == TypeKind.SLICE:
				*slot = alloc::new_array(allocator, $Element, element_count);
			$else
				if (element_count != Slot::len)
				{
					return JSON_FIELD_NOT_FOUND~;
				}
			$endif
			foreach (element_index, element : node.array)
			{
				bind_the_json_value{$Element}(allocator, element, &(*slot)[element_index])!;
			}
		$default:
			$error "json_c3::from_json: the member type is not bindable";
	$endswitch
	$endif
}

fn void? bind_the_json_value_list(Allocator allocator, Object* node, Slot* slot)<Slot>
{
	(void)node;
	(void)slot;
	$if Slot::is_generic(List):
		if (!node.is_array())
		{
			return JSON_FIELD_NOT_FOUND~;
		}
		var $Element = Slot::generic_args[0];
		slot.init(allocator);
		foreach (element : node.array)
		{
			$Element element_value;
			bind_the_json_value{$Element}(allocator, element, &element_value)!;
			slot.push(element_value);
		}
	$endif
}

fn void? bind_the_json_value_structure(Allocator allocator, Object* node, Slot* slot)<Slot>
{
	(void)node;
	(void)slot;
	$if Slot::kind == TypeKind.STRUCT && !Slot::is_generic(List):
		$if Slot::is_generic(HashMap):
			bind_the_json_value_map{Slot}(allocator, node, slot)!;
		$else
			$if Slot::is_generic(SortedMap):
				bind_the_json_value_map{Slot}(allocator, node, slot)!;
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
						@bind_the_json_members(Slot, allocator, node, slot)!;
					$endif
				$endif
			$endif
		$endif
	$endif
}

fn void? bind_the_json_value_map(Allocator allocator, Object* node, Slot* slot)<Slot>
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
		slot.init(allocator);
		node.@each_entry(; String key_text, Object* mapped_value)
		{
			$if Slot::is_generic(HashMap):
				$Mapped* mapped_slot = slot.get_or_create_ref(key_text);
				bind_the_json_value{$Mapped}(allocator, mapped_value, mapped_slot)!;
			$else
				$Mapped mapped_value_bound;
				bind_the_json_value{$Mapped}(allocator, mapped_value, &mapped_value_bound)!;
				slot.set(key_text, mapped_value_bound);
			$endif
		};
	$endif
}

fn void? bind_the_json_pointer(Allocator allocator, Object* node, Slot* slot)<Slot>
{
	(void)node;
	(void)slot;
	$if Slot::kind == TypeKind.POINTER:
		$if !(Slot::inner == Object):
			var $Pointee = Slot::inner;
			$Pointee* pointee_slot = alloc::new(allocator, $Pointee);
			bind_the_json_value{$Pointee}(allocator, node, pointee_slot)!;
			*slot = pointee_slot;
		$endif
	$endif
}

const sz JSON_MAXIMUM_YEAR_DIGIT_COUNT    = 4;
const long JSON_MAXIMUM_STAMP_FIELD_VALUE = 9223372036854775807;

fn long? read_the_stamp_digits_at_the_cursor_index(String stamp_text, sz* cursor_index_pointer)
{
	if (*cursor_index_pointer >= stamp_text.len)
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	sz digit_count = 0;
	foreach (byte_value : stamp_text[*cursor_index_pointer..])
	{
		if (!byte_value.is_digit())
		{
			break;
		}
		digit_count += 1;
	}
	if (digit_count == 0)
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	String digits_text = stamp_text[*cursor_index_pointer : digit_count];
	long? parsed_value = digits_text.to_long();
	if (catch parsed_value)
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	*cursor_index_pointer += digit_count;
	return parsed_value;
}

fn long? read_the_year_stamp_digits_at_the_cursor_index(
	String stamp_text,
	sz* cursor_index_pointer
)
{
	sz year_start_index = *cursor_index_pointer;
	long year_value = read_the_stamp_digits_at_the_cursor_index(stamp_text, cursor_index_pointer)!;
	if (*cursor_index_pointer - year_start_index > JSON_MAXIMUM_YEAR_DIGIT_COUNT)
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	return year_value;
}

fn long? read_the_year_stamp_field_and_separator(String stamp_text, sz* cursor_index_pointer)
{
	long year_value = read_the_year_stamp_digits_at_the_cursor_index(stamp_text, cursor_index_pointer)!;
	if (*cursor_index_pointer >= stamp_text.len || stamp_text[*cursor_index_pointer] != '-')
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	*cursor_index_pointer += 1;
	return year_value;
}

fn long? read_the_stamp_field_and_separator(
	String stamp_text,
	sz* cursor_index_pointer,
	char field_separator_byte
)
{
	long field_value = read_the_stamp_digits_at_the_cursor_index(stamp_text, cursor_index_pointer)!;
	if (*cursor_index_pointer >= stamp_text.len || stamp_text[*cursor_index_pointer] != field_separator_byte)
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	*cursor_index_pointer += 1;
	return field_value;
}

fn long count_the_days_since_the_unix_epoch(long year_value, long month_value, long day_value)
{
	long shifted_year = year_value;
	if (month_value <= 2)
	{
		shifted_year -= 1;
	}
	long block_numerator = shifted_year;
	if (shifted_year < 0)
	{
		block_numerator = shifted_year - 399;
	}
	long four_hundred_year_block_count = block_numerator / 400;
	long year_inside_the_block         = shifted_year - four_hundred_year_block_count * 400;
	long shifted_month = month_value + 9;
	if (month_value > 2)
	{
		shifted_month = month_value - 3;
	}
	long day_of_the_year      = (153 * shifted_month + 2) / 5 + day_value - 1;
	long day_inside_the_block = year_inside_the_block * 365 + year_inside_the_block / 4
		- year_inside_the_block / 100
		+ day_of_the_year;
	return four_hundred_year_block_count * 146097 + day_inside_the_block - 719468;
}

fn Time? parse_the_stamp_text_as_time(String stamp_text)
{
	if (stamp_text.len == 0)
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	sz cursor_index = 0;
	long year_value = read_the_year_stamp_field_and_separator(stamp_text, &cursor_index)!;
	long month_value = read_the_stamp_field_and_separator(stamp_text, &cursor_index, '-')!;
	long day_value = read_the_stamp_digits_at_the_cursor_index(stamp_text, &cursor_index)!;
	long hour_value = 0;
	long minute_value = 0;
	long second_value = 0;
	bool has_time_part = false;
	if (cursor_index < stamp_text.len && (stamp_text[cursor_index] == 'T' || stamp_text[cursor_index] == ' '))
	{
		has_time_part = true;
		cursor_index += 1;
		hour_value = read_the_stamp_digits_at_the_cursor_index(stamp_text, &cursor_index)!;
		if (cursor_index >= stamp_text.len || stamp_text[cursor_index] != ':')
		{
			return JSON_FIELD_NOT_FOUND~;
		}
		cursor_index += 1;
		minute_value = read_the_stamp_digits_at_the_cursor_index(stamp_text, &cursor_index)!;
		if (cursor_index < stamp_text.len && stamp_text[cursor_index] == ':')
		{
			cursor_index += 1;
			second_value = read_the_stamp_digits_at_the_cursor_index(stamp_text, &cursor_index)!;
		}
	}
	long fraction_microseconds = 0;
	if (cursor_index < stamp_text.len && stamp_text[cursor_index] == '.')
	{
		if (!has_time_part)
		{
			return JSON_FIELD_NOT_FOUND~;
		}
		cursor_index += 1;
		if (cursor_index >= stamp_text.len)
		{
			return JSON_FIELD_NOT_FOUND~;
		}
		String fraction_tail = stamp_text[cursor_index..];
		sz fraction_digit_count = 0;
		foreach (char digit_byte : fraction_tail)
		{
			if (!digit_byte.is_digit())
			{
				break;
			}
			fraction_digit_count += 1;
		}
		if (fraction_digit_count == 0)
		{
			return JSON_FIELD_NOT_FOUND~;
		}
		sz used_digit_count = fraction_digit_count;
		if (used_digit_count > 6)
		{
			used_digit_count = 6;
		}
		long? parsed_fraction = fraction_tail[:used_digit_count].to_long();
		if (catch parsed_fraction)
		{
			return JSON_FIELD_NOT_FOUND~;
		}
		fraction_microseconds = parsed_fraction;
		while (used_digit_count < 6)
		{
			fraction_microseconds *= 10;
			used_digit_count += 1;
		}
		cursor_index += fraction_digit_count;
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
		long offset_hours = read_the_stamp_digits_at_the_cursor_index(stamp_text, &cursor_index)!;
		long offset_minutes = 0;
		if (cursor_index < stamp_text.len && stamp_text[cursor_index] == ':')
		{
			cursor_index += 1;
			offset_minutes = read_the_stamp_digits_at_the_cursor_index(stamp_text, &cursor_index)!;
		}
		else if (cursor_index < stamp_text.len && stamp_text[cursor_index].is_digit())
		{
			offset_minutes = read_the_stamp_digits_at_the_cursor_index(stamp_text, &cursor_index)!;
		}
		if (offset_hours > 23 || offset_minutes > 59)
		{
			return JSON_FIELD_NOT_FOUND~;
		}
		offset_seconds = offset_hours * 3600 + offset_minutes * 60;
		if (is_negative_offset_flag)
		{
			offset_seconds = -offset_seconds;
		}
	}
	if (cursor_index != stamp_text.len)
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	if (month_value < 1 || month_value > 12 || day_value < 1 || day_value > (long)get_the_days_in_the_stamp_month(year_value, month_value))
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	if (hour_value < 0 || hour_value > 23 || minute_value < 0 || minute_value > 59 || second_value < 0 || second_value > 60)
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	long day_count = count_the_days_since_the_unix_epoch(year_value, month_value, day_value);
	return (Time)(
		time::day(day_count)
		+ time::hour(hour_value)
		+ time::min(minute_value)
		+ time::sec(second_value - offset_seconds)
		+ time::us(fraction_microseconds)
	);
}

fn sz skip_the_day_first_stamp_blanks(String stamp_text, sz cursor_index)
{
	if (cursor_index >= stamp_text.len)
	{
		return cursor_index;
	}
	return stamp_text.len - stamp_text[cursor_index..].trim_left(" \t").len;
}

fn long? read_the_day_first_stamp_number(
	String stamp_text,
	sz* cursor_index_pointer,
	sz maximum_digit_count
)
{
	sz digit_start_index = skip_the_day_first_stamp_blanks(stamp_text, *cursor_index_pointer);
	if (digit_start_index >= stamp_text.len || maximum_digit_count == 0)
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	String remaining = stamp_text[digit_start_index..];
	sz digit_limit = remaining.len;
	if (digit_limit > maximum_digit_count)
	{
		digit_limit = maximum_digit_count;
	}
	sz digit_count = 0;
	foreach (char digit_byte : remaining[:digit_limit])
	{
		if (!digit_byte.is_digit())
		{
			break;
		}
		digit_count += 1;
	}
	if (digit_count == 0)
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	long? parsed_value = remaining[:digit_count].to_long();
	if (catch parsed_value)
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	*cursor_index_pointer = digit_start_index + digit_count;
	return parsed_value;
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
	if (month_value < 1 || month_value > 12)
	{
		return 0;
	}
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
	if (hour_value < 0 || hour_value > 23 || minute_value < 0 || minute_value > 59 || second_value < 0 || second_value > 60)
	{
		return false;
	}
	return day_value >= 1 && day_value <= (long)get_the_days_in_the_stamp_month(year_value, month_value);
}

fn Time? read_the_time_from_the_day_first_stamp_text(String stamp_text)
{
	if (stamp_text.len == 0)
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	String trimmed_stamp_text = stamp_text.trim_charset();
	String stamp = trimmed_stamp_text.strip_suffix("Z");
	sz cursor_index = 0;
	long day_value = read_the_day_first_stamp_number(stamp, &cursor_index, 2)!;
	if (!read_the_day_first_stamp_separator(stamp, &cursor_index, '/'))
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	long month_value = read_the_day_first_stamp_number(stamp, &cursor_index, 2)!;
	if (!read_the_day_first_stamp_separator(stamp, &cursor_index, '/'))
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	long year_value = read_the_day_first_stamp_number(stamp, &cursor_index, 4)!;
	sz before_blanks = cursor_index;
	cursor_index = skip_the_day_first_stamp_blanks(stamp, cursor_index);
	if (cursor_index == before_blanks)
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	long hour_value = read_the_day_first_stamp_number(stamp, &cursor_index, 2)!;
	if (!read_the_day_first_stamp_separator(stamp, &cursor_index, ':'))
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	long minute_value = read_the_day_first_stamp_number(stamp, &cursor_index, 2)!;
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
		return JSON_FIELD_NOT_FOUND~;
	}
	long day_count = count_the_days_since_the_unix_epoch(year_value, month_value, day_value);
	return (Time)(time::day(day_count) + time::hour(hour_value) + time::min(minute_value));
}

fn Time? read_the_time_from_the_clock_stamp_text(String stamp_text)
{
	if (stamp_text.len == 0)
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	String trimmed = stamp_text.trim_charset();
	String[3] parts_buffer;
	String[]? parts = trimmed.split_to_buffer(":", parts_buffer[..]);
	if (catch parts)
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	if (parts.len != 2 && parts.len != 3)
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	foreach (String part : parts)
	{
		if (part.len == 0 || part.len > 2)
		{
			return JSON_FIELD_NOT_FOUND~;
		}
		foreach (char digit_byte : part)
		{
			if (!digit_byte.is_digit())
			{
				return JSON_FIELD_NOT_FOUND~;
			}
		}
	}
	long? parsed_hour = parts[0].to_long();
	if (catch parsed_hour)
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	long? parsed_minute = parts[1].to_long();
	if (catch parsed_minute)
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	long second_value = 0;
	if (parts.len == 3)
	{
		long? parsed_second = parts[2].to_long();
		if (catch parsed_second)
		{
			return JSON_FIELD_NOT_FOUND~;
		}
		second_value = parsed_second;
	}
	if (parsed_hour > 24 || parsed_minute > 59 || second_value > 59)
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	if (parsed_hour == 24 && (parsed_minute != 0 || second_value != 0))
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	return (Time)(time::hour(parsed_hour) + time::min(parsed_minute) + time::sec(second_value));
}

fn Time? parse_the_stamp_text_as_accepted_time(String stamp_text)
{
	if (try parsed_time = read_the_time_from_the_day_first_stamp_text(stamp_text))
	{
		return parsed_time;
	}
	if (try parsed_time = parse_the_stamp_text_as_time(stamp_text))
	{
		return parsed_time;
	}
	return read_the_time_from_the_clock_stamp_text(stamp_text);
}

fn DateTime build_the_date_time_from_time(Time instant) @local
{
	long instant_useconds = (long)instant;
	long remainder_useconds = instant_useconds % 1000000;
	if (remainder_useconds >= 0)
	{
		return datetime::from_time(instant);
	}
	if (instant_useconds - remainder_useconds >= long::min + 1000000)
	{
		DateTime value = datetime::from_time((Time)(instant_useconds - remainder_useconds - 1000000));
		value.usec = (int)(1000000 + remainder_useconds);
		value.time = instant;
		return value;
	}
	DateTime fallback = datetime::from_time((Time)(instant_useconds - remainder_useconds));
	fallback.usec = (int)(1000000 + remainder_useconds);
	fallback.time = instant;
	return fallback;
}

fn DateTime? read_the_date_time_from_the_stamp_text(String stamp_text)
{
	Time? parsed_time = parse_the_stamp_text_as_accepted_time(stamp_text);
	if (catch parsed_time)
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	return build_the_date_time_from_time(parsed_time);
}

fn TzDateTime? read_the_tz_date_time_from_the_stamp_text(String stamp_text)
{
	Time? parsed_time = parse_the_stamp_text_as_accepted_time(stamp_text);
	if (catch parsed_time)
	{
		return JSON_FIELD_NOT_FOUND~;
	}
	return build_the_date_time_from_time(parsed_time).with_gmt_offset(0);
}