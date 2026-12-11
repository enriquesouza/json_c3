module json_c3;

import std::collections;
import std::collections::list;
import std::collections::object;
import std::math;
import std::time;
import std::time::datetime;

attrmacro @JsonName(value) = @tag("json_name", value);

attrmacro @JsonSkip = @tag("json_skip", true);

attrmacro @JsonOmitNull = @tag("json_omit_null", true);

attrmacro @JsonRaw = @tag("json_raw", true);

attrmacro @JsonDtFormat(value) = @tag("json_dt_format", value);

const String[32] JSON_ESCAPE_TEXTS = {
    "\\u0000", "\\u0001", "\\u0002", "\\u0003", "\\u0004", "\\u0005", "\\u0006", "\\u0007", "\\b", "\\t", "\\n", "\\u000b", "\\f", "\\r", "\\u000e", "\\u000f", "\\u0010", "\\u0011", "\\u0012", "\\u0013", "\\u0014", "\\u0015", "\\u0016", "\\u0017", "\\u0018", "\\u0019", "\\u001a", "\\u001b", "\\u001c", "\\u001d", "\\u001e", "\\u001f",
};

macro String to_json(Value* value) <Value>
{
    DString out = dstring::temp();
    write_the_json_value{Value}(&out, *value, "");
    return out.str_view();
}

macro String @the_wire_key_of_the_member($field)
{
    String wire_key_text = $field.name;
    $if $field.has_tag("json_name"):
        wire_key_text = $field.get_tag("json_name");
    $endif
    return wire_key_text;
}

macro void @write_the_json_members($Type, DString* out, #value, String inherited_dt_format_text)
{
    bool first_member_flag = true;
    $foreach $field : $Type::members:
    {
        $if !$field.has_tag("json_skip"):
            var $FieldType = $field.type;
            $if $FieldType::is_generic(Maybe) && $field.has_tag("json_raw"):
                if (!#value.$field.has_value)
                {
                    write_the_json_member_head(out, @the_wire_key_of_the_member($field), &first_member_flag);
                    out.append("null");
                }
                else if (#value.$field.value.len > 0)
                {
                    write_the_json_member_head(out, @the_wire_key_of_the_member($field), &first_member_flag);
                    out.append(#value.$field.value);
                }
            $else
            $if $FieldType::kind == TypeKind.POINTER && $field.has_tag("json_raw"):
                if (#value.$field == null)
                {
                    write_the_json_member_head(out, @the_wire_key_of_the_member($field), &first_member_flag);
                    out.append("null");
                }
                else if ((*#value.$field).len > 0)
                {
                    write_the_json_member_head(out, @the_wire_key_of_the_member($field), &first_member_flag);
                    out.append(*#value.$field);
                }
            $else
                String dt_format_text = inherited_dt_format_text;
                $if $field.has_tag("json_dt_format"):
                    dt_format_text = $field.get_tag("json_dt_format");
                $endif
                $if ($FieldType::kind == TypeKind.POINTER || $FieldType::is_generic(Maybe)) && $field.has_tag("json_omit_null"):
                    $if $FieldType::is_generic(Maybe):
                        if (#value.$field.has_value)
                        {
                            write_the_json_member_head(out, @the_wire_key_of_the_member($field), &first_member_flag);
                            write_the_json_value{$FieldType}(out, #value.$field, dt_format_text);
                        }
                    $else
                        if (#value.$field != null)
                        {
                            write_the_json_member_head(out, @the_wire_key_of_the_member($field), &first_member_flag);
                            write_the_json_value{$FieldType}(out, #value.$field, dt_format_text);
                        }
                    $endif
                $else
                    write_the_json_member_head(out, @the_wire_key_of_the_member($field), &first_member_flag);
                    write_the_json_value{$FieldType}(out, #value.$field, dt_format_text);
                $endif
            $endif
            $endif
        $endif
    }
    $endforeach
}

macro bool has_json_encode($Ty) @const
{
    $if $Ty::kind == TypeKind.STRUCT || $Ty::kind == TypeKind.TYPEDEF:
        $foreach $method : $Ty::methods:
            $if $method == "encode":
                return true;
            $endif
        $endforeach
    $endif
    return false;
}

enum StructJsonKind : int
{
	STRUCT_JSON_LIST,
	STRUCT_JSON_MAP,
	STRUCT_JSON_DATETIME,
	STRUCT_JSON_TZDATETIME,
	STRUCT_JSON_DOCUMENT,
	STRUCT_JSON_MAYBE,
}

macro StructJsonKind the_struct_json_kind($Ty) @const
{
	$if $Ty::is_generic(List):
		return STRUCT_JSON_LIST;
	$endif
	$if $Ty::is_generic(HashMap) || $Ty::is_generic(SortedMap):
		return STRUCT_JSON_MAP;
	$endif
	$if $Ty == DateTime:
		return STRUCT_JSON_DATETIME;
	$endif
	$if $Ty == TzDateTime:
		return STRUCT_JSON_TZDATETIME;
	$endif
	$if $Ty::is_generic(Maybe):
		return STRUCT_JSON_MAYBE;
	$endif
	return STRUCT_JSON_DOCUMENT;
}

fn void write_the_json_value(DString* out, Value value, String dt_format_text) <Value>
{
    (void)dt_format_text;
    $if has_json_encode(Value):
        Object* encoded = value.encode();
        write_the_document_value(out, encoded, false);
        return;
    $endif
    $switch Value::kind:
        $case CONSTDEF:
        $case TYPEDEF:
            $if Value == String:
                append_the_json_string(out, value);
            $else
                var $Inner = Value::inner;
                write_the_json_value{$Inner}(out, ($Inner)value, dt_format_text);
            $endif
        $case SIGNED_INT:
        $case UNSIGNED_INT:
            out.appendf("%d", value);
        $case FLOAT:
            out.append(the_real_number_wire_text((double)value));
        $case BOOL:
            out.append(value ? "true" : "false");
        $case ENUM:
            append_the_json_string(out, value.wire);
        $case STRUCT:
            $switch the_struct_json_kind(Value):
                $case STRUCT_JSON_LIST:
                    var $Element = Value::generic_args[0];
                    out.append("[");
                    foreach (element_index, element_value : value.array_view())
                    {
                        if (element_index > 0)
                        {
                            out.append(",");
                        }
                        write_the_json_value{$Element}(out, element_value, dt_format_text);
                    }
                    out.append("]");
                $case STRUCT_JSON_MAP:
                    write_the_json_value_map{Value}(out, &value, dt_format_text);
                $case STRUCT_JSON_DATETIME:
                    append_the_json_stamp(out, value, dt_format_text);
                $case STRUCT_JSON_TZDATETIME:
                    append_the_json_stamp(out, value.date_time, dt_format_text);
                $case STRUCT_JSON_MAYBE:
                    var $MaybeInner = Value::generic_args[0];
                    if (!value.has_value)
                    {
                        out.append("null");
                    }
                    else
                    {
                        write_the_json_value{$MaybeInner}(out, value.value, dt_format_text);
                    }
                $default:
                    out.append("{");
                    @write_the_json_members(Value, out, &value, dt_format_text);
                    out.append("}");
            $endswitch
        $case ANY:
            if (value.ptr == null)
            {
                out.append("null");
                return;
            }
            double any_number_sample = 0.0;
            String any_text_sample = "";
            bool any_boolean_sample = false;
            long[] any_list_sample = {};
            if (value.type == @typeid(any_number_sample))
            {
                out.append(the_real_number_wire_text(*(double*)value.ptr));
                return;
            }
            if (value.type == @typeid(any_text_sample))
            {
                append_the_json_string(out, *(String*)value.ptr);
                return;
            }
            if (value.type == @typeid(any_boolean_sample))
            {
                out.append(*(bool*)value.ptr ? "true" : "false");
                return;
            }
            if (value.type == @typeid(any_list_sample))
            {
                long[]* any_numbers = (long[]*)value.ptr;
                out.append("[");
                foreach (any_number_index, any_number_value : *any_numbers)
                {
                    if (any_number_index > 0)
                    {
                        out.append(",");
                    }
                    out.appendf("%d", any_number_value);
                }
                out.append("]");
                return;
            }
            out.append("null");
        $case POINTER:
            if (value == null)
            {
                out.append("null");
                return;
            }
            var $Pointee = Value::inner;
            $if $Pointee == Object:
                write_the_document_value(out, value, false);
            $else
                write_the_json_value{$Pointee}(out, *value, dt_format_text);
            $endif
        $case SLICE:
        $case ARRAY:
            var $Element = Value::inner;
            out.append("[");
            foreach (element_index, element_value : value)
            {
                if (element_index > 0)
                {
                    out.append(",");
                }
                write_the_json_value{$Element}(out, element_value, dt_format_text);
            }
            out.append("]");
        $default:
            $error "json_c3::toJson: the member type is not serializable";
    $endswitch
}

fn void write_the_json_value_map(DString* out, Map* map, String dt_format_text) <Map>
{
    $if Map::is_generic(HashMap) || Map::is_generic(SortedMap):
        var $Key = Map::generic_args[0];
        $if $Key != String:
            $error "json_c3::toJson: a dynamic object needs text keys";
        $endif
        var $Mapped = Map::generic_args[1];
        out.append("{");
        bool first_entry_flag = true;
        var entries @safeinfer = map.iter();
        foreach (entry : entries)
        {
            if (!first_entry_flag)
            {
                out.append(",");
            }
            first_entry_flag = false;
            append_the_json_string(out, entry.key);
            out.append(":");
            write_the_json_value{$Mapped}(out, entry.value, dt_format_text);
        }
        out.append("}");
    $endif
}

fn void write_the_json_member_head(DString* out, String wire_key_text, bool* first_member_flag)
{
    if (!*first_member_flag)
    {
        out.append(",");
    }
    *first_member_flag = false;
    append_the_json_string(out, wire_key_text);
    out.append(":");
}

fn void append_the_json_string(DString* out, String text)
{
    out.append("\"");
    append_the_escaped_json_text(out, text);
    out.append("\"");
}

fn void append_the_escaped_json_text(DString* out, String text)
{
    sz run_start_index = 0;
    foreach (byte_index, single_byte : text)
    {
        if (single_byte != '"' && single_byte != '\\' && single_byte >= 0x20)
        {
            continue;
        }
        if (byte_index > run_start_index)
        {
            out.append(text[run_start_index:byte_index - run_start_index]);
        }
        switch (single_byte)
        {
            case '"':
                out.append("\\\"");
            case '\\':
                out.append("\\\\");
            default:
                out.append(JSON_ESCAPE_TEXTS[single_byte]);
        }
        run_start_index = byte_index + 1;
    }
    if (text.len > run_start_index)
    {
        out.append(text[run_start_index:text.len - run_start_index]);
    }
}

fn String the_real_number_wire_text(double real_number_value)
{
    if (!math::is_finite(real_number_value))
    {
        return "null";
    }
    String shortest_text = string::tformat("%.17g", real_number_value);
    for (int precision = 1; precision < 17; precision += 1)
    {
        String precision_format = string::tformat("%%.%dg", precision);
        String candidate_text   = string::tformat(precision_format, real_number_value);
        if (try parsed_value = candidate_text.to_double())
        {
            if (parsed_value == real_number_value)
            {
                shortest_text = candidate_text;
                break;
            }
        }
    }
    return normalize_the_real_number_wire_text(shortest_text);
}

fn String normalize_the_real_number_wire_text(String number_text)
{
    DString normalized;
    normalized.tinit();
    bool has_dot_or_exponent = false;
    sz index = 0;
    while (index < number_text.len)
    {
        char symbol = number_text[index];
        if (symbol == 'e' || symbol == 'E')
        {
            has_dot_or_exponent = true;
            normalized.append_char('e');
            index += 1;
            if (index < number_text.len && number_text[index] == '+')
            {
                index += 1;
            }
            else
            {
                if (index < number_text.len && number_text[index] == '-')
                {
                    normalized.append_char('-');
                    index += 1;
                }
            }
            sz leading_zero_count = 0;
            while (index + leading_zero_count < number_text.len
				&& number_text[index + leading_zero_count] == '0'
				&& index + leading_zero_count + 1 < number_text.len)
            {
                leading_zero_count += 1;
            }
            index += leading_zero_count;
            continue;
        }
        if (symbol == '.')
        {
            has_dot_or_exponent = true;
        }
        normalized.append_char(symbol);
        index += 1;
    }
    if (!has_dot_or_exponent)
    {
        normalized.append(".0");
    }
    return normalized.str_view();
}

fn void append_the_json_stamp(DString* out, DateTime stamp_value, String dt_format_text)
{
    if (dt_format_text == "time")
    {
        if (stamp_value.year == 1970 && stamp_value.month == Month.JANUARY && stamp_value.day == 2
            && stamp_value.hour == 0 && stamp_value.min == 0)
        {
            append_the_json_string(out, "24:00");
            return;
        }
        append_the_json_string(out, string::tformat("%02d:%02d", (int)stamp_value.hour, (int)stamp_value.min));
        return;
    }
    if (dt_format_text == "date")
    {
        append_the_json_string(out, stamp_value.format(tmem, DateTimeFormat.DATEONLY));
        return;
    }
    if (dt_format_text == "seconds")
    {
        append_the_json_string(out, stamp_value.format(tmem, DateTimeFormat.RFC3339));
        return;
    }
    if (dt_format_text == "minutes")
    {
        append_the_json_string(out, string::tformat("%04d-%02d-%02d %02d:%02d",
            stamp_value.year, stamp_value.month.ordinal + 1, (int)stamp_value.day, (int)stamp_value.hour, (int)stamp_value.min));
        return;
    }
    if (stamp_value.usec < 0)
    {
        long instant_useconds   = (long)stamp_value.time;
        long remainder_useconds = instant_useconds % 1000000;
        stamp_value             = datetime::from_time((Time)(instant_useconds - remainder_useconds - 1000000));
        stamp_value.usec        = (int)(1000000 + remainder_useconds);
    }
    append_the_json_string(out, stamp_value.format(tmem, DateTimeFormat.RFC3339MS));
}
