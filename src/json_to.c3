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

const sz JSON_STAMP_TEXT_CAPACITY_IN_BYTES = 28;

macro String toJson(Value* value) <Value>
{
    DString out = dstring::temp();
    writeTheJsonValue{Value}(&out, *value, false);
    return out.str_view();
}

macro String @theWireKeyOfTheMember($field)
{
    String wireKeyText = $field.name;
    $if $field.has_tag("json_name"):
        wireKeyText = $field.get_tag("json_name");
    $endif
    return wireKeyText;
}

macro void @writeTheJsonMembers($Type, DString* out, #value)
{
    bool firstMemberFlag = true;
    $foreach $field : $Type::members:
    {
        $if !$field.has_tag("json_skip"):
            var $FieldType = $field.type;
            $if $FieldType::kind == TypeKind.POINTER && $field.has_tag("json_raw"):
                if (#value.$field == null)
                {
                    writeTheJsonMemberHead(out, @theWireKeyOfTheMember($field), &firstMemberFlag);
                    out.append("null");
                }
                else if ((*#value.$field).len > 0)
                {
                    writeTheJsonMemberHead(out, @theWireKeyOfTheMember($field), &firstMemberFlag);
                    out.append(*#value.$field);
                }
            $else
                bool minuteGrainFlag = false;
                $if $field.has_tag("json_dt_format"):
                    minuteGrainFlag = $field.get_tag("json_dt_format") == "minutes";
                $endif
                $if $FieldType::kind == TypeKind.POINTER && $field.has_tag("json_omit_null"):
                    if (#value.$field != null)
                    {
                        writeTheJsonMemberHead(out, @theWireKeyOfTheMember($field), &firstMemberFlag);
                        writeTheJsonValue{$FieldType}(out, #value.$field, minuteGrainFlag);
                    }
                $else
                    writeTheJsonMemberHead(out, @theWireKeyOfTheMember($field), &firstMemberFlag);
                    writeTheJsonValue{$FieldType}(out, #value.$field, minuteGrainFlag);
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

fn void writeTheJsonValue(DString* out, Value value, bool minuteGrainFlag) <Value>
{
    $if has_json_encode(Value):
        Object* encoded = value.encode();
        writeTheDocumentValue(out, encoded, false);
        return;
    $endif
    $switch Value::kind:
        $case CONSTDEF:
        $case TYPEDEF:
            $if Value == String:
                appendTheJsonString(out, value);
            $else
                var $Inner = Value::inner;
                writeTheJsonValue{$Inner}(out, ($Inner)value, minuteGrainFlag);
            $endif
        $case SIGNED_INT:
        $case UNSIGNED_INT:
            out.appendf("%d", value);
        $case FLOAT:
            out.append(theRealNumberWireText((double)value));
        $case BOOL:
            out.append(value ? "true" : "false");
        $case ENUM:
            appendTheJsonString(out, value.wire);
        $case STRUCT:
            $if Value::is_generic(List):
                var $Element = Value::generic_args[0];
                out.append("[");
                foreach (elementIndex, elementValue : value.array_view())
                {
                    if (elementIndex > 0)
                    {
                        out.append(",");
                    }
                    writeTheJsonValue{$Element}(out, elementValue, minuteGrainFlag);
                }
                out.append("]");
            $else
                $if Value::is_generic(HashMap):
                    writeTheJsonValueMap{Value}(out, &value, minuteGrainFlag);
                $else
                    $if Value::is_generic(SortedMap):
                        writeTheJsonValueMap{Value}(out, &value, minuteGrainFlag);
                    $else
                        $if Value == DateTime:
                            appendTheJsonStamp(out, value, minuteGrainFlag);
                        $else
                            $if Value == TzDateTime:
                                appendTheJsonStamp(out, value.date_time, minuteGrainFlag);
                            $else
                                out.append("{");
                                @writeTheJsonMembers(Value, out, &value);
                                out.append("}");
                            $endif
                        $endif
                    $endif
                $endif
            $endif
        $case ANY:
            if (value.ptr == null)
            {
                out.append("null");
                return;
            }
            double anyNumberSample = 0.0;
            String anyTextSample = "";
            bool anyBooleanSample = false;
            long[] anyListSample = {};
            if (value.type == @typeid(anyNumberSample))
            {
                out.append(theRealNumberWireText(*(double*)value.ptr));
                return;
            }
            if (value.type == @typeid(anyTextSample))
            {
                appendTheJsonString(out, *(String*)value.ptr);
                return;
            }
            if (value.type == @typeid(anyBooleanSample))
            {
                out.append(*(bool*)value.ptr ? "true" : "false");
                return;
            }
            if (value.type == @typeid(anyListSample))
            {
                long[]* anyNumbers = (long[]*)value.ptr;
                out.append("[");
                foreach (anyNumberIndex, anyNumberValue : *anyNumbers)
                {
                    if (anyNumberIndex > 0)
                    {
                        out.append(",");
                    }
                    out.appendf("%d", anyNumberValue);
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
                writeTheDocumentValue(out, value, false);
            $else
                writeTheJsonValue{$Pointee}(out, *value, minuteGrainFlag);
            $endif
        $case SLICE:
        $case ARRAY:
            var $Element = Value::inner;
            out.append("[");
            foreach (elementIndex, elementValue : value)
            {
                if (elementIndex > 0)
                {
                    out.append(",");
                }
                writeTheJsonValue{$Element}(out, elementValue, minuteGrainFlag);
            }
            out.append("]");
        $default:
            $error "json_c3::toJson: the member type is not serializable";
    $endswitch
}

fn void writeTheJsonValueMap(DString* out, Map* map, bool minuteGrainFlag) <Map>
{
    $if Map::is_generic(HashMap) || Map::is_generic(SortedMap):
        var $Key = Map::generic_args[0];
        $if $Key != String:
            $error "json_c3::toJson: a dynamic object needs text keys";
        $endif
        var $Mapped = Map::generic_args[1];
        out.append("{");
        bool firstEntryFlag = true;
        var entries @safeinfer = map.iter();
        foreach (entry : entries)
        {
            if (!firstEntryFlag)
            {
                out.append(",");
            }
            firstEntryFlag = false;
            appendTheJsonString(out, entry.key);
            out.append(":");
            writeTheJsonValue{$Mapped}(out, entry.value, minuteGrainFlag);
        }
        out.append("}");
    $endif
}

fn void writeTheJsonMemberHead(DString* out, String wireKeyText, bool* firstMemberFlag)
{
    if (!*firstMemberFlag)
    {
        out.append(",");
    }
    *firstMemberFlag = false;
    appendTheJsonString(out, wireKeyText);
    out.append(":");
}

fn void appendTheJsonString(DString* out, String text)
{
    out.append("\"");
    appendTheEscapedJsonText(out, text);
    out.append("\"");
}

fn void appendTheEscapedJsonText(DString* out, String text)
{
    sz runStartIndex = 0;
    foreach (byteIndex, singleByte : text)
    {
        if (singleByte != '"' && singleByte != '\\' && singleByte >= 0x20)
        {
            continue;
        }
        if (byteIndex > runStartIndex)
        {
            out.append(text[runStartIndex:byteIndex - runStartIndex]);
        }
        switch (singleByte)
        {
            case '"':
                out.append("\\\"");
            case '\\':
                out.append("\\\\");
            default:
                out.append(JSON_ESCAPE_TEXTS[singleByte]);
        }
        runStartIndex = byteIndex + 1;
    }
    if (text.len > runStartIndex)
    {
        out.append(text[runStartIndex:text.len - runStartIndex]);
    }
}

fn String theRealNumberWireText(double realNumberValue)
{
    if (!math::is_finite(realNumberValue))
    {
        return "null";
    }
    return string::tformat("%.17g", realNumberValue);
}

fn void appendTheJsonStamp(DString* out, DateTime stampValue, bool minuteGrainFlag)
{
    char[JSON_STAMP_TEXT_CAPACITY_IN_BYTES] stampBuffer;
    sz stampTextLength = formatTheStampIntoTheBuffer(stampValue, stampBuffer[..], minuteGrainFlag);
    appendTheJsonString(out, (String)stampBuffer[:stampTextLength]);
}

fn sz formatTheStampIntoTheBuffer(DateTime stampValue, char[] destination, bool minuteGrainFlag)
{
    if (destination.len < JSON_STAMP_TEXT_CAPACITY_IN_BYTES)
    {
        return 0;
    }
    int yearValue = stampValue.year;
    destination[0] = (char)('0' + (yearValue / 1000) % 10);
    destination[1] = (char)('0' + (yearValue / 100) % 10);
    destination[2] = (char)('0' + (yearValue / 10) % 10);
    destination[3] = (char)('0' + yearValue % 10);
    destination[4] = '-';
    writeTheStampFieldDigits(destination[5:2], stampValue.month.ordinal + 1);
    destination[7] = '-';
    writeTheStampFieldDigits(destination[8:2], stampValue.day);
    destination[10] = minuteGrainFlag ? ' ' : 'T';
    writeTheStampFieldDigits(destination[11:2], stampValue.hour);
    destination[13] = ':';
    writeTheStampFieldDigits(destination[14:2], stampValue.min);
    if (minuteGrainFlag)
    {
        return 16;
    }
    destination[16] = ':';
    writeTheStampFieldDigits(destination[17:2], stampValue.sec);
    long fractionMicroseconds = (long)stampValue.usec;
    if (fractionMicroseconds < 0)
    {
        fractionMicroseconds = fractionMicroseconds + 1000000;
    }
    destination[19] = '.';
    destination[20] = (char)('0' + (int)((fractionMicroseconds / 100000) % 10));
    destination[21] = (char)('0' + (int)((fractionMicroseconds / 10000) % 10));
    destination[22] = (char)('0' + (int)((fractionMicroseconds / 1000) % 10));
    destination[23] = (char)('0' + (int)((fractionMicroseconds / 100) % 10));
    destination[24] = (char)('0' + (int)((fractionMicroseconds / 10) % 10));
    destination[25] = (char)('0' + (int)(fractionMicroseconds % 10));
    destination[26] = 'Z';
    return 27;
}

fn void writeTheStampFieldDigits(char[] destination, int fieldValue)
{
    destination[0] = (char)('0' + (fieldValue / 10) % 10);
    destination[1] = (char)('0' + fieldValue % 10);
}
