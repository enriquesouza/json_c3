module json_c3;

import std::collections;
import std::collections::object;
import std::collections::list;
import std::encoding::json;
import std::sort;
import std::time;
import std::time::datetime;

excuse {
    JSON_BODY_REFUSED,
    JSON_FIELD_NOT_FOUND,
}

const sz JSON_MAXIMUM_NESTING_DEPTH = 127;

const long JSON_ONE_DAY_IN_SECONDS = 86400;
const long JSON_ONE_HOUR_IN_SECONDS = 3600;

// A type with a static `decode(Object*)` method binds from its JSON node through
// that method — the native typed representation of a value the wire spells
// another way (a clock "HH:MM" becomes typed minutes, never a String field).
macro bool has_json_decode($Ty) @const
{
    $if $Ty::kind == TypeKind.STRUCT || $Ty::kind == TypeKind.TYPEDEF:
        $foreach $method : $Ty::methods:
            $if $method == "decode":
                return true;
            $endif
        $endforeach
    $endif
    return false;
}

macro Value? fromJson(String jsonText) <Value>
{
    Object*? document = parseDocument(jsonText);
    if (@catch(document))
    {
        return JSON_BODY_REFUSED~;
    }
    Value boundValue;
    $if Value::kind == TypeKind.STRUCT && !Value::is_generic(List) && !Value::is_generic(HashMap) && !Value::is_generic(SortedMap) && Value != Object && !has_json_decode(Value):
        if (!(document!!).is_map())
        {
            return JSON_BODY_REFUSED~;
        }
    $endif
    bindTheJsonValue{Value}(document!!, &boundValue)!;
    return boundValue;
}

fn Object*? parseDocument(String jsonText)
{
    if (jsonText.len == 0 || !staysWithinTheNestingLaw(jsonText))
    {
        return JSON_BODY_REFUSED~;
    }
    json::max_depth = (int)(JSON_MAXIMUM_NESTING_DEPTH + 1);
    Object*? document = json::parse(tmem, jsonText, JsonFlavor.JSON);
    if (@catch(document))
    {
        return JSON_BODY_REFUSED~;
    }
    return document;
}

fn bool checkIfTheTextIsAJsonValue(String jsonText)
{
    return @ok(parseDocument(jsonText));
}

fn String? canonicalize(String jsonText)
{
    Object*? document = parseDocument(jsonText);
    if (@catch(document))
    {
        return JSON_BODY_REFUSED~;
    }
    DString out = dstring::temp();
    writeTheDocumentValue(&out, document!!, true);
    return out.str_view();
}

fn Object* withoutKeys(Object* document, String[] removedKeyTexts)
{
    Object* redactedDocument = object::new_obj(tmem);
    document.@each_entry(; String keyText, Object* memberValue)
    {
        bool removeTheMemberFlag = false;
        foreach (removedKeyText : removedKeyTexts)
        {
            if (removedKeyText == keyText)
            {
                removeTheMemberFlag = true;
            }
        }
        if (!removeTheMemberFlag)
        {
            redactedDocument.set(keyText, memberValue);
        }
    };
    return redactedDocument;
}

fn int compareTheTextsBytewise(String firstText, String secondText)
{
    return firstText.compare_to(secondText);
}

fn bool staysWithinTheNestingLaw(String text)
{
    sz nestingDepth = 0;
    bool insideStringFlag = false;
    bool nextByteIsEscapedFlag = false;
    foreach (singleByte : text)
    {
        if (insideStringFlag)
        {
            if (nextByteIsEscapedFlag)
            {
                nextByteIsEscapedFlag = false;
            }
            else if (singleByte == '\\')
            {
                nextByteIsEscapedFlag = true;
            }
            else if (singleByte == '"')
            {
                insideStringFlag = false;
            }
            continue;
        }
        if (singleByte == '"')
        {
            insideStringFlag = true;
        }
        else if (singleByte == '[' || singleByte == '{')
        {
            nestingDepth += 1;
            if (nestingDepth > JSON_MAXIMUM_NESTING_DEPTH)
            {
                return false;
            }
        }
        else if (singleByte == ']' || singleByte == '}')
        {
            if (nestingDepth == 0)
            {
                return false;
            }
            nestingDepth -= 1;
        }
    }
    return true;
}

fn void writeTheDocumentValue(DString* out, Object* node, bool sortKeysFlag)
{
    if (node.type == void*::typeid)
    {
        out.append("null");
        return;
    }
    if (node.is_string())
    {
        appendTheJsonString(out, node.s);
        return;
    }
    if (node.is_bool())
    {
        out.append(node.b ? "true" : "false");
        return;
    }
    if (node.is_float())
    {
        out.append(theRealNumberWireText(node.f));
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
        sz elementCount = node.get_len();
        for (sz elementIndex = 0; elementIndex < elementCount; elementIndex += 1)
        {
            if (elementIndex > 0)
            {
                out.append(",");
            }
            writeTheDocumentValue(out, node.get_at(elementIndex), sortKeysFlag);
        }
        out.append("]");
        return;
    }
    out.append("{");
    if (sortKeysFlag)
    {
        List{String} keyTexts = { .allocator = tmem };
        node.@each_entry(; String keyText, Object* memberValue)
        {
            keyTexts.push(keyText);
        };
        sort::insertionsort(keyTexts.array_view(), &compareTheTextsBytewise);
        foreach (keyIndex, keyText : keyTexts.array_view())
        {
            if (keyIndex > 0)
            {
                out.append(",");
            }
            appendTheJsonString(out, keyText);
            out.append(":");
            writeTheDocumentValue(out, node.get(keyText)!!, sortKeysFlag);
        }
    }
    else
    {
        bool firstEntryFlag = true;
        node.@each_entry(; String keyText, Object* memberValue)
        {
            if (!firstEntryFlag)
            {
                out.append(",");
            }
            firstEntryFlag = false;
            appendTheJsonString(out, keyText);
            out.append(":");
            writeTheDocumentValue(out, memberValue, sortKeysFlag);
        };
    }
    out.append("}");
}

macro void? @bindTheJsonMembers($Type, Object* node, #slot)
{
    $foreach $field : $Type::members:
    {
        $if !$field.has_tag("json_skip"):
            Object*? foundValue = node.get(@theWireKeyOfTheMember($field));
            if (!@catch(foundValue))
            {
                $if $field.has_tag("json_raw"):
                    if (!foundValue!!.is_null())
                    {
                        Object* rawNode = foundValue!!;
                        String* rawTextSlot = alloc::new(tmem, String);
                        *rawTextSlot = toJson{Object*}(&rawNode);
                        String** rawSlot = &#slot.$field;
                        *rawSlot = rawTextSlot;
                    }
                $else
                    bindTheJsonValue{$field.type}(foundValue!!, &#slot.$field)!;
                $endif
            }
        $endif
    }
    $endforeach
}

fn void? bindTheJsonValue(Object* node, Slot* slot) <Slot>
{
    $if has_json_decode(Slot):
        slot.decode(node)!;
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
                bindTheJsonValue{$Inner}(node, ($Inner*)slot)!;
            $endif
        $case SIGNED_INT:
            if (!node.is_int())
            {
                return JSON_FIELD_NOT_FOUND~;
            }
            *slot = (Slot)node.i;
        $case UNSIGNED_INT:
            if (!node.is_int() || node.i < 0)
            {
                return JSON_FIELD_NOT_FOUND~;
            }
            *slot = (Slot)node.i;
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
            *slot = Slot::lookup_field(wire, node.s) ?? JSON_FIELD_NOT_FOUND~!;
        $case STRUCT:
            $if Slot::is_generic(List):
                bindTheJsonValueList{Slot}(node, slot)!;
            $else
                bindTheJsonValueStructure{Slot}(node, slot)!;
            $endif
            return;
        $case ANY:
            if (node.is_int())
            {
                double* numberSlot = alloc::new(tmem, double);
                *numberSlot = (double)node.i;
                *slot = numberSlot;
                return;
            }
            if (node.is_float())
            {
                double* numberSlot = alloc::new(tmem, double);
                *numberSlot = node.f;
                *slot = numberSlot;
                return;
            }
            if (node.is_string())
            {
                String* textSlot = alloc::new(tmem, String);
                *textSlot = node.s;
                *slot = textSlot;
                return;
            }
            if (node.is_bool())
            {
                bool* booleanSlot = alloc::new(tmem, bool);
                *booleanSlot = node.b;
                *slot = booleanSlot;
                return;
            }
            if (node.is_array())
            {
                sz elementCount = node.get_len();
                long[]* numbersSlot = alloc::new(tmem, long[]);
                long[] numbers = alloc::new_array(tmem, long, elementCount);
                for (sz elementIndex = 0; elementIndex < elementCount; elementIndex += 1)
                {
                    Object* element = node.get_at(elementIndex);
                    if (!element.is_int())
                    {
                        return JSON_FIELD_NOT_FOUND~;
                    }
                    numbers[elementIndex] = (long)element.i;
                }
                *numbersSlot = numbers;
                *slot = numbersSlot;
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
                bindTheJsonPointer{Slot}(node, slot)!;
            $endif
        $case SLICE:
        $case ARRAY:
            if (!node.is_array())
            {
                return JSON_FIELD_NOT_FOUND~;
            }
            var $Element = Slot::inner;
            sz elementCount = node.get_len();
            $if Slot::kind == TypeKind.SLICE:
                *slot = alloc::new_array(tmem, $Element, elementCount);
            $endif
            for (sz elementIndex = 0; elementIndex < elementCount; elementIndex += 1)
            {
                bindTheJsonValue{$Element}(node.get_at(elementIndex), &(*slot)[elementIndex])!;
            }
        $default:
            $error "json_c3::fromJson: the member type is not bindable";
    $endswitch
}

fn void? bindTheJsonValueList(Object* node, Slot* slot) <Slot>
{
    $if Slot::is_generic(List):
        if (!node.is_array())
        {
            return JSON_FIELD_NOT_FOUND~;
        }
        var $Element = Slot::generic_args[0];
        slot.tinit();
        sz elementCount = node.get_len();
        for (sz elementIndex = 0; elementIndex < elementCount; elementIndex += 1)
        {
            $Element* elementSlot = alloc::new(tmem, $Element);
            bindTheJsonValue{$Element}(node.get_at(elementIndex), elementSlot)!;
            slot.push(*elementSlot);
        }
    $endif
}

fn void? bindTheJsonValueStructure(Object* node, Slot* slot) <Slot>
{
    $if Slot::kind == TypeKind.STRUCT && !Slot::is_generic(List):
        $if Slot::is_generic(HashMap):
            bindTheJsonValueMap{Slot}(node, slot)!;
        $else
            $if Slot::is_generic(SortedMap):
                bindTheJsonValueMap{Slot}(node, slot)!;
            $else
                $if Slot == DateTime:
                    if (!node.is_string())
                    {
                        return JSON_FIELD_NOT_FOUND~;
                    }
                    *slot = readTheDateTimeFromTheStampText(node.s)!;
                $else
                    $if Slot == TzDateTime:
                        if (!node.is_string())
                        {
                            return JSON_FIELD_NOT_FOUND~;
                        }
                        *slot = readTheTzDateTimeFromTheStampText(node.s)!;
                    $else
                        if (!node.is_map())
                        {
                            return JSON_FIELD_NOT_FOUND~;
                        }
                        @bindTheJsonMembers(Slot, node, slot)!;
                    $endif
                $endif
            $endif
        $endif
    $endif
}

fn void? bindTheJsonValueMap(Object* node, Slot* slot) <Slot>
{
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
        node.@each_entry(; String keyText, Object* mappedValue)
        {
            $if Slot::is_generic(HashMap):
                $Mapped* mappedSlot = slot.get_or_create_ref(keyText);
                bindTheJsonValue{$Mapped}(mappedValue, mappedSlot)!;
            $else
                $Mapped mappedValueBound;
                bindTheJsonValue{$Mapped}(mappedValue, &mappedValueBound)!;
                slot.set(keyText, mappedValueBound);
            $endif
        };
    $endif
}

fn void? bindTheJsonPointer(Object* node, Slot* slot) <Slot>
{
    $if Slot::kind == TypeKind.POINTER:
        $if !(Slot::inner == Object):
            var $Pointee = Slot::inner;
            $Pointee* pointeeSlot = alloc::new(tmem, $Pointee);
            bindTheJsonValue{$Pointee}(node, pointeeSlot)!;
            *slot = pointeeSlot;
        $endif
    $endif
}

fn long readTheStampDigitsAtTheCursorIndex(String text, sz* cursorIndexPointer)
{
    long wholeNumber = 0;
    while (*cursorIndexPointer < text.len && text[*cursorIndexPointer].is_digit())
    {
        wholeNumber = wholeNumber * 10 + (long)(text[*cursorIndexPointer] - '0');
        *cursorIndexPointer += 1;
    }
    return wholeNumber;
}

fn bool readTheStampFieldAndSeparator(String stampText, sz* cursorIndexPointer, char fieldSeparatorByte, long* outFieldValue)
{
    *outFieldValue = readTheStampDigitsAtTheCursorIndex(stampText, cursorIndexPointer);
    if (*cursorIndexPointer >= stampText.len || stampText[*cursorIndexPointer] != fieldSeparatorByte)
    {
        return false;
    }
    *cursorIndexPointer += 1;
    return true;
}

fn long countTheDaysSinceTheUnixEpoch(long yearValue, long monthValue, long dayValue)
{
    long shiftedYear = yearValue - (monthValue <= 2 ? 1 : 0);
    long fourHundredYearBlockCount = (shiftedYear >= 0 ? shiftedYear : shiftedYear - 399) / 400;
    long yearInsideTheBlock = shiftedYear - fourHundredYearBlockCount * 400;
    long dayOfTheYear = (153 * (monthValue + (monthValue > 2 ? -3 : 9)) + 2) / 5 + dayValue - 1;
    long dayInsideTheBlock = yearInsideTheBlock * 365 + yearInsideTheBlock / 4 - yearInsideTheBlock / 100 + dayOfTheYear;
    return fourHundredYearBlockCount * 146097 + dayInsideTheBlock - 719468;
}

fn bool parseTheStampTextAsTime(String stampText, Time* outTimeValue)
{
    if (stampText.len == 0 || outTimeValue == null)
    {
        return false;
    }
    sz cursorIndex = 0;
    long yearValue = 0;
    if (!readTheStampFieldAndSeparator(stampText, &cursorIndex, '-', &yearValue))
    {
        return false;
    }
    long monthValue = 0;
    if (!readTheStampFieldAndSeparator(stampText, &cursorIndex, '-', &monthValue))
    {
        return false;
    }
    long dayValue = readTheStampDigitsAtTheCursorIndex(stampText, &cursorIndex);
    long hourValue = 0;
    long minuteValue = 0;
    long secondValue = 0;
    if (cursorIndex < stampText.len && (stampText[cursorIndex] == 'T' || stampText[cursorIndex] == ' '))
    {
        cursorIndex += 1;
        hourValue = readTheStampDigitsAtTheCursorIndex(stampText, &cursorIndex);
        if (cursorIndex >= stampText.len || stampText[cursorIndex] != ':')
        {
            return false;
        }
        cursorIndex += 1;
        minuteValue = readTheStampDigitsAtTheCursorIndex(stampText, &cursorIndex);
        if (cursorIndex < stampText.len && stampText[cursorIndex] == ':')
        {
            cursorIndex += 1;
            secondValue = readTheStampDigitsAtTheCursorIndex(stampText, &cursorIndex);
        }
    }
    long fractionMicroseconds = 0;
    if (cursorIndex < stampText.len && stampText[cursorIndex] == '.')
    {
        int fractionDigitCount = 0;
        cursorIndex += 1;
        while (cursorIndex < stampText.len && stampText[cursorIndex].is_digit())
        {
            if (fractionDigitCount < 6)
            {
                fractionMicroseconds = fractionMicroseconds * 10 + (long)(stampText[cursorIndex] - '0');
                fractionDigitCount += 1;
            }
            cursorIndex += 1;
        }
        while (fractionDigitCount < 6)
        {
            fractionMicroseconds = fractionMicroseconds * 10;
            fractionDigitCount += 1;
        }
    }
    long offsetSeconds = 0;
    if (cursorIndex < stampText.len && stampText[cursorIndex] == 'Z')
    {
        cursorIndex += 1;
    }
    else if (cursorIndex < stampText.len && (stampText[cursorIndex] == '+' || stampText[cursorIndex] == '-'))
    {
        bool isNegativeOffsetFlag = stampText[cursorIndex] == '-';
        cursorIndex += 1;
        long offsetHours = readTheStampDigitsAtTheCursorIndex(stampText, &cursorIndex);
        long offsetMinutes = 0;
        if (cursorIndex < stampText.len && stampText[cursorIndex] == ':')
        {
            cursorIndex += 1;
        }
        if (cursorIndex < stampText.len && stampText[cursorIndex].is_digit())
        {
            offsetMinutes = readTheStampDigitsAtTheCursorIndex(stampText, &cursorIndex);
        }
        offsetSeconds = offsetHours * 3600 + offsetMinutes * 60;
        if (isNegativeOffsetFlag)
        {
            offsetSeconds = -offsetSeconds;
        }
    }
    if (cursorIndex != stampText.len)
    {
        return false;
    }
    if (monthValue < 1 || monthValue > 12 || dayValue < 1 || dayValue > 31)
    {
        return false;
    }
    if (hourValue > 23 || minuteValue > 59 || secondValue > 60)
    {
        return false;
    }
    long dayCount = countTheDaysSinceTheUnixEpoch(yearValue, monthValue, dayValue);
    long unixSeconds = dayCount * 86400 + hourValue * 3600 + minuteValue * 60 + secondValue - offsetSeconds;
    *outTimeValue = (Time)(unixSeconds * (long)time::SEC + fractionMicroseconds);
    return true;
}

// The booking wire's day-first spelling: `dd/MM/yyyy` followed by `HH:MM[:SS]`,
// one optional trailing `Z`, no fraction and no offset. The digit widths, the
// range checks and the refusal set are the frozen booking grammar's own walk,
// so the text binds straight to a DateTime/TzDateTime instead of travelling as
// a String: the day and the month take 1..2 digits, the year 4, blanks are
// allowed before every number, the month and the day are checked against the
// real month length, hour 23 and minute 59 are the ceilings, second 60 folds
// onto 59, and the whole text must be consumed after one trailing `Z`. The
// instant is UTC.
fn sz skipTheDayFirstStampBlanks(String stampText, sz cursorIndex)
{
    sz skippedIndex = cursorIndex;
    while (skippedIndex < stampText.len && stampText[skippedIndex].is_blank())
    {
        skippedIndex += 1;
    }
    return skippedIndex;
}

fn bool readTheDayFirstStampNumber(String stampText, sz* cursorIndexPointer, sz maximumDigitCount, long* outNumberValue)
{
    sz digitStartIndex = skipTheDayFirstStampBlanks(stampText, *cursorIndexPointer);
    long numberValue = 0;
    sz digitCount = 0;
    while (digitCount < maximumDigitCount && digitStartIndex + digitCount < stampText.len && stampText[digitStartIndex + digitCount].is_digit())
    {
        numberValue = numberValue * 10 + (long)(stampText[digitStartIndex + digitCount] - '0');
        digitCount += 1;
    }
    if (digitCount == 0)
    {
        return false;
    }
    *outNumberValue = numberValue;
    *cursorIndexPointer = digitStartIndex + digitCount;
    return true;
}

fn bool readTheDayFirstStampSeparator(String stampText, sz* cursorIndexPointer, char expectedByte)
{
    if (*cursorIndexPointer >= stampText.len || stampText[*cursorIndexPointer] != expectedByte)
    {
        return false;
    }
    *cursorIndexPointer += 1;
    return true;
}

fn int getTheDaysInTheStampMonth(long yearValue, long monthValue)
{
    int[12] monthDayCounts = { 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31 };
    if (monthValue == 2 && ((yearValue % 4 == 0 && yearValue % 100 != 0) || yearValue % 400 == 0))
    {
        return 29;
    }
    return monthDayCounts[(int)monthValue - 1];
}

fn bool checkTheDayFirstStampNumbers(long dayValue, long monthValue, long yearValue, long hourValue, long minuteValue, long secondValue)
{
    if (monthValue < 1 || monthValue > 12)
    {
        return false;
    }
    if (hourValue > 23 || minuteValue > 59 || secondValue > 60)
    {
        return false;
    }
    return dayValue >= 1 && dayValue <= (long)getTheDaysInTheStampMonth(yearValue, monthValue);
}

fn bool readTheTimeFromTheDayFirstStampText(String stampText, Time* outTimeValue)
{
    if (stampText.len == 0 || outTimeValue == null)
    {
        return false;
    }
    String trimmedStampText = stampText.trim_charset();
    sz trimmedEndIndex = trimmedStampText.len;
    if (trimmedEndIndex > 0 && trimmedStampText[trimmedEndIndex - 1] == 'Z')
    {
        trimmedEndIndex -= 1;
    }
    String stamp = trimmedStampText[:trimmedEndIndex];
    sz cursorIndex = 0;
    long dayValue = 0;
    long monthValue = 0;
    long yearValue = 0;
    if (!readTheDayFirstStampNumber(stamp, &cursorIndex, 2, &dayValue)
        || !readTheDayFirstStampSeparator(stamp, &cursorIndex, '/')
        || !readTheDayFirstStampNumber(stamp, &cursorIndex, 2, &monthValue)
        || !readTheDayFirstStampSeparator(stamp, &cursorIndex, '/')
        || !readTheDayFirstStampNumber(stamp, &cursorIndex, 4, &yearValue))
    {
        return false;
    }
    cursorIndex = skipTheDayFirstStampBlanks(stamp, cursorIndex);
    long hourValue = 0;
    long minuteValue = 0;
    if (!readTheDayFirstStampNumber(stamp, &cursorIndex, 2, &hourValue)
        || !readTheDayFirstStampSeparator(stamp, &cursorIndex, ':')
        || !readTheDayFirstStampNumber(stamp, &cursorIndex, 2, &minuteValue))
    {
        return false;
    }
    cursorIndex = skipTheDayFirstStampBlanks(stamp, cursorIndex);
    if (cursorIndex != stamp.len || !checkTheDayFirstStampNumbers(dayValue, monthValue, yearValue, hourValue, minuteValue, 0))
    {
        return false;
    }
    long dayCount = countTheDaysSinceTheUnixEpoch(yearValue, monthValue, dayValue);
    long unixSeconds = dayCount * JSON_ONE_DAY_IN_SECONDS + hourValue * JSON_ONE_HOUR_IN_SECONDS + minuteValue * 60;
    *outTimeValue = (Time)(unixSeconds * (long)time::SEC);
    return true;
}

fn bool parseTheStampTextAsAcceptedTime(String stampText, Time* outTimeValue)
{
    if (readTheTimeFromTheDayFirstStampText(stampText, outTimeValue))
    {
        return true;
    }
    return parseTheStampTextAsTime(stampText, outTimeValue);
}

fn DateTime? readTheDateTimeFromTheStampText(String stampText)
{
    Time parsedTime;
    if (!parseTheStampTextAsAcceptedTime(stampText, &parsedTime))
    {
        return JSON_FIELD_NOT_FOUND~;
    }
    return datetime::from_time(parsedTime);
}

fn TzDateTime? readTheTzDateTimeFromTheStampText(String stampText)
{
    Time parsedTime;
    if (!parseTheStampTextAsAcceptedTime(stampText, &parsedTime))
    {
        return JSON_FIELD_NOT_FOUND~;
    }
    return datetime::from_time_tz(parsedTime, 0);
}
