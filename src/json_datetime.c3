// json_datetime — the DateTime/TzDateTime wire arms of the reflection walk.
//
// THE STAMP WIRE LAW: a DateTime or TzDateTime member rides the wire as the
// quoted text `YYYY-MM-DDTHH:MM:SS.ffffffZ` — microsecond precision, always
// zero-padded, always Z. The bytes are BYTE-COMPATIBLE with the foundation
// conversors' timestamp format (the api_c3 timestamps.c3 emitter and the
// row_reader.c3 parse door), both of which are ported here verbatim so no
// caller ever grows a datetime-to-text conversion of its own: the marshal
// arm IS the emitter, the unmarshal arm IS the parse door.
//
// THE EPOCH IS MICROSECONDS. std::time's Time is a count of epoch
// MICROSECONDS (time::SEC == 1_000_000), and DateTime.time carries that
// count — the marshal renders the broken-down fields plus the sub-second
// microseconds (negative microseconds, the pre-epoch shape the stdlib
// division leaves behind, are normalized the way the conversor normalizes
// them: add one second's worth). The unmarshal folds the parsed
// seconds-plus-microseconds straight back into a Time and answers it through
// datetime::from_time, so the round trip is the same instant bit for bit.
//
// THE Z LAW AND THE OFFSET. The wire never carries an offset: a TzDateTime
// renders its wall-clock fields followed by Z, exactly the shape the
// foundation reading stores ({ DateTime, 0 } — every stamp a UTC stamp), and
// the unmarshal answers a TzDateTime with gmt_offset 0. The member's own
// gmt_offset does not travel; a caller holding a non-zero offset owns the
// shift above this module.
//
// THE MINUTE GRAIN. The @tag("json_dt_format", "minutes") tag on the member
// (attrmacro spelling @JsonDtFormat) renders `YYYY-MM-DDTHH:MM` — minute
// grain, some wire shapes use it. The tag is a MARSHAL tag: the unmarshal
// parses both shapes (and the date-only `YYYY-MM-DD` the conversors accept)
// back into the same Time regardless of the member's grain, so a minute
// wire binds to a microsecond member as midnight exactly.
//
// EVERY BYTE the stamp arms emit rides the writer doors: the text is built
// into the writer's prefix-and-quote flow and through the serde-exact escape
// table (a no-op for the digits, '-', ':', '.', 'T' and 'Z' the format
// carries — the law holds by construction, not by exception). A parse the
// door refuses is the reader's wrong-kind fault, JSON_FIELD_NOT_FOUND, the
// same refusal every typed getter answers.

module json_c3;

import std::time;
import std::time::datetime;

// The house stamp buffer: the full grain holds 26 bytes (plus the terminator
// the conversor writes), the minute grain 16 — 28 carries both with room.
const sz JSON_STAMP_TEXT_CAPACITY_IN_BYTES = 28;

/* Writes one zero-padded two-digit clock field: the conversor's digit pair,
   ported verbatim. */
fn void writeTheStampFieldDigits(char[] destination, int fieldValue)
{
    destination[0] = (char)('0' + (fieldValue / 10) % 10);
    destination[1] = (char)('0' + fieldValue % 10);
}

/* Fills one stamp wire text from a DateTime's broken-down fields: full grain
   `YYYY-MM-DDTHH:MM:SS.ffffffZ` (27 bytes), or with minuteGrainFlag
   `YYYY-MM-DDTHH:MM` (16 bytes). Answers the written length, or 0 when the
   destination cannot carry the full grain (the 28-byte house buffer always
   does). The sub-second microseconds read off DateTime.usec, negative
   pre-epoch values normalized the conversor's way. */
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

/* Writes one DateTime field in the stamp wire format: comma, key, the quoted
   text through the escape table. Inside an array the key is ignored and only
   the quoted value is written — the slice elements ride the same door. */
fn void JsonWriter.writeTheStampToTheJsonObject(&self, String keyText, DateTime stampValue, bool minuteGrainFlag)
{
    if (!self.checkIfTheWriterAcceptsTheValue(keyText))
    {
        return;
    }
    char[JSON_STAMP_TEXT_CAPACITY_IN_BYTES] stampBuffer;
    sz stampTextLength = formatTheStampIntoTheBuffer(stampValue, stampBuffer[..], minuteGrainFlag);
    self.targetBuffer.append("\"");
    self.appendTheEscapedJsonText((String)stampBuffer[:stampTextLength]);
    self.targetBuffer.append("\"");
}

/* The TzDateTime twin: the wire carries no offset, so the wall-clock fields
   of the member's own DateTime ride under the Z law and the member's
   gmt_offset never reaches the bytes. */
fn void JsonWriter.writeTheTzStampToTheJsonObject(&self, String keyText, TzDateTime stampValue, bool minuteGrainFlag)
{
    self.writeTheStampToTheJsonObject(keyText, stampValue.date_time, minuteGrainFlag);
}

/* Reads one run of decimal digits at the cursor and advances it past them:
   the conversors' digit reader, ported verbatim. */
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

/* Reads one stamp field and its trailing separator, refusing when the
   separator is missing: the conversors' field reader, ported verbatim. */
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

/* Counts the whole days from the 1970-01-01 epoch to one civil date: the
   conversors' days-from-civil, ported verbatim. */
fn long countTheDaysSinceTheUnixEpoch(long yearValue, long monthValue, long dayValue)
{
    long shiftedYear = yearValue - (monthValue <= 2 ? 1 : 0);
    long fourHundredYearBlockCount = (shiftedYear >= 0 ? shiftedYear : shiftedYear - 399) / 400;
    long yearInsideTheBlock = shiftedYear - fourHundredYearBlockCount * 400;
    long dayOfTheYear = (153 * (monthValue + (monthValue > 2 ? -3 : 9)) + 2) / 5 + dayValue - 1;
    long dayInsideTheBlock = yearInsideTheBlock * 365 + yearInsideTheBlock / 4 - yearInsideTheBlock / 100 + dayOfTheYear;
    return fourHundredYearBlockCount * 146097 + dayInsideTheBlock - 719468;
}

/* Parses one stamp wire text into the epoch-microsecond Time it spells:
   the conversors' parse door, ported verbatim, folded with the reading's
   final `unixSeconds * time::SEC + microseconds` step. Accepts the full
   grain, the minute grain, and the date-only shape (midnight), a 'T' or a
   space between the date and the clock, one to six fraction digits
   (right-padded), and 'Z' or a +/-hh:mm offset — every text must be
   consumed, and the civil ranges are enforced (month 1-12, day 1-31, hour
   <= 23, minute <= 59, second <= 60). */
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
        bool isNegativeOffset = stampText[cursorIndex] == '-';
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
        if (isNegativeOffset)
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

/* Answers the DateTime one stamp wire text spells, or the wrong-kind fault
   when the text is not a stamp the parse door accepts. */
fn DateTime? readTheDateTimeFromTheStampText(String stampText)
{
    Time parsedTime;
    if (!parseTheStampTextAsTime(stampText, &parsedTime))
    {
        return JSON_FIELD_NOT_FOUND~;
    }
    return datetime::from_time(parsedTime);
}

/* The TzDateTime twin: the Z law gives every parsed stamp the UTC spelling —
   gmt_offset 0, exactly the shape the foundation reading stores. */
fn TzDateTime? readTheTzDateTimeFromTheStampText(String stampText)
{
    Time parsedTime;
    if (!parseTheStampTextAsTime(stampText, &parsedTime))
    {
        return JSON_FIELD_NOT_FOUND~;
    }
    return datetime::from_time_tz(parsedTime, 0);
}
