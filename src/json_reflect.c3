// json_reflect — the reflection layer: a dto IS its own wire contract.
//
// THE OWNER DECREE: "tudo via reflection". A dto declares its members and the
// wire contract FOLLOWS THE DECLARATION: marshal walks $Dto::members in
// declaration order — the wire order IS the declaration order, the frozen-key
// law reduced to "spell the struct" — and unmarshal binds the same members by
// the same wire keys. No dto ever grows a hand-written render door: the
// consumer lens is one line, json_c3::marshal{ListingDto}(&listing), and the
// bytes it answers are the JsonWriter's bytes.
//
// THE TAG SET, read at compile time off the member declarations:
//   - @tag("json_skip", true)  (attrmacro spelling @JsonSkip) — the member is
//     SKIPPED entirely: marshal never emits it, unmarshal never reads it,
//     neither direction faults over it. The serde skip law, member-shaped.
//   - @tag("json_name", "wire_key")  (attrmacro spelling @JsonName) — the
//     emitted and expected key is the tag text, not the member name. ONE
//     helper, @theWireKeyOfTheJsonMember, answers the key for BOTH
//     directions, so the rename cannot drift between marshal and unmarshal.
//   - @tag("json_dt_format", "minutes")  (attrmacro spelling @JsonDtFormat) —
//     a DateTime/TzDateTime member renders in MINUTE GRAIN
//     (`YYYY-MM-DDTHH:MM`) instead of the full microsecond stamp. A marshal
//     tag only: the unmarshal parses both shapes back regardless.
//
// THE STAMP MEMBERS. A member of type DateTime, TzDateTime, or a pointer or
// slice of either rides the wire as the quoted stamp text
// `YYYY-MM-DDTHH:MM:SS.ffffffZ` — microsecond precision, always zero-padded,
// always Z, byte-compatible with the foundation conversors' format (the
// emitter and the parse door are ported into json_datetime.c3, which owns
// every stamp byte). A null pointer member writes the explicit
// `"key":null`; the unmarshal parses both grain shapes and the date-only
// shape back into the same instant — Time is epoch MICROSECONDS per
// std::time, and the round trip is the same instant bit for bit.
//
// EVERY BYTE THE MARSHAL EMITS RIDES THE WRITER DOORS of json_writer.c3:
// strings escape through the serde-exact escape table, doubles answer the
// DOUBLE TEXT LAW door, a null pointer member writes the explicit
// `"key":null`, arrays ride the array doors, the comma law holds. The marshal
// is a walker, not a formatter — it spells no JSON of its own.
//
// UNMARSHAL PARSES THROUGH THE READER: parseTheJsonDocument (strict flavor,
// the 127-level serde depth law, object root) and binds members by wire key:
//   - a `T*` member STAYS NULL when the key is absent or null — the serde
//     Option; a present value allocates the pointee on the caller's pool;
//   - a member with no nil spelling (number, bool, String, struct, slice)
//     that the payload omits KEEPS ITS VALUE — a fresh dto reads zero;
//   - unknown payload keys are ignored;
//   - a type mismatch faults JSON_FIELD_NOT_FOUND (the reader's wrong-kind
//     fault): a text is not a number, null is not a value member, a negative
//     whole number is not an unsigned member, an object is not an array. A
//     float member accepts a whole-number payload — the reader's real-number
//     law, because prices and coordinates carry whole numbers.
//
// MEMORY: the marshal's text, and the unmarshal's strings, slices and
// pointer pointees, all live on the caller's pool — call both doors inside an
// @pool exactly like the writer and reader doors (the unmarshal's DOM is
// itself a parseTheJsonDocument tree, pool memory too). Nothing is freed by
// hand; everything dies with the scope in one bulk release.
//
// THE SUPPORTED MEMBER SET: String, the whole numbers, double/float, bool,
// DateTime, TzDateTime, a nested dto struct, a slice of any of them, and `T*`
// of any of them (null spelled). Anything else — an enum, a std container, a
// fixed array — is a COMPILE-TIME error through the walkers' $error arms,
// never garbage bytes.
//
// THE TOP-LEVEL SLICES. marshal_slice answers `[...]` — the array of
// marshaled elements, empty slice as `[]` — and unmarshal_slice parses a
// top-level array back into a pool slice of the declared dto; an array-root
// payload through unmarshal (the object door) still refuses, and a non-array
// root through unmarshal_slice refuses the same JSON_BODY_REFUSED way.

module json_c3;

import std::collections::object;
import std::collections::list;
import std::time;

// Renames a member's wire key: String contractIdText @JsonName("contract_id");
attrmacro @JsonName(value) = @tag("json_name", value);

// Skips a member in both directions: String internalNoteText @JsonSkip;
attrmacro @JsonSkip = @tag("json_skip", true);

// Omits a null pointer member entirely: double* miles @JsonOmitNull; the
// key disappears when the pointer is null and rides the walker when filled.
attrmacro @JsonOmitNull = @tag("json_omit_null", true);

// Embeds a pointer-to-text member as ALREADY-SERIALIZED JSON: String* result
// @JsonRaw; the text rides the writer's raw door verbatim and a null pointer
// spells the explicit "key":null.
attrmacro @JsonRaw = @tag("json_raw", true);

// Renders a DateTime/TzDateTime member in minute grain (YYYY-MM-DDTHH:MM)
// instead of the full microsecond stamp: DateTime stampedAt @JsonDtFormat("minutes");
attrmacro @JsonDtFormat(value) = @tag("json_dt_format", value);

/* The wire key of one member: its name, or the @json_name tag text. The ONE
   key answer for both directions — the rename cannot drift between marshal
   and unmarshal because neither walker spells a key of its own. */
macro String @theWireKeyOfTheJsonMember($field)
{
    String wireKeyText = $field.name;
    $if $field.has_tag("json_name"):
        wireKeyText = $field.get_tag("json_name");
    $endif
    return wireKeyText;
}

/* Marshals one dto into the compact frozen wire format: the members in
   DECLARATION order — the wire order IS the declaration order — every byte
   through the writer doors. The text lives on the caller's pool. */
macro String marshal(Dto* value) <Dto>
{
    JsonWriter writer = createTheJsonWriter();
    writer.startTheJsonObject();
    @writeTheDtoMembersToTheJsonWriter(Dto, &writer, value);
    writer.endTheJsonObject();
    return writer.getTheJsonText();
}

/* Marshals one slice of dtos as the top-level JSON array of their marshaled
   elements — `[...]`, the empty slice as `[]`. Every element walks its own
   declaration through the same walker a member value rides, so a slice of
   stamp-carrying dtos spells the same element bytes the object door spells.
   The text lives on the caller's pool. */
macro String marshal_slice(Dto[] items) <Dto>
{
    JsonWriter writer = createTheJsonWriter();
    writer.startTheJsonArray();
    foreach (elementValue : items)
    {
        writer.startTheJsonObject();
        @writeTheDtoMembersToTheJsonWriter(Dto, &writer, elementValue);
        writer.endTheJsonObject();
    }
    writer.endTheJsonArray();
    return writer.getTheJsonText();
}

/* Walks the declared members of one dto in declaration order and writes each
   one under its wire key; a @json_skip member never reaches the doors, and a
   null pointer member carrying @json_omit_null never does either (the filled
   pointer walks unchanged). The @json_dt_format tag turns into the
   minute-grain flag the stamp arms read. */
macro void @writeTheDtoMembersToTheJsonWriter($Dto, JsonWriter* writer, #dtoValue)
{
    $foreach $field : $Dto::members:
    {
        $if !$field.has_tag("json_skip"):
            var $FieldType = $field.type;
            $if $FieldType::kind == TypeKind.POINTER && $field.has_tag("json_raw"):
                String rawWireKeyText = @theWireKeyOfTheJsonMember($field);
                if (#dtoValue.$field != null)
                {
                    writer.writeRawJsonWithKeyToTheJsonObject(rawWireKeyText, *#dtoValue.$field);
                }
                else
                {
                    writer.writeNullToTheJsonObject(rawWireKeyText);
                }
            $else
                bool emitTheMemberFlag = true;
                $if $FieldType::kind == TypeKind.POINTER && $field.has_tag("json_omit_null"):
                    emitTheMemberFlag = #dtoValue.$field != null;
                $endif
                if (emitTheMemberFlag)
                {
                    String wireKeyText = @theWireKeyOfTheJsonMember($field);
                    bool minuteGrainFlag = false;
                    $if $field.has_tag("json_dt_format"):
                        minuteGrainFlag = $field.get_tag("json_dt_format") == "minutes";
                    $endif
                    writeTheDtoValueToTheJsonWriter{$field.type}(writer, wireKeyText, #dtoValue.$field, minuteGrainFlag);
                }
            $endif
        $endif
    }
    $endforeach
}

/* Writes one dto value through the writer doors under one key — the one
   dispatch of the marshal. A MACRO, not a generic fn: the compile-time type
   must expand at the call site for the walker's member types and the slice
   doors' element types to bind (a generic fn loses a macro's compile-time
   type in c3c 0.8.6). Inside an array the writer ignores keys, so the
   elements ride these same doors. A DateTime or TzDateTime rides the stamp
   door (the minute-grain flag only matters there and travels through the
   pointer and slice recursions); a member type outside the supported set
   stops the compile: never garbage bytes. */
fn void writeTheDtoValueToTheJsonWriter(JsonWriter* writer, String keyText, Value value, bool minuteGrainFlag) <Value>
{
    $switch Value::kind:
        $case CONSTDEF:
        $case TYPEDEF:
            $if Value == String:
                writer.writeTextToTheJsonObject(keyText, value);
            $else
                var $Inner = Value::inner;
                writeTheDtoValueToTheJsonWriter{$Inner}(writer, keyText, ($Inner)value, minuteGrainFlag);
            $endif
        $case SIGNED_INT:
        $case UNSIGNED_INT:
            writer.writeNumberToTheJsonObject(keyText, (long)value);
        $case FLOAT:
            /* The DOUBLE TEXT LAW door: the one f64-to-wire-text home,
               "null" included for non-finite, written verbatim as raw JSON
               so the price-grammar gate cannot mangle the stdlib spellings. */
            writer.writeRawJsonWithKeyToTheJsonObject(keyText, formatTheRealNumberAsResponseText((double)value));
        $case BOOL:
            writer.writeBooleanToTheJsonObject(keyText, value);
        $case STRUCT:
            $if Value::is_generic(List):
                $error "json_c3::marshal: a std container is not a dto member; marshal a plain slice";
            $endif
            $if Value == DateTime:
                writer.writeTheStampToTheJsonObject(keyText, (DateTime)value, minuteGrainFlag);
            $else
                $if Value == TzDateTime:
                    writer.writeTheTzStampToTheJsonObject(keyText, (TzDateTime)value, minuteGrainFlag);
                $else
                    writer.startTheJsonObjectWithKey(keyText);
                    @writeTheDtoMembersToTheJsonWriter(Value, writer, &value);
                    writer.endTheJsonObject();
                $endif
            $endif
        $case POINTER:
            if (!value)
            {
                writer.writeNullToTheJsonObject(keyText);
                return;
            }
            var $Inner = Value::inner;
            writeTheDtoValueToTheJsonWriter{$Inner}(writer, keyText, *value, minuteGrainFlag);
        $case SLICE:
            writer.startTheJsonArrayWithKey(keyText);
            foreach (elementValue : value)
            {
                writeTheDtoValueToTheJsonWriter{Value::inner}(writer, "", elementValue, minuteGrainFlag);
            }
            writer.endTheJsonArray();
        $default:
            $error "json_c3::marshal: the member type is not a serializable dto type";
    $endswitch
}

/* Unmarshals one JSON payload into a fresh dto: the strict reader parses the
   body (an object root, the depth law enforced) and the declared members bind
   by wire key — @json_name honored, unknown keys ignored, a type mismatch
   faulting JSON_FIELD_NOT_FOUND. The dto's strings, slices and pointer
   pointees live on the caller's pool, dying with the enclosing @pool. */
macro Dto? unmarshal(String payloadText) <Dto>
{
    Object*? parsedDocument = parseTheJsonDocument(payloadText);
    if (@catch(parsedDocument))
    {
        return JSON_BODY_REFUSED~;
    }
    Dto boundDto;
    @bindTheDtoMembersFromTheObject(Dto, parsedDocument!!, &boundDto)!;
    return boundDto;
}

/* Unmarshals one top-level JSON array into a fresh pool slice of the
   declared dto: the strict reader parses the body (any-root flavor, the
   depth law enforced), an array root binds every object element through the
   same walker a member value rides, and any other root — an object among
   them — or any non-object element refuses JSON_BODY_REFUSED. The slice,
   its strings and its pointees live on the caller's pool, dying with the
   enclosing @pool. */
macro Dto[]? unmarshal_slice(String payloadText) <Dto>
{
    Object*? parsedDocument = parseTheJsonTextOfAnyKind(payloadText);
    if (@catch(parsedDocument))
    {
        return JSON_BODY_REFUSED~;
    }
    Object* arrayDocument = parsedDocument!!;
    if (!arrayDocument.is_array())
    {
        return JSON_BODY_REFUSED~;
    }
    sz elementCount = arrayDocument.get_len();
    Dto[] boundElements = alloc::new_array(tmem, Dto, elementCount);
    for (sz elementIndex = 0; elementIndex < elementCount; elementIndex += 1)
    {
        Object* elementValue = arrayDocument.get_at(elementIndex);
        if (!elementValue.is_map())
        {
            return JSON_BODY_REFUSED~;
        }
        @bindTheDtoMembersFromTheObject(Dto, elementValue, &boundElements[elementIndex])!;
    }
    return boundElements;
}

/* Walks the declared members of one dto in declaration order and binds each
   one from the payload key with the same wire key; a @json_skip member is
   never read. A key the payload does not hold leaves its member untouched —
   only T* carries a nil spelling, and it stays null. */
macro void? @bindTheDtoMembersFromTheObject($Dto, Object* document, #dtoValue)
{
    $foreach $field : $Dto::members:
    {
        $if !$field.has_tag("json_skip"):
            String wireKeyText = @theWireKeyOfTheJsonMember($field);
            Object*? foundValue = findTheFieldInTheDocument(document, wireKeyText);
            if (!@catch(foundValue))
            {
                bindTheDtoValueIntoTheMemberSlot{$field.type}(foundValue!!, &#dtoValue.$field)!;
            }
        $endif
    }
    $endforeach
}

/* Binds one parsed JSON value into one member slot — the one dispatch of the
   unmarshal. A MACRO, not a generic fn: the compile-time type must expand at
   the call site for the walker's member types and the slice doors' element
   types to bind (a generic fn loses a macro's compile-time type in c3c
   0.8.6). Every kind mismatch faults JSON_FIELD_NOT_FOUND (the reader's
   wrong-kind fault); a member type outside the supported set stops the
   compile. */
fn void? bindTheDtoValueIntoTheMemberSlot(Object* fieldValue, Slot* slot) <Slot>
{
    $switch Slot::kind:
        $case CONSTDEF:
        $case TYPEDEF:
            $if Slot == String:
                if (!fieldValue.is_string())
                {
                    return JSON_FIELD_NOT_FOUND~;
                }
                /* The text is a view into the parsed DOM on the pool — it
                   dies with the caller's @pool, exactly like every getter
                   answer of the reader. */
                *slot = fieldValue.s;
            $else
                var $Inner = Slot::inner;
                bindTheDtoValueIntoTheMemberSlot{$Inner}(fieldValue, ($Inner*)slot)!;
            $endif
        $case SIGNED_INT:
            if (!fieldValue.is_int())
            {
                return JSON_FIELD_NOT_FOUND~;
            }
            *slot = (Slot)fieldValue.i;
        $case UNSIGNED_INT:
            /* The std DOM only ever stores int64-range whole numbers, so the
               sign check is the whole honesty of an unsigned member. */
            if (!fieldValue.is_int() || fieldValue.i < 0)
            {
                return JSON_FIELD_NOT_FOUND~;
            }
            *slot = (Slot)fieldValue.i;
        $case FLOAT:
            /* The reader's real-number law: a whole number reads as the same
               number — prices and coordinates carry whole numbers. */
            if (!fieldValue.is_float() && !fieldValue.is_int())
            {
                return JSON_FIELD_NOT_FOUND~;
            }
            *slot = (Slot)(fieldValue.is_float() ? fieldValue.f : (double)(long)fieldValue.i);
        $case BOOL:
            if (!fieldValue.is_bool())
            {
                return JSON_FIELD_NOT_FOUND~;
            }
            *slot = fieldValue.b;
        $case STRUCT:
            $if Slot::is_generic(List):
                $error "json_c3::unmarshal: a std container is not a dto member; bind a plain slice";
            $endif
            $if Slot == DateTime:
                /* The stamp arm: the payload text parses through the ported
                   conversor door into the epoch-microsecond Time — both
                   grains and the date-only shape read back the same way, and
                   anything else is the wrong-kind fault. */
                if (!fieldValue.is_string())
                {
                    return JSON_FIELD_NOT_FOUND~;
                }
                *slot = readTheDateTimeFromTheStampText(fieldValue.s)!;
            $else
                $if Slot == TzDateTime:
                    if (!fieldValue.is_string())
                    {
                        return JSON_FIELD_NOT_FOUND~;
                    }
                    *slot = readTheTzDateTimeFromTheStampText(fieldValue.s)!;
                $else
                    if (!fieldValue.is_map())
                    {
                        return JSON_FIELD_NOT_FOUND~;
                    }
                    @bindTheDtoMembersFromTheObject(Slot, fieldValue, slot)!;
                $endif
            $endif
        $case POINTER:
            /* The Option law: an explicit null — or the absent key, folded
               out by the walker above — leaves the pointer null; a present
               value allocates its pointee on the caller's pool. */
            if (fieldValue.is_null())
            {
                return;
            }
            var $Pointee = Slot::inner;
            $Pointee* pointeeSlot = alloc::new(tmem, $Pointee);
            bindTheDtoValueIntoTheMemberSlot{$Pointee}(fieldValue, pointeeSlot)!;
            *slot = pointeeSlot;
        $case SLICE:
            if (!fieldValue.is_array())
            {
                return JSON_FIELD_NOT_FOUND~;
            }
            var $Element = Slot::inner;
            sz elementCount = fieldValue.get_len();
            *slot = alloc::new_array(tmem, $Element, elementCount);
            for (sz elementIndex = 0; elementIndex < elementCount; elementIndex += 1)
            {
                bindTheDtoValueIntoTheMemberSlot{$Element}(fieldValue.get_at(elementIndex), &(*slot)[elementIndex])!;
            }
        $default:
            $error "json_c3::unmarshal: the member type is not a bindable dto type";
    $endswitch
}
