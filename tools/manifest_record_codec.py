"""Explicit lossless record encoding for the one physical migration manifest.

Every physical file and every decoded record keeps the existing 96 MiB bound.
The complete decoded document has an additional, explicit 2 GiB aggregate
bound. This is a representation only: all logical records and field values
are restored before any existing preservation or origin predicate runs.
Plain manifests keep their original reader behavior.
"""
from __future__ import annotations
import base64
import binascii
import gzip
import hashlib
import json
import catalog_source_payload as S

FIELD = "physical_manifest_encoding"
KEY = "$p196_gzip_record_v1"
COLLECTIONS = ("moves", "edits", "new_files")
PHYSICAL_LIMIT = 100663296
RECORD_LIMIT = 100663296
AGGREGATE_LIMIT = 2147483648
PROFILE = {
    "schema": "p196.physical-migration.record-gzip.v1",
    "record_key": KEY,
    "physical_byte_limit": PHYSICAL_LIMIT,
    "decoded_record_byte_limit": RECORD_LIMIT,
    "decoded_document_byte_limit": AGGREGATE_LIMIT,
    "encoding": "base64-rfc4648+deterministic-single-member-gzip",
}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def identity(raw):
    need(type(raw) is bytes, "Exact manifest-codec bytes")
    sha = hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0")
    sha.update(raw)
    return {"bytes": len(raw), "git_blob": sha.hexdigest(),
            "sha256": hashlib.sha256(raw).hexdigest()}


def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":"), allow_nan=False).encode("utf-8")


def unique_object(pairs):
    result = {}
    for name, value in pairs:
        need(name not in result, "Duplicate encoded-document JSON key")
        result[name] = value
    return result


def strict_json(raw):
    def invalid_constant(value):
        raise ValueError("Non-finite encoded-document JSON value: " + value)
    return json.loads(raw, object_pairs_hook=unique_object,
                      parse_constant=invalid_constant)


def selected_profile(value):
    need(type(value) is dict and canonical(value) == canonical(PROFILE),
         "Exact separately versioned record encoding profile")
    need(S.PHYSICAL_LIMIT == PHYSICAL_LIMIT and S.DECODED_LIMIT == AGGREGATE_LIMIT
         and S.HEADER == b"\x1f\x8b\x08\x00\x00\x00\x00\x00\x02\xff",
         "Literal existing bounded single-member gzip codec")
    return value


def marker_bytes():
    return (b',\n  "physical_manifest_encoding": '
            + json.dumps(PROFILE, ensure_ascii=False, separators=(",", ":"),
                         allow_nan=False).encode("utf-8"))


def has_marker(raw):
    return type(raw) is bytes and b'\n  "physical_manifest_encoding": ' in raw


def checked_marker(raw):
    need(type(raw) is bytes and 0 < len(raw) <= PHYSICAL_LIMIT,
         "Unchanged physical manifest file limit")
    suffix = marker_bytes() + b"\n}\n"
    need(raw.startswith(b"{\n") and raw.endswith(suffix)
         and raw.count(b'\n  "physical_manifest_encoding": ') == 1,
         "One exact final physical encoding marker")
    selected_profile(PROFILE)
    return len(raw) - len(suffix), marker_bytes()


def is_record(value):
    return type(value) is dict and KEY in value


def _decode_value(value):
    need(type(value) is dict and set(value) == {KEY}
         and type(value[KEY]) is str and value[KEY],
         "Exact one-key lossless record envelope")
    text = value[KEY]
    need(text.isascii() and len(text) <= PHYSICAL_LIMIT,
         "Bounded ASCII record base64")
    try:
        zipped = base64.b64decode(text, validate=True)
    except (ValueError, binascii.Error) as error:
        raise ValueError("Invalid strict record base64") from error
    need(base64.b64encode(zipped).decode("ascii") == text,
         "Canonical padded record base64")
    need(18 <= len(zipped) <= PHYSICAL_LIMIT and zipped[:10] == S.HEADER,
         "Exact deterministic single-member record gzip")
    size = int.from_bytes(zipped[-4:], "little")
    need(0 < size <= RECORD_LIMIT, "Unchanged decoded record object limit")
    chunks, total = [], 0
    for chunk in S.decoded_chunks(zipped):
        need(type(chunk) is bytes, "Exact decoded record chunk")
        total += len(chunk)
        need(total <= size and total <= RECORD_LIMIT,
             "Every record chunk stays within its declared and fixed object bound")
        chunks.append(chunk)
    need(total == size, "Complete record gzip byte inverse")
    raw = b"".join(chunks)
    raw.decode("utf-8", errors="strict")
    row = strict_json(raw)
    need(type(row) is dict and bool(row) and KEY not in row,
         "Decoded logical record, with no nested transport envelope")
    return raw, row


def decode_record(raw):
    need(type(raw) is bytes and 0 < len(raw) <= PHYSICAL_LIMIT,
         "Bounded complete encoded physical record")
    value = strict_json(raw)
    original, row = _decode_value(value)
    expected = (b"    {\n      " + json.dumps(KEY).encode("ascii") + b":"
                + json.dumps(value[KEY]).encode("ascii") + b"\n    }")
    need(raw == expected, "Canonical physical record envelope")
    return original, row


def pack_record(raw):
    need(type(raw) is bytes and 0 < len(raw) <= RECORD_LIMIT,
         "Complete bounded original record bytes")
    row = strict_json(raw)
    need(type(row) is dict and bool(row) and KEY not in row,
         "Logical record cannot already be an encoding envelope")
    zipped = gzip.compress(raw, compresslevel=9, mtime=0)
    zipped = zipped[:9] + b"\xff" + zipped[10:]
    value = base64.b64encode(zipped).decode("ascii")
    result = (b"    {\n      " + json.dumps(KEY).encode("ascii") + b":"
              + json.dumps(value).encode("ascii") + b"\n    }")
    need(len(result) <= PHYSICAL_LIMIT, "Unchanged physical record file limit")
    recovered, parsed = decode_record(result)
    need(recovered == raw and canonical(parsed) == canonical(row),
         "Every original record byte and parsed value retained")
    return result


def exact_preimage(raw, row, render_legacy, render_compact):
    try:
        original, decoded = decode_record(raw)
    except (ValueError, TypeError, UnicodeError):
        return False
    return (canonical(decoded) == canonical(row)
            and original in (render_legacy(row), render_compact(row)))


def render_like(before, row, render):
    """A semantic update uses the existing literal writer, never a gzip size loop.

    An unchanged encoded row retains every original byte. When its logical
    contents change, the full forward/inverse proof retains its old envelope;
    the after-row is the ordinary existing rendering of the new contents.
    This keeps the existing three-step catalog CSV/map size solver unchanged.
    """
    value = strict_json(before)
    if is_record(value):
        decode_record(before)
    after = render(row)
    need(type(after) is bytes and 0 < len(after) <= RECORD_LIMIT
         and canonical(strict_json(after)) == canonical(row)
         and KEY not in row, "Complete current semantic row rendering")
    return after


def events(raw, legacy_events):
    """Keep physical offsets while restoring every logical row for old checks."""
    checked_marker(raw)
    decoded_size = len(raw) - len(marker_bytes())
    encoded_rows = marker_count = 0
    for event in legacy_events(raw, loads=strict_json):
        if event[:2] == ("value", FIELD):
            selected_profile(event[2])
            marker_count += 1
            continue
        if event[0] == "row":
            physical = raw[event[4]:event[5]]
            parsed = strict_json(physical)
            if is_record(parsed):
                original, row = decode_record(physical)
                decoded_size += len(original) - len(physical)
                need(0 < decoded_size <= AGGREGATE_LIMIT,
                     "Complete decoded document aggregate bound")
                encoded_rows += 1
                yield event[:3] + (row,) + event[4:]
                continue
        yield event
    need(marker_count == 1 and encoded_rows > 0,
         "Explicit marker and nonempty exact encoded-record domain")
    need(0 < decoded_size <= AGGREGATE_LIMIT,
         "Complete logical map remains in existing aggregate evidence envelope")


def retirement_splice(raw, replaced, legacy_events):
    """Retire only an empty encoding domain, as an explicit exact byte splice."""
    start, marker = checked_marker(raw)
    need(type(replaced) is set
         and all(type(key) is tuple and len(key) == 2 and key[0] in COLLECTIONS
                 and type(key[1]) is int and key[1] >= 0 for key in replaced),
         "Exact complete semantic replacement domain")
    observed, remaining = set(), 0
    for event in events(raw, legacy_events):
        if event[0] != "row":
            continue
        key = event[1], event[2]
        observed.add(key)
        physical = raw[event[4]:event[5]]
        if is_record(strict_json(physical)) and key not in replaced:
            remaining += 1
    need(replaced <= observed, "No unobserved encoding-retirement replacement")
    if remaining:
        return None
    return {"offset": start, "before": marker, "after": b"",
            "collection": FIELD, "operation": "retire-encoding-profile"}


def logical_document(document):
    """Normalize only the explicit new representation; legacy objects pass through."""
    if type(document) is not dict or FIELD not in document:
        return document
    selected_profile(document[FIELD])
    physical_size = len(canonical(document))
    need(0 < physical_size <= PHYSICAL_LIMIT,
         "Bounded parsed physical manifest representation")
    result = dict(document)
    del result[FIELD]
    aggregate = physical_size
    encoded_rows = 0
    for collection in COLLECTIONS:
        rows = document.get(collection)
        need(type(rows) is list, "Every original logical record collection retained")
        decoded = []
        for row in rows:
            need(type(row) is dict, "Typed complete logical record")
            if is_record(row):
                original, value = _decode_value(row)
                aggregate += len(original) - len(canonical(row))
                need(0 < aggregate <= AGGREGATE_LIMIT,
                     "Bounded complete parsed record aggregate")
                decoded.append(value)
                encoded_rows += 1
            else:
                decoded.append(row)
        result[collection] = decoded
    need(encoded_rows > 0, "No empty or implicit record encoding marker")
    return result


def read_document(raw):
    if not has_marker(raw):
        document = json.loads(raw)
        if type(document) is dict and FIELD in document:
            raise ValueError("Noncanonical physical encoding marker")
        if type(document) is dict:
            for collection in COLLECTIONS:
                rows = document.get(collection, [])
                if type(rows) is list:
                    need(not any(is_record(row) for row in rows),
                         "Encoded record requires its explicit physical marker")
        return document
    checked_marker(raw)
    # Use the same complete streaming grammar as the preservation map. Its
    # physical offsets account for actual whitespace, not a canonical estimate.
    import maintenance_preservation_map as B
    result = {}
    active = None
    for event in events(raw, B._legacy_events):
        if event[0] == "value":
            result[event[1]] = event[2]
        elif event[0] == "start":
            need(active is None and event[1] not in result,
                 "One complete logical record collection")
            active = event[1]
            result[active] = []
        elif event[0] == "row":
            need(active == event[1] and event[2] == len(result[active]),
                 "Complete logical record order")
            result[active].append(event[3])
        elif event[0] == "end":
            need(active == event[1] and len(result[active]) == event[2],
                 "Complete logical collection length")
            active = None
        else:
            raise ValueError("Unknown complete-map event")
    need(active is None and all(type(result.get(k)) is list for k in COLLECTIONS),
         "All complete logical record collections retained")
    return result


def restore_logical_bytes(raw, legacy_events):
    """Recover the exact pre-encoding byte artifact, without writing a large file."""
    start, marker = checked_marker(raw)
    pieces = []
    cursor = 0
    count = 0
    logical_size = len(raw) - len(marker)
    for event in legacy_events(raw, loads=strict_json):
        if event[0] != "row" or not is_record(event[3]):
            continue
        original, _ = decode_record(raw[event[4]:event[5]])
        logical_size += len(original) - (event[5] - event[4])
        need(0 < logical_size <= AGGREGATE_LIMIT, "Exact byte inverse aggregate bound")
        pieces.extend((raw[cursor:event[4]], original))
        cursor = event[5]
        count += 1
    need(count > 0 and start >= cursor and raw[start:start + len(marker)] == marker,
         "Complete ordered record and marker byte inverse")
    pieces.extend((raw[cursor:start], raw[start + len(marker):]))
    result = b"".join(pieces)
    need(len(result) == logical_size and len(result) <= AGGREGATE_LIMIT,
         "Whole recovered logical byte artifact")
    return result
