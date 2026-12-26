"""Authenticate and normalize one captured native-call receipt for Lean output.

No filesystem, network, learner, solver, or Lean action occurs here.
Only externally pinned raw byte strings and reviewed bindings are accepted.
"""
import hashlib
import json
import re
from render_core import need, nat, key as validate_key, render_normalized

ENCODER_SHA256 = "63c6e036fcb0242bc5f689f0632e91e45f73ed12070fb3223c76e1117f84c4df"
ENCODER_GIT_BLOB = "ac2819b6f6b8b66bfb1914e0a38f9c33a9947a76"
CHECKER_SHA256 = "2a979c57d94c2463bb9991a340207e2ad6ce2e4b30016b59396ca74a81fdd6a5"
INTERFACE_SHA256 = "e5fc52c9256e97dfca73910abf5ab0176aadee59f47cb148644b478a5d5029ed"
SUCCESS_CHECKS = {
    "live_source_binding_matches_supplied_review", "container_identity_preserved",
    "single_owner_thread", "original_cnf_prefix_unchanged",
    "actual_cnf_suffix_matches_all_emits", "entry_pool_rows_preserved",
    "getter_returns_match_final_snapshot", "all_calls_completed",
    "all_completed_gets_recorded", "all_completed_appends_recorded",
    "hooks_restored", "no_capture_errors",
}

def reject_number(_value):
    raise ValueError("JSON numeric tokens and nonfinite constants are forbidden")

def unique_object(pairs):
    result = {}
    for name, value in pairs:
        need(name not in result, "duplicate JSON object field")
        result[name] = value
    return result

def read_pinned(raw, expected, maximum, name):
    need(type(raw) is bytes, name + ": immutable bytes required")
    need(type(expected) is dict and set(expected) == {"sha256", "bytes"},
         name + ": external identity shape")
    nat(expected["bytes"], name + ": pinned byte count")
    need(type(expected["sha256"]) is str and
         re.fullmatch("[0-9a-f]{64}", expected["sha256"]) is not None,
         name + ": pinned SHA256")
    need(len(raw) == expected["bytes"] and len(raw) <= maximum,
         name + ": raw byte count or limit")
    need(hashlib.sha256(raw).hexdigest() == expected["sha256"], name + ": raw SHA256")
    value = json.loads(raw.decode("utf-8", "strict"), object_pairs_hook=unique_object,
                       parse_int=reject_number, parse_float=reject_number,
                       parse_constant=reject_number)
    need(type(value) is dict, name + ": top-level object required")
    return value

def decimal(value, maximum_digits, unsigned=False, positive=False):
    need(type(value) is str and len(value) <= maximum_digits + 1,
         "bounded decimal string required")
    pattern = "(?:0|[1-9][0-9]*)" if unsigned else "(?:0|-?[1-9][0-9]*)"
    need(re.fullmatch(pattern, value) is not None, "noncanonical decimal string")
    digits = value[1:] if value.startswith("-") else value
    need(len(digits) <= maximum_digits, "decimal digit limit")
    result = int(value)
    need(not positive or result > 0, "positive decimal required")
    return result

def exact_object(value, fields, name):
    need(type(value) is dict and set(value) == set(fields), name + ": exact fields")
    return value

def list_value(value, maximum, name):
    need(type(value) is list and len(value) <= maximum, name + ": array limit")
    return value

def raw_node(node, limits, depth=0):
    need(depth <= limits["max_raw_depth"], "raw-key depth limit")
    need(type(node) is dict and type(node.get("kind")) is str, "raw-key node")
    kind = node["kind"]
    if kind == "none":
        exact_object(node, {"kind"}, "none node")
        return None
    if kind == "integer":
        exact_object(node, {"kind", "decimal"}, "integer node")
        return decimal(node["decimal"], limits["max_integer_digits"])
    if kind == "string":
        exact_object(node, {"kind", "value"}, "string node")
        need(type(node["value"]) is str and
             len(node["value"].encode("utf-8")) <= limits["max_string_bytes"],
             "raw string limit")
        return node["value"]
    if kind == "tuple":
        exact_object(node, {"kind", "items"}, "tuple node")
        items = list_value(node["items"], limits["max_tuple_items"], "raw tuple")
        return tuple(raw_node(item, limits, depth + 1) for item in items)
    raise ValueError("unsupported raw-key node")

def words_array(value, limits, name):
    values = list_value(value, limits["max_word_letters"], name)
    return tuple(decimal(item, limits["max_integer_digits"], unsigned=True)
                 for item in values)

def optional_center(value, limits):
    return None if value is None else decimal(value, limits["max_integer_digits"], unsigned=True)

def pool_rows(value, limits, name):
    rows = list_value(value, limits["max_pool_rows"], name)
    result, mapping, identifiers = [], {}, set()
    for item in rows:
        exact_object(item, {"raw_key", "value"}, name + " row")
        k = raw_node(item["raw_key"], limits)
        need(type(k) is tuple, "IDPool row key must preserve its raw tuple")
        identifier = decimal(item["value"], limits["max_integer_digits"],
                             unsigned=True, positive=True)
        need(k not in mapping and identifier not in identifiers, "duplicate pool key or ID")
        mapping[k] = identifier
        identifiers.add(identifier)
        result.append((k, identifier))
    return tuple(result), mapping, identifiers

def cnf(value, limits, name):
    rows = list_value(value, limits["max_cnf_clauses"], name)
    result = []
    for row in rows:
        literals = list_value(row, limits["max_clause_literals"], name + " clause")
        values = tuple(decimal(item, limits["max_integer_digits"]) for item in literals)
        need(all(item != 0 for item in values), "zero CNF literal")
        result.append(values)
    return tuple(result)

TRANSPORT_FIELDS = {
    "max_capture_bytes", "max_pool_bytes", "max_raw_depth", "max_integer_digits",
    "max_string_bytes", "max_tuple_items", "max_pool_rows", "max_word_letters",
    "max_cnf_clauses", "max_clause_literals", "max_events", "max_cached_words",
    "max_cached_prefixes",
}
LIVE_BINDING_FIELDS = {
    "review_sha256", "source_origin", "python_implementation", "python_version",
    "method_code_sha256", "canon_code_sha256", "capture_limits_sha256",
    "import_authenticity_is_external",
}

def modeled_key(value, states, limits):
    need(type(value) is dict and type(value.get("tag")) is str, "modeled key")
    tag = value["tag"]
    number = lambda item: decimal(item, limits["max_integer_digits"], unsigned=True)
    if tag == "d":
        exact_object(value, {"tag", "source", "letter", "target"}, "d key")
        result = ("d", number(value["source"]), number(value["letter"]), number(value["target"]))
    elif tag == "s":
        exact_object(value, {"tag", "letters", "state"}, "s key")
        result = ("s", words_array(value["letters"], limits, "s letters"), number(value["state"]))
    elif tag == "e":
        exact_object(value, {"tag", "state", "slot"}, "e key")
        result = ("e", number(value["state"]), number(value["slot"]))
    elif tag == "accept":
        exact_object(value, {"tag", "letters", "ordinary_center"}, "accept key")
        result = ("accept", (words_array(value["letters"], limits, "accept letters"),
                             optional_center(value["ordinary_center"], limits)))
    else:
        raise ValueError("unknown modeled key tag")
    return validate_key(result, states, limits["max_word_letters"])

def live_binding(value, expected):
    exact_object(expected, LIVE_BINDING_FIELDS, "externally reviewed live binding")
    exact_object(value, LIVE_BINDING_FIELDS, "recorded live binding")
    need(value == expected, "live binding differs from external review")
    for field in ("review_sha256", "canon_code_sha256", "capture_limits_sha256"):
        need(type(value[field]) is str and re.fullmatch("[0-9a-f]{64}", value[field]) is not None,
             "live binding digest")
    for field in ("source_origin", "python_implementation", "python_version"):
        need(type(value[field]) is str and value[field] != "", "live binding text")
    hashes = value["method_code_sha256"]
    need(type(hashes) is dict and hashes, "reviewed method code hashes required")
    for method, digest in hashes.items():
        need(type(method) is str and type(digest) is str and
             re.fullmatch("[0-9a-f]{64}", digest) is not None, "method code digest")
    need(value["import_authenticity_is_external"] is True, "external import boundary")

def normalize_authenticated(raw_capture, raw_pool, expected_capture, expected_pool,
                            expected_live_binding, transport_limits):
    exact_object(transport_limits, TRANSPORT_FIELDS, "transport limits")
    for name, value in transport_limits.items():
        nat(value, name)
    limits = transport_limits
    record = read_pinned(raw_capture, expected_capture, limits["max_capture_bytes"], "capture")
    snapshots = read_pinned(raw_pool, expected_pool, limits["max_pool_bytes"], "pool snapshots")
    need(record.get("schema") == "p196-native-learner-lookup-capture-v1", "capture schema")
    need(record.get("status") == "CAPTURE_COMPLETE_UNCHECKED" and
         record.get("eligible_for_lean_check") is True, "complete eligible capture required")
    need(record.get("capture_errors") == [], "capture has errors")
    checks = record.get("checks")
    need(type(checks) is dict and SUCCESS_CHECKS <= set(checks) and
         all(value is True for value in checks.values()), "all capture checks must pass")
    need(record.get("checker_source_sha256") == CHECKER_SHA256, "checker source identity")
    need(record.get("certificate_interface_sha256") == INTERFACE_SHA256, "certificate interface identity")
    encoder = exact_object(record.get("encoder_source"), {"bytes", "sha256", "git_blob"}, "encoder source")
    need(decimal(encoder["bytes"], limits["max_integer_digits"], unsigned=True) == 11588 and
         encoder["sha256"] == ENCODER_SHA256 and encoder["git_blob"] == ENCODER_GIT_BLOB,
         "pinned complete encoder source")
    live_binding(record.get("live_source_binding"), expected_live_binding)
    recorded_limits = record.get("limits")
    need(type(recorded_limits) is dict and recorded_limits, "recorded capture limits")
    for name, value in recorded_limits.items():
        need(type(name) is str, "capture limit name")
        decimal(value, limits["max_integer_digits"], unsigned=True)
    limits_raw = (json.dumps(recorded_limits, ensure_ascii=True, allow_nan=False,
                            sort_keys=True, separators=(",", ":")) + "\n").encode("ascii")
    need(hashlib.sha256(limits_raw).hexdigest() == expected_live_binding["capture_limits_sha256"],
         "recorded limits differ from externally reviewed limits")

    binding = record.get("pool_snapshots")
    need(type(binding) is dict and binding.get("sha256") == expected_pool["sha256"] and
         decimal(binding.get("bytes"), limits["max_integer_digits"], unsigned=True) == expected_pool["bytes"],
         "capture/pool raw identity binding")
    need(snapshots.get("schema") == "p196-native-learner-pool-snapshots-v1" and
         snapshots.get("encoder_sha256") == ENCODER_SHA256 and
         snapshots.get("same_existing_pool_identity_preserved") is True and
         "allocator_correctness_proof" in snapshots and snapshots["allocator_correctness_proof"] is None,
         "pool scope or identity")
    _entry_rows, entry_pool, _entry_ids = pool_rows(snapshots.get("entry_rows"), limits, "entry pool")
    final_rows, final_pool, _final_ids = pool_rows(snapshots.get("final_rows"), limits, "final pool")
    need(all(k in final_pool and final_pool[k] == value for k, value in entry_pool.items()),
         "existing pool row changed or disappeared")

    invocation = record.get("invocation")
    required_invocation = {"method", "states", "request", "entry", "return_value",
                           "exception", "native_call_started", "native_call_completed"}
    need(type(invocation) is dict and required_invocation <= set(invocation),
         "complete invocation fields")
    need(invocation.get("native_call_started") is True and
         invocation.get("native_call_completed") is True and invocation.get("exception") is None,
         "incomplete invocation")
    method = invocation.get("method")
    need(type(method) is str and method in ("prefix", "acceptance"), "invocation method")
    states = decimal(invocation.get("states"), limits["max_integer_digits"], unsigned=True)
    request = invocation.get("request")
    required_request = {"raw_letters", "ordinary_center", "typed_reversed_letters", "terminal_slot"}
    need(type(request) is dict and required_request <= set(request), "complete request fields")
    request_letters = words_array(request.get("raw_letters"), limits, "request letters")
    need(all(item < 19 for item in request_letters), "request alphabet")
    request_center = optional_center(request.get("ordinary_center"), limits)
    need(request_center is None or request_center < 10, "ordinary center bound")
    need(method != "prefix" or request_center is None, "prefix terminal")
    reverse = words_array(request.get("typed_reversed_letters"), limits, "reversed request")
    need(reverse == tuple(reversed(request_letters)), "exactly one request reversal")
    slot = decimal(request.get("terminal_slot"), limits["max_integer_digits"], unsigned=True)
    need(slot == (0 if request_center is None else request_center + 1), "terminal slot conversion")
    entry = invocation.get("entry")
    need(type(entry) is dict, "entry snapshot")
    prefixes = tuple(words_array(item, limits, "cached prefix") for item in
                     list_value(entry.get("prefixes"), limits["max_cached_prefixes"], "prefix cache"))
    need(len(set(prefixes)) == len(prefixes), "duplicate prefix snapshot")
    words, word_values = [], {}
    for row in list_value(entry.get("words"), limits["max_cached_words"], "word cache"):
        exact_object(row, {"letters", "ordinary_center", "value"}, "word cache row")
        w = (words_array(row["letters"], limits, "word cache letters"),
             optional_center(row["ordinary_center"], limits))
        value = decimal(row["value"], limits["max_integer_digits"], unsigned=True, positive=True)
        need(w not in word_values, "duplicate word-cache key")
        word_values[w] = value
        words.append(w)

    entry_cnf = cnf(record.get("entry_cnf"), limits, "entry CNF")
    final_cnf = cnf(record.get("final_cnf"), limits, "final CNF")
    need(len(final_cnf) >= len(entry_cnf) and final_cnf[:len(entry_cnf)] == entry_cnf,
         "old CNF prefix changed")

    events, emit_rows, getter_keys, seen = [], [], [], set()
    for event in list_value(record.get("events"), limits["max_events"], "events"):
        need(type(event) is dict, "event object")
        if event.get("kind") == "get":
            exact_object(event, {"kind", "key", "value"}, "get event")
            k = modeled_key(event["key"], states, limits)
            value = decimal(event["value"], limits["max_integer_digits"], unsigned=True, positive=True)
            need(k in final_pool and final_pool[k] == value, "getter/final snapshot disagreement")
            if k not in seen:
                seen.add(k)
                getter_keys.append(k)
            events.append(("get", k, value))
        elif event.get("kind") == "emit":
            exact_object(event, {"kind", "clause"}, "emit event")
            row = tuple(decimal(item, limits["max_integer_digits"]) for item in
                        list_value(event["clause"], limits["max_clause_literals"], "emitted clause"))
            need(all(item != 0 for item in row), "zero emitted literal")
            events.append(("emit", row))
            emit_rows.append(row)
        else:
            raise ValueError("unknown event kind")
    need(tuple(emit_rows) == final_cnf[len(entry_cnf):], "complete ordered CNF suffix mismatch")

    projected_rows, projected_keys = [], []
    for row in list_value(record.get("modeled_pool_projection"), limits["max_pool_rows"], "projection"):
        exact_object(row, {"key", "value", "final_pool_row"}, "projection row")
        k = modeled_key(row["key"], states, limits)
        value = decimal(row["value"], limits["max_integer_digits"], unsigned=True, positive=True)
        index = decimal(row["final_pool_row"], limits["max_integer_digits"], unsigned=True)
        need(index < len(final_rows) and final_rows[index] == (k, value),
             "projection does not match exact final row")
        projected_keys.append(k)
        projected_rows.append((k, value))
    need(projected_keys == getter_keys, "projection must preserve first getter occurrence order")

    returned = invocation.get("return_value")
    if method == "prefix":
        need(returned is None, "prefix return must be None")
    else:
        returned = decimal(returned, limits["max_integer_digits"], unsigned=True, positive=True)
        w = (request_letters, request_center)
        if w in word_values:
            need(returned == word_values[w], "cache-hit return differs from entry cache")
        need(final_pool.get(("accept", w)) == returned, "acceptance return/final pool mismatch")

    return {
        "method": method, "states": states, "request_letters": request_letters,
        "request_center": request_center, "cached_prefixes": prefixes,
        "cached_words": tuple(words), "events": tuple(events),
        "pool_rows": tuple(projected_rows),
        "capture_sha256": expected_capture["sha256"], "capture_bytes": expected_capture["bytes"],
    }

def render_authenticated(raw_capture, raw_pool, expected_capture, expected_pool,
                         expected_live_binding, transport_limits, lean_limits):
    normalized = normalize_authenticated(raw_capture, raw_pool, expected_capture, expected_pool,
                                         expected_live_binding, transport_limits)
    return render_normalized(normalized, lean_limits)
