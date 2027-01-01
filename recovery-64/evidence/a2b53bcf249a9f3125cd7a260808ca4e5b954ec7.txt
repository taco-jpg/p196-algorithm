"""Exact frozen manifest schemas for the fixed d249-to-cb552 intake.

Read-only historical byte/schema validation. This module neither executes sources
nor restores objects, fetches evidence, accepts theorems or grants current authority.
The existing Native43 inspector is independent and unchanged.
"""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat

DATA_FILE = "fixed_original_manifest_bindings.json"
DATA_PIN = {"bytes":332528,"sha256":"b7981eae3547efbd915e8d2bd8e362a1e9caf94f62077fe3aba911a15d1802a6","git_blob":"668fd69c1bce5c475fdb5017c77014af8919a9ad"}
MAX_BODY = 1048576
PIN_KEYS = ("git_blob", "blob", "git_blob_sha1", "git_blob_sha1_computed")
STATUS_KEY = re.compile(r"(?:^|_)(?:status|disposition|outcome|invocations|executed|unentered|rejections|full_passes|unknown|native_entries|source_entries|source_entries_at_preparation|official_object_checker|proof_promotion|native_acceptance)(?:_|$)")


def need(ok, message):
    if not ok:
        raise ValueError(message)


def identity(raw):
    return {"git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}


def digest(value, width):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{" + str(width) + "}", value) is not None


def content_pin(value):
    need(isinstance(value, dict), "Malformed identity record")
    ids = [value[key] for key in PIN_KEYS if isinstance(value.get(key), str)]
    need(type(value.get("bytes")) is int and value["bytes"] >= 0
         and digest(value.get("sha256"), 64) and ids
         and all(digest(item, 40) for item in ids) and len(set(ids)) == 1,
         "Malformed or contradictory complete content identity")
    return {"git_blob": ids[0], "bytes": value["bytes"], "sha256": value["sha256"]}


def safe_path(value):
    return (isinstance(value, str) and bool(value) and "\0" not in value and "\\" not in value
            and not PurePosixPath(value).is_absolute() and str(PurePosixPath(value)) == value
            and value != "." and ".." not in PurePosixPath(value).parts)


def module(value):
    return isinstance(value, str) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)+", value) is not None


def strings(value):
    return isinstance(value, list) and all(isinstance(x, str) and x and "\0" not in x for x in value)


def read_regular(root, name, maximum):
    need(safe_path(name), "Unsafe local manifest path")
    base = Path(root).resolve()
    path = base
    for component in PurePosixPath(name).parts:
        path /= component
        need(not path.is_symlink(), "Symbolic link in manifest path")
    need(path.is_file() and path.resolve().is_relative_to(base), "Missing or escaped manifest")
    before = path.stat()
    need(stat.S_ISREG(before.st_mode) and 0 <= before.st_size <= maximum, "Manifest size/type bound")
    with path.open("rb") as stream:
        opened = os.fstat(stream.fileno())
        need((opened.st_dev, opened.st_ino) == (before.st_dev, before.st_ino), "Manifest changed before read")
        raw = stream.read(maximum + 1)
        after_open = os.fstat(stream.fileno())
    after = path.stat()
    fields = ("st_dev", "st_ino", "st_size", "st_mode", "st_mtime_ns", "st_ctime_ns")
    need(len(raw) == before.st_size <= maximum
         and all(getattr(before, key) == getattr(after_open, key) == getattr(after, key) for key in fields),
         "Manifest changed during complete read")
    return raw


_BINDINGS = None


def bindings():
    global _BINDINGS
    if _BINDINGS is None:
        raw = read_regular(Path(__file__).resolve().parent, DATA_FILE, MAX_BODY)
        need(identity(raw) == DATA_PIN, "Exact schema binding table changed")
        value = json.loads(raw)
        need(isinstance(value, dict) and len(value) == 18, "Exact eighteen-body binding domain")
        roles = []
        for blob, row in value.items():
            need(content_pin(row["identity"])["git_blob"] == blob
                 and safe_path(row["canonical_path"])
                 and isinstance(row["original_roles"], list) and row["original_roles"],
                 "Malformed finite original binding")
            need(len(row["original_roles"]) == len(set(row["original_roles"]))
                 and all(safe_path(path) for path in row["original_roles"]), "Unsafe or duplicate original roles")
            roles.extend(row["original_roles"])
        need(len(roles) == len(set(roles)) == 27, "Exact twenty-seven original roles")
        _BINDINGS = value
    return _BINDINGS


def nested_pin_count(value):
    count = 0
    nodes = 0
    def walk(item, depth):
        nonlocal count, nodes
        nodes += 1
        need(depth <= 64 and nodes <= 200000, "Finite metadata traversal exceeded")
        if isinstance(item, dict):
            if "bytes" in item and "sha256" in item and any(isinstance(item.get(k), str) for k in PIN_KEYS):
                content_pin(item)
                count += 1
            for child in item.values():
                if isinstance(child, (dict, list)):
                    walk(child, depth + 1)
        elif isinstance(item, list):
            for child in item:
                if isinstance(child, (dict, list)):
                    walk(child, depth + 1)
    walk(value, 0)
    return count


def status_fields(value):
    result = []
    def primitive(item):
        return item is None or type(item) in (str, int, float, bool)
    def walk(item, path):
        if isinstance(item, dict):
            iterator = item.items()
        elif isinstance(item, list):
            iterator = ((str(index), child) for index, child in enumerate(item))
        else:
            return
        for key, child in iterator:
            pointer = path + "/" + key.replace("~", "~0").replace("/", "~1")
            if ((STATUS_KEY.search(key) or "/outcomes/" in path)
                    and (primitive(child) or isinstance(child, list) and all(primitive(x) for x in child))):
                result.append({"pointer": pointer, "value": child})
            if isinstance(child, (dict, list)):
                walk(child, pointer)
    walk(value, "")
    return sorted(result, key=lambda row: row["pointer"])


def primary_sources(value):
    if isinstance(value, list):
        selected = [(row, "external-provider") for row in value]
    elif "_NATIVE_MANIFEST" in value["schema"]:
        selected = [(row, "planned-new-source") for row in value["build_order"]]
    elif "_FRESH_CACHE" in value["schema"]:
        selected = [(row, "copied-prior-object") for row in value["restored_rows"]]
        selected += [({"module": row["module"], "source": row["fresh"]["source"],
                      "status": row["fresh"]["origin"]}, "recorded-fresh-object")
                     for row in value["verified_new_guard_objects"]]
    elif value["schema"].startswith("FFBA_"):
        selection = value["source_selection"]
        selected = [(row, "planned-new-source") for row in
                    (selection if isinstance(selection, list) else selection["ordered"])]
    else:
        selected = []
    return [{"kind": kind, "module": row["module"], "source": content_pin(row["source"]),
             "relative_source": row.get("relative_source"),
             "ordered_audits": row.get("audits", row.get("ordered_public_audits", row.get("ordered_audits", []))),
             "recorded_status": row.get("status", row.get("scope"))}
            for row, kind in selected]


def verify_guard_control(value):
    selected = value["build_order"]
    need(isinstance(selected, list) and 1 <= len(selected) <= 6
         and [row["index"] for row in selected] == list(range(len(selected)))
         and [row["new_subject_index"] for row in selected] == list(range(len(selected)))
         and len({row["module"] for row in selected}) == len(selected), "Guard source order/domain")
    need(value["separate_official_object_checker"] is False and value["automatic_retry_allowed"] is False,
         "Guard compile/type/axiom scope must not gain official-object replay or retry")
    need(value["result_scope"] in {
        "ACTUAL_LEAN_SOURCE_COMPILATION_ORDERED_AXIOMS_AND_IMPORTED_TYPES",
        "ACTUAL_LEAN_SOURCE_COMPILATION_ORDERED_AXIOMS_AND_IMPORTED_TYPES_WITH_ONE_BOUNDED_COMPUTATIONAL_STDOUT"},
        "Guard historical result scope changed")
    need(value["limits"] == {"timeout_seconds": 1200, "address_space_bytes": 6442450944, "jobs": 1},
         "Original Guard limits changed")
    content_pin(value["selection"])
    content_pin(value["source_bundle"])
    for row in selected:
        need(module(row["module"]) and row["relative_source"] == row["module"].replace(".", "/") + ".lean"
             and row["role"] == "new_guard_source" and strings(row["imports"])
             and strings(row["audits"]) and strings(row["literal_ordered_audits"]),
             "Guard source/module/audit path mismatch")
        content_pin(row["source"])
        need(row["status"] in {"FRESH_NEW_SOURCE_UNCOMPILED", "FRESH_MEASURED_REPAIR_UNCOMPILED",
                              "UNCHANGED_EXPLICIT_UNINVOKED"}, "Guard planned source status changed")
        audit = row["public_type_audit"]
        need(module(audit["module"]) and audit["relative_source"] == audit["module"].replace(".", "/") + ".lean"
             and audit["audits"] == row["audits"] and type(row["public_type_count"]) is int
             and row["public_type_count"] == audit["public_type_count"] >= 0,
             "Guard imported-type scope/source correspondence")
        content_pin(audit["source"])
    counts = value["counts"]
    need(counts["new_guard_sources"] == counts["source_processes_max"] == len(selected)
         and counts["source_bytes"] == sum(row["source"]["bytes"] for row in selected)
         and counts["new_guard_ordered_axioms"] == sum(len(row["audits"]) for row in selected)
         and counts["new_public_types"] == sum(row["public_type_count"] for row in selected)
         and value["new_source_public_type_audits"] == [row["public_type_audit"] for row in selected],
         "Guard selected count/bytes/type/audit arithmetic")


def verify_guard_cache(value):
    generation = re.fullmatch(r"P196_ORIGINAL_GUARD(10|11|12|13)_FRESH_CACHE_V1", value["schema"])
    need(generation is not None, "Unknown frozen Guard cache generation")
    zero = ("dependency_compiler_invocations", "restored_provider_compiler_invocations",
            "historical_objects_copied", "historical_registry_or_ledger_writes",
            "prior_passed_type_audit_reexecutions", "quarantined_original_objects_copied",
            "quarantined_original_proof_recompilations")
    need(all(type(value[key]) is int and value[key] == 0 for key in zero) and value["rows"] == [],
         "Copied provider metadata cannot become new compiler/ledger/axiom work")
    restored = value["restored_rows"]
    need(len(restored) == value["copied_dependency_count"] == value["prior_ready_object_count"]
         and len({row["module"] for row in restored}) == len(restored), "Frozen cache provider partition")
    for row in restored:
        need(module(row["module"])
             and all(type(row[key]) is int and row[key] == 0
                     for key in ("provider_compiler_invocations", "source_compiler_invocations")),
             "Original restored-provider scope changed")
        content_pin(row["source"])
        content_pin(row["object"])
        if row["status"] == "RESTORED_EXACT_PRIOR_FRESH_OBJECT":
            need(content_pin(row["source"]) == content_pin(row["member_pins"]["source"])
                 and content_pin(row["object"]) == content_pin(row["member_pins"]["object"]),
                 "Restored source/object member identity mismatch")
            need(set(row["original_members"]) == set(row["member_pins"])
                 and all(safe_path(name) for name in row["original_members"].values())
                 and row["historical_original37_object_identity_claim"] is False,
                 "Original receipt member paths or old-object scope")
            for pin in row["member_pins"].values():
                content_pin(pin)
        elif row["status"] == "RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT":
            need(all(type(row[key]) is int and row[key] == 0
                     for key in ("historical_registry_or_ledger_writes", "imported_type_audit_invocations",
                                 "original_endpoint_requests"))
                 and type(row["original_source_run"]) is int and row["original_source_run"] > 0,
                 "Qualified copied receipt gained new execution or historical writes")
            for key in ("original_inventory", "original_receipt", "qualified_receipt", "imported_type_receipt"):
                content_pin(row[key])
            need("member_pins" not in row and "original_members" not in row,
                 "Qualified receipt shape mixed with unbound member receipts")
        else:
            raise ValueError("Unknown exact restored-provider status")
        run = row["original_run"]
        need(digest(run["head"], 40)
             and all(type(run[key]) is int and run[key] > 0 for key in ("attempt", "run_id", "job_id")),
             "Original provider run binding")
    fresh = value["verified_new_guard_objects"]
    need(isinstance(fresh, list) and len({row["module"] for row in fresh}) == len(fresh), "Fresh object record domain")
    for row in fresh:
        need(module(row["module"]) and row["fresh"]["origin"] == "ORIGINAL_GUARD" + generation[1] + "_SOURCE_BUILD"
             and type(row["fresh"]["index"]) is int and row["fresh"]["index"] >= 0, "Original fresh object origin")
        content_pin(row["fresh"]["source"])
        content_pin(row["fresh"]["object"])


def verify_ffba(value):
    need(value["repository"] == "taco-jpg/p196-algorithm"
         and value["native_source_entries_at_preparation"] == 0
         and value["host_calls_during_preparation"] == 0,
         "FFBA preparation must retain its zero-entry scope")
    need(value["status"] in {"ROOT_FROZEN_FOR_ONE_EXECUTION",
         "PREPARED_SOURCE_CONTROL_REVIEW_REQUIRED_NOT_EXECUTION_AUTHORIZATION",
         "SOURCE_ONLY_REVIEW_REQUIRED_NOT_AUTHORIZED_FOR_EXECUTION"}, "Unknown FFBA historical preparation status")
    need(value["limits"] == {"address_space_bytes": 8589934592, "per_process_seconds": 1200, "threads": 1}
         and value["allowed_axioms"] == ["propext", "Classical.choice", "Quot.sound"]
         and value["checker"] == {"commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f",
                                 "repository": "https://github.com/leanprover/lean4checker", "tag": "v4.19.0"},
         "FFBA original checker/axiom/resource selection")
    content_pin(value["source_catalog"])
    selected = value["source_selection"]
    if isinstance(selected, dict):
        need(value["schema"] == "FFBA_CARRY_RECURRENT_COLLAR_MANIFEST_V1"
             and selected["target_count"] == len(selected["ordered"]) == 2
             and selected["canonical_validation_modules"] == 0, "Recurrent-collar target scope")
        selected = selected["ordered"]
    else:
        need(value["schema"] == "FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1"
             and isinstance(selected, list) and len(selected) == 3
             and value["repository_api_mutations"] == 0, "Padded target/transport-only scope")
    need(len({row["module"] for row in selected}) == len(selected), "Duplicate FFBA selected source")
    for row in selected:
        need(module(row["module"]), "Invalid FFBA source module")
        content_pin(row["source"])
        need(strings(row.get("ordered_public_audits", row.get("ordered_audits"))), "FFBA ordered audit names")
        if "source_review" in row:
            need(row["source_review"]["status"] == "CLOSED_SOURCE_API_ONLY_NO_NATIVE_ENTRY",
                 "Source review was promoted to native acceptance")
        prior = row.get("predecessor")
        if prior:
            need(prior["disposition"] == "CONSUMED_COMPILE_OR_INLINE_AUDIT_REJECTED", "Prior rejection erased")
            for key in ("source", "receipt", "compile_stdout"):
                content_pin(prior[key])


def verify_provider_array(value):
    need(len(value) == 177 and len({row["module"] for row in value}) == 177, "Exact 177 historical provider rows")
    for row in value:
        need(module(row["module"]) and strings(row["imports"]), "Provider module/import descriptor")
        for role in ("source", "object"):
            expected = content_pin(row[role])
            locator = row["locators"][role]
            kind = locator["kind"]
            if kind == "public_git_utf8_source_blob":
                need(role == "source" and content_pin(locator["pin"]) == expected, "Public source locator mismatch")
            elif kind == "existing_archive_descriptor":
                raw = locator["complete_descriptor_text"].encode("utf-8")
                need(identity(raw) == content_pin(locator["descriptor_pin"]), "Complete archived descriptor identity")
                descriptor = json.loads(raw)
                need(descriptor["module"] == row["module"] and descriptor["kind"] == role
                     and content_pin(descriptor["observed_raw"]) == expected
                     and descriptor["new_proof_or_admission"] is False
                     and descriptor["raw_source_or_object_executed"] is False, "Archived descriptor scope/raw identity")
            elif kind == "existing_original_encoded_record":
                binding = locator["complete_binding"]
                need(content_pin(binding["raw"]) == expected and binding["raw_decodes_by_preparer"] == 0
                     and binding["encoding"] == "zlib+base64"
                     and safe_path(binding["destination"]) and safe_path(binding["original_path"]),
                     "Encoded-record original identity/scope")
                if "raw_seal_record" in binding:
                    seal = binding["raw_seal_record"]
                    need(content_pin(seal) == expected and seal["module"] == row["module"]
                         and seal["kind"] == role and seal["path"] == binding["original_path"]
                         and seal["state"] == "SEALED", "Original raw seal correspondence")
                    content_pin(binding["record_text"])
                    need(type(binding["encoded_data_characters"]) is int and binding["encoded_data_characters"] > 0
                         and digest(binding["compressed_base64_text_sha256"], 64)
                         and digest(binding["canonical_record_sha256"], 64), "Original encoded-text receipt")
                else:
                    compact = content_pin(binding["compact_record"])
                    encoded = content_pin(binding["encoded_data_identity"])
                    need(type(binding["encoded_characters"]) is int
                         and binding["encoded_characters"] == encoded["bytes"] > 0,
                         "Compact original encoded-text identity")
                    if "original_raw_manifest_member" in binding:
                        member = binding["original_raw_manifest_member"]
                        need(member["module"] == row["module"] and member["path"] == binding["original_path"]
                             and content_pin(member["raw"]) == expected
                             and content_pin(member["original_encoded_record"]) == compact,
                             "Original raw manifest member identity")
                        if "role" in member:
                            need("kind" not in member and member["role"] == role
                                 and member["prefix_key"] == "core11RootCompletePrefix"
                                 and member["encoded_chars"] == encoded["bytes"], "Original core11 member role")
                            content_pin(member["prefix"])
                        else:
                            need(member["kind"] == role and member["prefix_key"] == "core12OriginalCompletePrefix",
                                 "Original core12 member kind")
                            content_pin(member["original_prefix"])
                        content_pin(binding["raw_seal_result"])
                    else:
                        content_pin(binding["exact_original_record"])
                        if "exact_original_data_json_lexeme" in binding:
                            need(content_pin(binding["exact_original_data_json_lexeme"])["bytes"] == encoded["bytes"] + 2,
                                 "Original JSON encoded-data lexeme size")
                    if "complete_original_locator" in binding:
                        complete = binding["complete_original_locator"]
                        opaque = complete["opaque_record"]
                        need(complete["module"] == row["module"] and complete["kind"] == role
                             and complete["path"] == binding["original_path"]
                             and content_pin(complete["raw"]) == expected
                             and content_pin(opaque["original_raw_counterpart"]) == expected
                             and content_pin(opaque["record_lexeme"]) == content_pin(binding["exact_original_record"])
                             and content_pin(opaque["encoded_lexeme"]) == encoded
                             and opaque["decoded"] is False
                             and complete["decode_status"] == "NEVER_DECODED_BY_METADATA_REVIEWER",
                             "Original opaque locator remains metadata only")
            elif kind in {"existing_raw_base64_literal_parts", "existing_gzip_base64_literal_parts"}:
                need(role == "object", "Opaque object locator used for source")
                opaque = content_pin(locator["opaque"])
                offset = 0
                for part in locator["literal_parts"]:
                    pin = content_pin(part["pin"])
                    need(part["start"] == offset and part["end_exclusive"] - part["start"] == pin["bytes"],
                         "Opaque literal parts are not complete and contiguous")
                    offset = part["end_exclusive"]
                need(offset == opaque["bytes"], "Opaque literal byte partition")
            elif kind == "existing_exporter04_record_segments":
                binding = locator["complete_record_locator"]
                need(role == "object" and binding["module"] == row["module"]
                     and content_pin(binding["raw"]) == expected and safe_path(binding["path"]),
                     "Exporter record original source/object binding")
                size = 0
                for segment in binding["segments"]:
                    pin = content_pin(segment["part"])
                    start, end = segment["part_start"], segment["part_end_exclusive"]
                    need(type(start) is int and type(end) is int and 0 <= start < end <= pin["bytes"]
                         and end - start == segment["packet_end_exclusive"] - segment["packet_start"],
                         "Exporter bounded segment range")
                    size += end - start
                need(size == content_pin(binding["record_text"])["bytes"], "Complete exporter record partition")
            else:
                raise ValueError("Unknown pinned provider locator kind")


def verify_diagnostic_transport(value):
    need(value["native_outcome"] == value["verified"]["native_outcome"] == "NOT_INTERPRETED"
         and value["row_fields"] == ["original_path", "bytes", "sha256", "git_blob", "classification_from_original_capture"],
         "Diagnostic transport must not interpret native outcomes")
    rows = value["rows"]
    need(len(rows) == len({row[0] for row in rows}) == value["verified"]["original_file_count"] == 99,
         "Exact original diagnostic member census")
    for row in rows:
        need(len(row) == 5 and safe_path(row[0]) and isinstance(row[4], str), "Diagnostic original member role")
        content_pin({"git_blob": row[3], "bytes": row[1], "sha256": row[2]})
    seen = set()
    for selected in value["selected"]:
        number = selected["row"]
        need(type(number) is int and 0 <= number < len(rows) and number not in seen, "Duplicate diagnostic selector")
        seen.add(number)
        original = content_pin(selected["original"])
        row = rows[number]
        need(original == {"git_blob": row[3], "bytes": row[1], "sha256": row[2]}
             and type(selected["complete"]) is bool and safe_path(selected["full_local_path"]),
             "Diagnostic selected original binding")
        previous = 0
        for fragment in selected["fragments"]:
            pin = content_pin(fragment)
            offset = fragment["offset"]
            need(safe_path(fragment["path"]) and type(offset) is int and previous <= offset
                 and offset + pin["bytes"] <= original["bytes"], "Diagnostic fragment range")
            previous = offset + pin["bytes"]
        if selected["complete"]:
            need(len(selected["fragments"]) == 1 and selected["fragments"][0]["offset"] == 0
                 and content_pin(selected["fragments"][0]) == original, "Partial diagnostic promoted to complete")


def verify_published_transport(value):
    need(value["status"] == "ORIGINAL_BYTES_VERIFIED_BEFORE_PUBLICATION"
         and value["repository"] == "taco-jpg/p196-algorithm"
         and module(value["target_module"]) and digest(value["target_source"], 40), "Published transport scope")
    inventories = []
    for key in ("original_inventory", "wrapper_inventory"):
        items = value[key]
        need(len(items) == len({row["name"] for row in items}), "Duplicate transport inventory member")
        for row in items:
            need(safe_path(row["name"]) and type(row["is_directory"]) is bool, "Transport member type/path")
            content_pin(row)
        inventories.append({row["name"]: row for row in items})
    original, wrapper = inventories
    selected = value["selected"]
    need(len(selected) == len({row["role"] for row in selected}) == 14, "Exact fourteen original publication roles")
    roles = {}
    for row in selected:
        pin = content_pin(row["original"])
        need(row["original_member"] in original and row["wrapper_member"] in wrapper
             and pin == content_pin(original[row["original_member"]])
             and pin == content_pin(wrapper[row["wrapper_member"]]), "Published original/wrapper member identity")
        roles[row["role"]] = pin
    for row in value["identical_payload_aliases"]:
        need(row["role"] in roles and row["same_post_as"] in roles
             and content_pin(row["original"]) == roles[row["role"]] == roles[row["same_post_as"]],
             "Identical original payload alias differs")
    need(value["write_policy"]["other_git_writes"] == 0
         and value["write_policy"]["automatic_retry"] is False, "Original creation-only transport policy")


def verify_metadata(value, binding):
    actual_schema = "exact-historical-177-provider-array" if isinstance(value, list) else value.get("schema")
    need(actual_schema == binding["schema"], "Exact historical schema differs")
    need((None if isinstance(value, list) else value.get("status", value.get("result_scope"))) == binding["recorded_status"],
         "Original manifest status changed")
    if isinstance(value, list):
        verify_provider_array(value)
    elif re.fullmatch(r"P196_ORIGINAL_GUARD(?:10|11|12|13)_NATIVE_MANIFEST_V1", actual_schema):
        verify_guard_control(value)
    elif re.fullmatch(r"P196_ORIGINAL_GUARD(?:10|11|12|13)_FRESH_CACHE_V1", actual_schema):
        verify_guard_cache(value)
    elif actual_schema.startswith("FFBA_"):
        verify_ffba(value)
    elif actual_schema == "P196_ROOT972_HOSTED646137_BOUNDED_DIAGNOSTIC_MEMBERS_V1":
        verify_diagnostic_transport(value)
    elif actual_schema == "P196_ROOT972_HOSTED646137_ORIGINAL_BLOB_MANIFEST_V1":
        verify_published_transport(value)
    else:
        raise ValueError("No finite historical schema implementation")
    pins = nested_pin_count(value)
    sources = primary_sources(value)
    statuses = status_fields(value)
    need(sources == binding["primary_source_rows"], "Exact original source/status/audit selection changed")
    need(statuses == binding["status_fields"], "Original failed/unentered/unchecked/receipt scope changed")
    return {"source_identity_rows": sources, "recorded_status_fields": statuses,
            "complete_nested_identity_fields": pins,
            "official_object_checker_executed_here": False,
            "separate_official_object_checker_claimed_by_guard": False
                if actual_schema.startswith("P196_ORIGINAL_GUARD") else None}


def inspect(name, value, rows, *, root, validator_role=None):
    """Return None only for unrelated roles/schemas; exact selected roles fail closed."""
    table = bindings()
    original_role = validator_role or name
    candidates = [row for row in table.values() if original_role in row["original_roles"]]
    known_schema = isinstance(value, dict) and value.get("schema") in {
        row["schema"] for row in table.values()}
    if not candidates and not known_schema:
        return None
    scope = "exact frozen original manifest bytes and typed metadata; no current native verification"
    try:
        need(candidates, "Known historical schema has no exact original validator-path binding")
        raw = read_regular(root, name, MAX_BODY)
        observed = identity(raw)
        selected = [row for row in candidates if row["identity"] == observed]
        need(len(selected) == 1, "Exact historical manifest bytes/path differ")
        binding = selected[0]
        need(json.loads(raw) == value, "Parsed historical manifest differs from complete bytes")
        metadata = verify_metadata(value, binding)
        rows.append({"manifest": name, "declared_path": original_role, "resolved_path": name,
                     "role": "fixed-original-manifest-byte-custody", "status": "verified",
                     "expected_sha256": observed["sha256"], "actual_sha256": observed["sha256"],
                     "expected_git_blob_sha1": observed["git_blob"], "actual_git_blob_sha1": observed["git_blob"],
                     "expected_bytes": observed["bytes"], "bytes": observed["bytes"],
                     "current_compilation_claimed": False, "native_acceptance": False})
        return {"path": name, "original_validator_path": original_role, "schema": scope, "status": "inspected",
                "original_schema": binding["schema"], "original_manifest_identity": observed,
                "recorded_manifest_status": binding["recorded_status"], **metadata,
                "external_payloads_rehashed": False, "source_or_object_execution": False,
                "runtime_authority_granted": False, "canonical_module_verified": False,
                "native_invocations": 0, "proof_promotion": False,
                "note": "The complete frozen manifest and its explicit original role are bound. Embedded source, object, receipt and checker identities remain historical metadata; external payloads are not fetched or executed. Original failed, unentered, source-only and partial compile/type/axiom qualifications remain literal. Existing canonical Lean and preservation gates still apply."}
    except (OSError, ValueError, TypeError, KeyError, IndexError, AttributeError) as error:
        return {"path": name, "original_validator_path": original_role, "schema": scope,
                "status": "needs-schema-review", "errors": [str(error)],
                "native_invocations": 0, "proof_promotion": False}
