"""Exact historical manifest schemas for the fixed cb552-to-04b99 intake.

This read-only adapter validates frozen JSON, its original role and typed metadata.
It never executes sources, restores objects, requests artifacts or grants authority.
Earlier Native43 and fixed-original inspectors, bindings and tests remain unchanged.
"""
import json
from pathlib import Path
import re

import audit_fixed_original_manifests as B

DATA_FILE = "fixed_interval_manifest_bindings.json"
DATA_PIN = {"git_blob":"0d97cc9270215aa8efcfd83b138e88d9f25c1ae6","bytes":540582,"sha256":"1f52492e872a759e95aa731ea969a18741bf3a604a25e5bcb09e327f06f80273"}
MAX_BODY = 1270677
MAX_TABLE = 540582
GUARD_LIMITS = {"timeout_seconds": 1200, "address_space_bytes": 6442450944, "jobs": 1}
SAME_OBJECT = "P196.OriginalArithmeticGuard.SaturatedCanonicalReturn"
INVERSE_SCHEMAS = {
    "P196_ORIGINAL_GUARD15_WHOLE_DATA_INVERSE_V1",
    "P196_WHOLE_JSON_INVERSE_V1",
    "P196_ORIGINAL_GUARD17_DATA_WHOLE_INVERSE_V1",
}
PARTIAL_ANCHOR_SCHEMAS = {
    "P196_ROOT972_HOSTED9187DE_ORIGINAL_BLOB_MANIFEST_V1",
    "P196_ROOT972_HOSTED45BBB6_ORIGINAL_BLOB_MANIFEST_V1",
}
_BINDINGS = None


def integer(value, minimum=0):
    return type(value) is int and value >= minimum


def zero_fields(value, names, message):
    B.need(all(type(value[name]) is int and value[name] == 0 for name in names), message)


def exact_run(value):
    B.need(isinstance(value, dict) and B.digest(value["head"], 40)
           and all(integer(value[key], 1) for key in ("attempt", "run_id", "job_id")),
           "Original run/attempt/job/head binding")


def bindings():
    global _BINDINGS
    if _BINDINGS is None:
        raw = B.read_regular(Path(__file__).resolve().parent, DATA_FILE, MAX_TABLE)
        B.need(B.identity(raw) == DATA_PIN, "Exact interval binding table changed")
        table = json.loads(raw)
        B.need(isinstance(table, dict) and len(table) == 22, "Exact twenty-two body domain")
        roles = []
        for blob, row in table.items():
            pin = B.content_pin(row["identity"])
            B.need(pin["git_blob"] == blob and 0 < pin["bytes"] <= MAX_BODY
                   and B.safe_path(row["canonical_path"]), "Bound body/path/inspection size")
            selected = row["original_roles"]
            B.need(isinstance(selected, list) and selected and len(selected) == len(set(selected))
                   and all(B.safe_path(path) for path in selected), "Original manifest role domain")
            B.need(isinstance(row["schema"], str) and isinstance(row["top_level_keys"], list)
                   and row["top_level_keys"] == sorted(set(row["top_level_keys"])),
                   "Bound schema/key domain")
            roles.extend(selected)
        old_roles = {role for row in B.bindings().values() for role in row["original_roles"]}
        B.need(len(roles) == len(set(roles)) == 31 and not old_roles.intersection(roles),
               "Thirty-one new roles must not replace an earlier inspector role")
        _BINDINGS = table
    return _BINDINGS


def inverse_pair(value):
    schema = value["schema"]
    if schema == "P196_ORIGINAL_GUARD15_WHOLE_DATA_INVERSE_V1":
        return value["before"], value["after"], value["before_pin"], value["after_pin"]
    if schema == "P196_WHOLE_JSON_INVERSE_V1":
        return value["before_text"], value["after_text"], value["before"], value["after"]
    if schema == "P196_ORIGINAL_GUARD17_DATA_WHOLE_INVERSE_V1":
        return value["before_utf8"], value["after_utf8"], value["before"], value["after"]
    raise ValueError("Unknown exact whole inverse schema")


def primary_sources(value):
    schema = value["schema"]
    if schema in INVERSE_SCHEMAS:
        before, after, _, _ = inverse_pair(value)
        return [dict(row, kind="inverse-before/" + row["kind"])
                for row in primary_sources(json.loads(before))] + [
                    dict(row, kind="inverse-after/" + row["kind"])
                    for row in primary_sources(json.loads(after))]
    if schema.endswith("_ORIGINAL_BLOB_MANIFEST_V1"):
        links = value["original_links"]
        rows = [({"module": value["target_module"], "source": links["source_audits"]["source"],
                  "status": links["original_report_status"]}, "original-publication-target")]
        rows += [(row, "recorded-original-provider") for row in links["providers"]]
        return [{"kind": kind, "module": row["module"], "source": B.content_pin(row["source"]),
                 "relative_source": row.get("relative_source"),
                 "ordered_audits": row.get("audits", row.get("ordered_public_audits", row.get("ordered_audits", []))),
                 "recorded_status": row.get("status", row.get("scope"))}
                for row, kind in rows]
    return B.primary_sources(value)


def nested_identities(value):
    complete = 0
    incomplete = []
    nodes = 0
    def walk(item, depth, pointer):
        nonlocal complete, nodes
        nodes += 1
        B.need(depth <= 64 and nodes <= 200000, "Finite interval metadata traversal")
        if isinstance(item, dict):
            if "bytes" in item and "sha256" in item and any(
                    isinstance(item.get(key), str) for key in B.PIN_KEYS):
                if (pointer == "/original_links/object_sha256_authority/known_anchor"
                        and value["schema"] in PARTIAL_ANCHOR_SCHEMAS):
                    recovered = B.content_pin(value["original_links"]["object_sha256_authority"]["recovered"])
                    B.need(set(item) == {"git_blob", "bytes", "sha256"}
                           and item["sha256"] is None and integer(item["bytes"])
                           and item["git_blob"] == recovered["git_blob"] and item["bytes"] == recovered["bytes"],
                           "Exact incomplete prior anchor must stay incomplete")
                    incomplete.append({"pointer": pointer, "identity": item})
                else:
                    B.content_pin(item)
                    complete += 1
            children = item.items()
        elif isinstance(item, list):
            children = ((str(index), child) for index, child in enumerate(item))
        else:
            return
        for key, child in children:
            if isinstance(child, (dict, list)):
                walk(child, depth + 1, pointer + "/" + key.replace("~", "~0").replace("/", "~1"))
    walk(value, 0, "")
    return complete, incomplete


def audit_descriptor(value):
    B.need(B.module(value["module"])
           and value["relative_source"] == value["module"].replace(".", "/") + ".lean"
           and B.strings(value["audits"]) and integer(value["public_type_count"]),
           "Original imported-type audit descriptor")
    B.content_pin(value["source"])


def verify_guard_control(value):
    match = re.fullmatch(r"P196_ORIGINAL_GUARD(14|15|16|17)_NATIVE_MANIFEST_V1", value["schema"])
    B.need(match is not None, "Unknown current frozen Guard control")
    generation = int(match[1])
    selected = value["build_order"]
    domain = {14: {8, 9}, 15: {4}, 16: {7}, 17: {4}}[generation]
    B.need(isinstance(selected, list) and len(selected) in domain
           and all(integer(row["index"]) and integer(row["new_subject_index"]) for row in selected)
           and [row["index"] for row in selected] == list(range(len(selected)))
           and [row["new_subject_index"] for row in selected] == list(range(len(selected)))
           and len({row["module"] for row in selected}) == len(selected), "Guard selected source order")
    B.need(value["separate_official_object_checker"] is False
           and value["automatic_retry_allowed"] is False
           and value["result_scope"] == "ACTUAL_LEAN_SOURCE_COMPILATION_ORDERED_AXIOMS_AND_IMPORTED_TYPES"
           and value["limits"] == GUARD_LIMITS, "Original Guard scope/limits/checker/retry")
    B.content_pin(value["selection"])
    B.content_pin(value["source_bundle"])
    for row in selected:
        B.need(B.module(row["module"]) and row["relative_source"] == row["module"].replace(".", "/") + ".lean"
               and row["role"] == "new_guard_source" and row["evidence_kind"] == "LEAN_THEOREM_AND_DEFINITION_SOURCE"
               and B.strings(row["imports"]) and B.strings(row["audits"])
               and B.strings(row["literal_ordered_audits"]), "Guard module/source/audit binding")
        B.content_pin(row["source"])
        B.need(row["status"] in {"FRESH_NEW_SOURCE_UNCOMPILED", "FRESH_MEASURED_REPAIR_UNCOMPILED",
                                "ORIGINAL_GUARD13_EXPLICIT_UNINVOKED"},
               "Guard planned-source status must remain original")
        audit_descriptor(row["public_type_audit"])
        B.need(integer(row["public_type_count"])
               and row["public_type_audit"]["public_type_count"] == row["public_type_count"]
               and row["public_type_audit"]["audits"] == row["audits"], "Guard type/audit source correspondence")
    counts = value["counts"]
    B.need(all(integer(count) for count in counts.values()), "Guard counts must be nonnegative integers")
    B.need(counts["new_guard_sources"] == counts["source_processes_max"] == len(selected)
           and counts["source_bytes"] == sum(row["source"]["bytes"] for row in selected)
           and counts["new_guard_ordered_axioms"] == sum(len(row["audits"]) for row in selected)
           and counts["new_public_types"] == sum(row["public_type_count"] for row in selected)
           and value["new_source_public_type_audits"] == [row["public_type_audit"] for row in selected],
           "Guard current source/type/byte arithmetic")
    zero_fields(counts, ("quarantined_proof_source_recompilations", "dependency_cache_sources",
                        "dependency_ordered_axioms", "core_public_types", "bounded_computational_sources",
                        "bounded_computational_eval_commands"), "Guard control gained new provider or proof work")
    B.need(counts["total_source_ordered_axioms"] == counts["new_guard_ordered_axioms"],
           "Guard original source-axiom total")
    held = 1 if generation == 15 else 0
    B.need(counts["quarantined_original_objects"] == counts["quarantined_imported_type_audits_max"] == held
           and counts["imported_type_audits_max"] == len(selected) + held,
           "One held original object is not a new proof-source invocation")
    if held:
        audit = value["quarantined_public_type_audit"]
        audit_descriptor(audit)
        B.need(audit["module"] == SAME_OBJECT + ".PublicTypeAudit"
               and counts["quarantined_public_types"] == audit["public_type_count"] == 10
               and counts["quarantined_ordered_audits"] == len(audit["audits"]) == 8
               and counts["quarantined_object_bytes"] == 147528,
               "Held original object/type-audit scope")
    else:
        zero_fields(counts, ("quarantined_object_bytes", "quarantined_public_types", "quarantined_ordered_audits"),
                    "Historical retained quarantine metadata is not a current invocation")


def verify_guard_cache(value):
    match = re.fullmatch(r"P196_ORIGINAL_GUARD(14|15|16)_FRESH_CACHE_V1", value["schema"])
    B.need(match is not None, "Unknown current frozen Guard cache")
    generation = int(match[1])
    zero_fields(value, ("dependency_compiler_invocations", "restored_provider_compiler_invocations",
                       "historical_objects_copied", "historical_registry_or_ledger_writes",
                       "prior_passed_type_audit_reexecutions", "quarantined_original_proof_recompilations"),
                "Restored historical cache cannot gain current compiler/registry work")
    restored = value["restored_rows"]
    held = 1 if generation == 15 else 0
    B.need(value["rows"] == [] and len(restored) == value["copied_dependency_count"]
           and len({row["module"] for row in restored}) == len(restored)
           and integer(value["prior_ready_object_count"])
           and value["prior_ready_object_count"] == len(restored) + held
           and value["quarantined_original_objects_copied"] == held,
           "Original cache provider/held-object partition")
    separated = []
    for row in restored:
        B.need(B.module(row["module"]), "Original cached module")
        B.content_pin(row["source"])
        B.content_pin(row["object"])
        zero_fields(row, ("provider_compiler_invocations", "source_compiler_invocations"),
                    "Restored provider is not freshly recompiled")
        if row["status"] == "RESTORED_EXACT_PRIOR_FRESH_OBJECT":
            B.need(B.content_pin(row["source"]) == B.content_pin(row["member_pins"]["source"])
                   and B.content_pin(row["object"]) == B.content_pin(row["member_pins"]["object"])
                   and set(row["original_members"]) == set(row["member_pins"])
                   and all(B.safe_path(path) for path in row["original_members"].values())
                   and row["historical_original37_object_identity_claim"] is False,
                   "Original fresh-member source/object identity")
            for pin in row["member_pins"].values():
                B.content_pin(pin)
            exact_run(row["original_run"])
        elif row["status"] == "RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT":
            zero_fields(row, ("historical_registry_or_ledger_writes", "imported_type_audit_invocations",
                              "original_endpoint_requests"), "Qualified object gained new execution")
            for key in ("original_inventory", "original_receipt", "qualified_receipt", "imported_type_receipt"):
                B.content_pin(row[key])
            B.need("member_pins" not in row and "original_members" not in row, "Qualified/fresh receipt shapes mixed")
            if "original_run" in row:
                exact_run(row["original_run"])
                B.need(integer(row["original_source_run"], 1), "Original source run must remain explicit")
            else:
                B.need(generation == 16 and row["module"] == SAME_OBJECT,
                       "Only the bound same-object source/type split may omit original_run")
                exact_run(row["original_source_run"])
                exact_run(row["original_type_run"])
                B.need(row["original_source_run"]["run_id"] != row["original_type_run"]["run_id"],
                       "Original source build and later type audit are distinct runs")
                B.content_pin(row["historical_rejected_qualification"])
                separated.append(row)
        else:
            raise ValueError("Unknown original restored-object status")
    if generation == 15:
        q = value["quarantined_object_qualification"]
        B.need(q["module"] == SAME_OBJECT and q["origin"] == "ORIGINAL_GUARD14_SAME_OBJECT"
               and q["status"] == "PASS" and q["ready"] is True
               and q["historical_qualification_overwritten"] is False, "Held-object qualification provenance")
        zero_fields(q, ("original_endpoint_requests", "original_proof_recompilations",
                        "proof_source_compiler_invocations", "provider_source_compiler_invocations"),
                    "Later type qualification cannot become proof recompilation")
        for key in ("source", "object", "descriptor"):
            B.content_pin(q[key])
        prior = q["original_qualified_receipt"]
        B.need(prior["module"] == q["module"] and prior["status"] == "IMPORT_TYPE_AUDIT_REJECTED"
               and prior["usable_fresh_object"] is False and prior["historical_object_reused"] is False
               and B.content_pin(prior["source"]) == B.content_pin(q["source"]),
               "Original rejected type qualification must remain retained")
        corrected = q["corrected_imported_type_audit"]
        B.need(corrected["status"] == "PASS" and corrected["exit_code"] == 0
               and corrected["separate_official_object_checker"] is False
               and corrected["limits"] == GUARD_LIMITS and corrected["public_type_count"] == 10,
               "Corrected original imported-type audit is not official-object replay")
        zero_fields(corrected, ("accepted_provider_source_invocations", "original_subject_proof_recompilations"),
                    "Corrected imported type audit cannot recompile original proof")
    if generation == 16:
        B.need(value["prior_same_object_qualification_copied"] == len(separated) == 1
               and B.content_pin(value["historical_guard15_same_object_qualification"])
               == B.content_pin(separated[0]["qualified_receipt"]),
               "Copied same-object qualification must retain its exact split provenance")
    else:
        B.need(not separated, "Unexpected source/type split")
    fresh = value["verified_new_guard_objects"]
    B.need(isinstance(fresh, list) and len({row["module"] for row in fresh}) == len(fresh),
           "Original fresh-object domain")
    for row in fresh:
        B.need(B.module(row["module"]) and row["fresh"]["origin"] == "ORIGINAL_GUARD" + str(generation) + "_SOURCE_BUILD"
               and integer(row["fresh"]["index"]), "Original object origin/index")
        B.content_pin(row["fresh"]["source"])
        B.content_pin(row["fresh"]["object"])


def verify_inverse(value):
    before_text, after_text, before_pin, after_pin = inverse_pair(value)
    B.need(isinstance(before_text, str) and isinstance(after_text, str)
           and B.identity(before_text.encode("utf-8")) == B.content_pin(before_pin)
           and B.identity(after_text.encode("utf-8")) == B.content_pin(after_pin),
           "Whole inverse before/after byte identity")
    before, after = json.loads(before_text), json.loads(after_text)
    verify_guard_control(before)
    verify_guard_control(after)
    changed = {key for key in set(before) | set(after)
               if (key in before) != (key in after) or before.get(key) != after.get(key)}
    schema = value["schema"]
    if schema == "P196_ORIGINAL_GUARD15_WHOLE_DATA_INVERSE_V1":
        B.need(value["role"] == "manifest" and value["whole_forward_and_reverse_exact"] is True,
               "Guard15 whole inverse scope")
        old, new = before_text.encode("utf-16-le"), after_text.encode("utf-16-le")
        before_cursor = after_cursor = 0
        forward, reverse = [], []
        for edit in value["edits"]:
            a, b = edit["before_start_utf16"], edit["after_start_utf16"]
            B.need(integer(a) and integer(b), "UTF16 inverse offsets")
            a *= 2
            b *= 2
            old_part, new_part = edit["before"].encode("utf-16-le"), edit["after"].encode("utf-16-le")
            B.need(before_cursor <= a <= len(old) and after_cursor <= b <= len(new)
                   and old[a:a + len(old_part)] == old_part and new[b:b + len(new_part)] == new_part
                   and old[before_cursor:a] == new[after_cursor:b], "Complete ordered UTF16 spans")
            forward.extend((old[before_cursor:a], new_part))
            reverse.extend((new[after_cursor:b], old_part))
            before_cursor, after_cursor = a + len(old_part), b + len(new_part)
        forward.append(old[before_cursor:])
        reverse.append(new[after_cursor:])
        B.need(b"".join(forward) == new and b"".join(reverse) == old, "Whole UTF16 forward/inverse")
        rows = value["changed_top_level_fields"]
        B.need(all(isinstance(row["path"], list) and len(row["path"]) == 1 for row in rows),
               "Whole inverse top-level field paths")
        selected = [row["path"][0] for row in rows]
        B.need(len(selected) == len(set(selected)) and set(selected) == changed,
               "Whole inverse complete changed-field domain")
        for row in rows:
            key = row["path"][0]
            B.need(type(row["before_exists"]) is bool and type(row["after_exists"]) is bool
                   and row["before_exists"] == (key in before) and row["after_exists"] == (key in after),
                   "Whole inverse field-presence declaration")
    else:
        B.need(value["component"] == "manifest" and type(value["source_execution"]) is int
               and value["source_execution"] == 0, "Whole JSON inverse is data only")
        rows = value["top_level_changes"] if schema == "P196_WHOLE_JSON_INVERSE_V1" else value["operations"]
        keys = [row["key"] for row in rows]
        B.need(len(keys) == len(set(keys)) and set(keys) == changed, "Complete JSON inverse field domain")
        forward, reverse = dict(before), dict(after)
        for row in rows:
            key = row["key"]
            B.need(type(row["before_present"]) is bool and type(row["after_present"]) is bool
                   and row["before_present"] == (key in before) and row["after_present"] == (key in after)
                   and (("before" in row and row["before"] == before[key]) if row["before_present"]
                        else row.get("before") is None)
                   and (("after" in row and row["after"] == after[key]) if row["after_present"]
                        else row.get("after") is None),
                   "JSON inverse whole original field values")
            if row["after_present"]:
                forward[key] = row["after"]
            else:
                forward.pop(key)
            if row["before_present"]:
                reverse[key] = row["before"]
            else:
                reverse.pop(key)
        B.need(forward == after and reverse == before, "Complete JSON semantic forward/inverse")
        if schema == "P196_ORIGINAL_GUARD17_DATA_WHOLE_INVERSE_V1":
            B.need(value["before_key_order"] == list(before) and value["after_key_order"] == list(after)
                   and value["forward_reverse_exact"] is True, "Whole JSON original key-order evidence")


def verify_publication(value):
    B.need(re.fullmatch(r"P196_ROOT972_HOSTED(?:6F47E9|9187DE|45BBB6|24C2D9)_ORIGINAL_BLOB_MANIFEST_V1",
                       value["schema"]) is not None
           and value["status"] == "ORIGINAL_BYTES_VERIFIED_BEFORE_PUBLICATION"
           and value["repository"] == "taco-jpg/p196-algorithm"
           and B.module(value["target_module"]) and B.digest(value["target_source"], 40),
           "Exact original publication scope")
    inventory = value["original_inventory"]
    B.need(isinstance(inventory, list) and len(inventory) == len({row["name"] for row in inventory}),
           "Original publication member census")
    members = {}
    for row in inventory:
        B.need(B.safe_path(row["name"]) and type(row["is_directory"]) is bool,
               "Original publication member path/type")
        members[row["name"]] = B.content_pin(row)
    selected = value["selected"]
    B.need(len(selected) == len({row["role"] for row in selected}) == 14, "Fourteen original publication roles")
    roles = {}
    for row in selected + value["auxiliary_original_members_verified_not_posted"]:
        B.need(B.safe_path(row["original_member"]) and row["original_member"] in members
               and B.content_pin(row["original"]) == members[row["original_member"]],
               "Original publication selected/auxiliary member identity")
    for row in selected:
        roles[row["role"]] = B.content_pin(row["original"])
    for row in value["identical_payload_aliases"]:
        B.need(row["role"] in roles and row["same_post_as"] in roles
               and B.content_pin(row["original"]) == roles[row["role"]] == roles[row["same_post_as"]],
               "Original byte-identical publication alias")
    links = value["original_links"]
    B.need(links["original_report_status"] == "PASS_LOCAL_ALL_FOUR_GATES"
           and links["original_completion_accepted"] is True
           and B.content_pin(links["matching_object"]) == roles["accepted_object"] == roles["work_object"]
           and B.content_pin(links["source_audits"]["source"])["git_blob"] == value["target_source"],
           "Original report/source/object qualification")
    for row in links["providers"]:
        B.need(B.module(row["module"]), "Original publication provider module")
        B.content_pin(row["source"])
        B.content_pin(row["object"])
    B.need([row["kind"] for row in links["stage_logs"]]
           == ["compile", "default_replay", "imported_axiom_audit", "full_literal_audit"],
           "Original publication four-stage domain")
    for row in links["stage_logs"]:
        B.need(row["recorded_status"] == "PASS" and type(row["recorded_returncode"]) is int
               and row["recorded_returncode"] == 0 and row["recorded_started"] is True
               and integer(row["expected_query_events"]), "Recorded original stage outcome")
    if value["schema"] in PARTIAL_ANCHOR_SCHEMAS:
        authority = links["object_sha256_authority"]
        B.need(B.content_pin(authority["recovered"]) == roles["accepted_object"],
               "Recovered object identity does not match selected original object")
        B.content_pin(authority["report"])
    artifact = value["original_artifact"]
    B.need(value["original_run"] == artifact["run"] and B.digest(artifact["head"], 40)
           and B.digest(artifact["archive_sha256"], 64)
           and all(integer(artifact[key], 1) for key in ("run", "job", "run_attempt", "artifact", "archive_bytes")),
           "Original artifact/run metadata binding")
    policy = value["write_policy"]
    B.need(policy["other_git_writes"] == 0 and policy["automatic_retry"] is False
           and policy["maximum_original_roles"] == 14 and policy["maximum_post_attempts_including_manifest"] == 15
           and policy["all_original_members_verified_before_first_post"] is True
           and policy["whole_git_blob_readback_after_each_post"] is True, "Original bounded publication policy")
    io = value["io_policy"]
    zero_fields(io, ("other_git_writes", "wrapper_artifact_download_requests", "job_log_requests",
                    "compiler_calls", "provider_calls", "runtime_calls", "test_calls", "target_calls"),
                "Historical data publisher cannot acquire current execution authority")
    B.need(io["git_blob_posts_maximum"] == 15 and io["original_artifact_download_requests"] == 1
           and io["automatic_retry"] is False, "Original finite artifact/publication count")


def verify_ffba(value):
    B.need(value["schema"] == "FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1"
           and value["repository"] == "taco-jpg/p196-algorithm", "Exact historical FFBA schema/repository")
    zero_fields(value, ("native_source_entries_at_preparation", "host_calls_during_preparation",
                       "repository_api_mutations"), "FFBA preparation gained runtime or mutation")
    B.need(value["status"] in {"ROOT_FROZEN_FOR_ONE_EXECUTION",
           "SOURCE_ONLY_REVIEW_REQUIRED_NOT_AUTHORIZED_FOR_EXECUTION", "SOURCE_ONLY_REVIEW_REQUIRED"},
           "Original FFBA source/frozen status")
    B.need(value["limits"] == {"address_space_bytes": 8589934592, "per_process_seconds": 1200, "threads": 1}
           and value["allowed_axioms"] == ["propext", "Classical.choice", "Quot.sound"]
           and value["checker"] == {"commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f",
                                   "repository": "https://github.com/leanprover/lean4checker", "tag": "v4.19.0"},
           "Original FFBA checker/axiom/resource gate")
    B.content_pin(value["source_catalog"])
    selected = value["source_selection"]
    B.need(isinstance(selected, list) and len(selected) == len({row["module"] for row in selected}) == 3,
           "Original FFBA three-source selection")
    for row in selected:
        B.need(B.module(row["module"]) and B.strings(row["ordered_audits"])
               and row["verification_scope"] == "PUBLIC_THEOREM_AUDITS"
               and row["proof_claim"] == "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
               "FFBA exact original module/audit scope")
        B.content_pin(row["source"])
        B.need(row["source_review"]["status"] in {"CLOSED_SOURCE_API_ONLY_NO_NATIVE_ENTRY",
               "CLOSED_SOURCE_API_ONLY_NATIVE_PERFORMANCE_PENDING"}, "Source review is not native acceptance")
        prior = row["predecessor"]
        if prior is None:
            continue
        B.content_pin(prior["source"])
        disposition = prior["disposition"]
        if disposition == "CONSUMED_COMPILE_OR_INLINE_AUDIT_REJECTED":
            for key in ("receipt", "compile_stdout"):
                B.content_pin(prior[key])
            B.need(integer(prior["run_id"], 1) and integer(prior["attempt"], 1), "Original rejected run")
        elif disposition == "UNENTERED_PREVENTIVE_SUPERSESSION":
            B.need(prior["observed_original_error"] is False and prior["original_compiler_entry"] is False,
                   "Unentered source cannot become an observed compiler failure")
        elif disposition == "CONSUMED_COMPILE_WALL_TIMEOUT_NO_DIAGNOSTIC":
            for key in ("receipt", "compile_stdout", "compile_stderr"):
                B.content_pin(prior[key])
            B.need(prior["wall_timeout"] is True and prior["exit_code"] == -9
                   and type(prior["elapsed_seconds"]) in (int, float) and prior["elapsed_seconds"] >= 1200
                   and all(prior[key] is False for key in ("checker_entered", "imported_audit_entered",
                           "object_produced", "performance_improvement_established", "timeout_declaration_identified")),
                   "Original timeout/no-object/no-checker scope must remain")
        else:
            raise ValueError("Unknown retained FFBA predecessor disposition")
    B.need(value["prior_source_current_disposition"] in {
        "PRIOR_ZERO_ENTRY_EXCLUDED_AND_TWO_ORIGINAL_TRIOS_CONSUMED_NO_REENTRY",
        "PRIOR_ZERO_ENTRY_EXCLUDED_AND_THREE_ORIGINAL_TRIOS_CONSUMED_NO_REENTRY"},
        "Consumed prior original sources cannot be reentered")
    if "performance_successor_qualification" in value:
        q = value["performance_successor_qualification"]
        B.need(all(q[key] is False for key in ("native_limit_increased", "performance_improvement_established",
                                              "specific_timeout_declaration_identified"))
               and q["public_statements_and_audits_unchanged"] is True
               and B.digest(q["original_source"], 40) and B.digest(q["source"], 40),
               "Source-only performance successor cannot gain measured improvement")
        B.content_pin(q["original_receipt"])


def verify_metadata(value, binding):
    B.need(isinstance(value, dict) and value.get("schema") == binding["schema"]
           and sorted(value) == binding["top_level_keys"], "Exact historical schema/top-level domain")
    schema = value["schema"]
    B.need(value.get("status", value.get("result_scope")) == binding["recorded_status"],
           "Original manifest status changed")
    if schema == "P196_ORIGINAL_GUARD13_NATIVE_MANIFEST_V1":
        B.verify_guard_control(value)
    elif schema == "P196_ORIGINAL_GUARD13_FRESH_CACHE_V1":
        B.verify_guard_cache(value)
    elif re.fullmatch(r"P196_ORIGINAL_GUARD(?:14|15|16|17)_NATIVE_MANIFEST_V1", schema):
        verify_guard_control(value)
    elif re.fullmatch(r"P196_ORIGINAL_GUARD(?:14|15|16)_FRESH_CACHE_V1", schema):
        verify_guard_cache(value)
    elif schema in INVERSE_SCHEMAS:
        verify_inverse(value)
    elif schema.endswith("_ORIGINAL_BLOB_MANIFEST_V1"):
        verify_publication(value)
    elif schema == "FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1":
        verify_ffba(value)
    else:
        raise ValueError("No finite current historical schema implementation")
    complete, incomplete = nested_identities(value)
    sources, statuses = primary_sources(value), B.status_fields(value)
    B.need(complete == binding["complete_nested_identity_fields"]
           and incomplete == binding["incomplete_identity_fields"], "Complete/incomplete identity distinction changed")
    B.need(sources == binding["primary_source_rows"] and statuses == binding["status_fields"],
           "Original source, failed/unentered/status/type qualification changed")
    return {"source_identity_rows": sources, "recorded_status_fields": statuses,
            "complete_nested_identity_fields": complete, "incomplete_identity_fields": incomplete,
            "external_payloads_rehashed": False, "source_or_object_execution": False,
            "current_compilation_claimed": False, "separate_official_object_checker_executed_here": False,
            "native_acceptance": False, "canonical_module_verified": False,
            "runtime_authority_granted": False, "proof_promotion": False, "native_invocations": 0}


def inspect(name, value, rows, *, root, validator_role=None):
    """Leave exact old roles to the unchanged earlier inspector; fail closed on new roles."""
    extra99 = inspect_fixed99(name, value, rows, root=root, validator_role=validator_role)
    if extra99 is not None:
        return extra99
    extra = inspect_fixed51(name, value, rows, root=root, validator_role=validator_role)
    if extra is not None:
        return extra
    table = bindings()
    original_role = validator_role or name
    if any(original_role in row["original_roles"] for row in B.bindings().values()):
        return None
    candidates = [row for row in table.values() if original_role in row["original_roles"]]
    known_schema = isinstance(value, dict) and value.get("schema") in {row["schema"] for row in table.values()}
    if not candidates and not known_schema:
        return None
    scope = "exact fixed-interval original JSON and typed metadata; no new verification authority"
    try:
        B.need(candidates, "Known historical schema has no exact original validator role")
        maximum = max(row["identity"]["bytes"] for row in candidates)
        raw = B.read_regular(root, name, maximum)
        observed = B.identity(raw)
        selected = [row for row in candidates if row["identity"] == observed]
        B.need(len(selected) == 1, "Exact historical manifest bytes/path differ")
        binding = selected[0]
        B.need(json.dumps(json.loads(raw), sort_keys=True, separators=(",", ":"), allow_nan=False)
               == json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False),
               "Parsed historical JSON differs from whole frozen bytes or JSON types")
        metadata = verify_metadata(value, binding)
        rows.append({"manifest": name, "declared_path": original_role, "resolved_path": name,
                     "role": "fixed-interval-original-manifest-byte-custody", "status": "verified",
                     "expected_sha256": observed["sha256"], "actual_sha256": observed["sha256"],
                     "expected_git_blob_sha1": observed["git_blob"], "actual_git_blob_sha1": observed["git_blob"],
                     "expected_bytes": observed["bytes"], "bytes": observed["bytes"],
                     "current_compilation_claimed": False, "native_acceptance": False})
        return {"path": name, "original_validator_path": original_role, "schema": scope, "status": "inspected",
                "original_schema": binding["schema"], "original_manifest_identity": observed,
                "recorded_manifest_status": binding["recorded_status"], **metadata,
                "note": "Exact original role and complete JSON only. All embedded run, object, source and admission identities remain original historical metadata. Later type qualification is not proof-source recompilation; source-only preparation and original failures remain literal. Current canonical compilation, registry, official replay and preservation gates still apply."}
    except (OSError, ValueError, TypeError, KeyError, IndexError, AttributeError, UnicodeError, RecursionError) as error:
        return {"path": name, "original_validator_path": original_role, "schema": scope,
                "status": "needs-schema-review", "errors": [str(error)],
                "native_invocations": 0, "proof_promotion": False, "native_acceptance": False}


# Additive fixed51 inspection; the preceding twenty-two-body adapter remains literal.
FIXED51_DATA_FILE = "fixed51_manifest_bindings.json"
FIXED51_DATA_PIN = {"bytes":192487,"sha256":"945a612e4e9eb4874468c77b8fafa4620851d6b51c02392c743a8c5f9b831907","git_blob":"60ab2b8d349f85a160cdb6ebc4ff54a6b09e15e8"}
FIXED51_SELECTION_PIN = {"bytes":73797,"sha256":"d03b899806e2ee4d9d4e9efbe059da77020ce9de567214e8682b3905d61ba5ed","git_blob":"4cb52fef9085890c2dfbf3bea1191f26281d15d7"}
FIXED51_GUARD19_COMMON_PIN = {"bytes":59612,"sha256":"2099c27f9fb51c3c0c3eee1f5de9cce0c392b53d051b7f385b1b93a1c715de40","git_blob":"9e61feb5385f9d845ffd3e460609720bb0102b4e"}
FIXED51_SCHEMAS = ["P196_ORIGINAL_GUARD17_FRESH_CACHE_V1","P196_ORIGINAL_GUARD18_FRESH_CACHE_V1","P196_ORIGINAL_GUARD19_NATIVE_MANIFEST_V1","P196_ORIGINAL_GUARD19_EXACT_SELECTION_V1"]
FIXED51_BLOBS = ["f5cc79311350af7e12300c57f8bef7932b622486","564870e66456023820e5eed6ede71d8d3faf6731","0f81db26307cb436ddbdbe6e12098df5e38a50a8","4cb52fef9085890c2dfbf3bea1191f26281d15d7"]
_FIXED51_BINDINGS = None


def fixed51_json(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")


def fixed51_equal(left, right):
    return fixed51_json(left) == fixed51_json(right)


def fixed51_bindings():
    global _FIXED51_BINDINGS
    if _FIXED51_BINDINGS is None:
        raw = B.read_regular(Path(__file__).resolve().parent, FIXED51_DATA_FILE, MAX_TABLE)
        B.need(B.identity(raw) == FIXED51_DATA_PIN, "Exact fixed51 sidecar bytes changed")
        table = json.loads(raw)
        B.need(type(table) is dict and set(table) == set(FIXED51_BLOBS),
               "Exactly four additional historical bodies")
        roles = []
        paths = []
        prior_roles = {role for row in list(bindings().values()) + list(B.bindings().values())
                       for role in row["original_roles"]}
        for blob, schema in zip(FIXED51_BLOBS, FIXED51_SCHEMAS):
            row = table[blob]
            pin = B.content_pin(row["identity"])
            B.need(pin["git_blob"] == blob and 0 < pin["bytes"] <= MAX_BODY
                   and B.safe_path(row["canonical_path"]) and row["schema"] == schema,
                   "Exact fixed51 body, schema and destination")
            B.content_pin(row["canonical_json_identity"])
            selected = row["original_roles"]
            B.need(type(selected) is list and selected and len(selected) == len(set(selected))
                   and all(B.safe_path(path) for path in selected),
                   "Exact fixed51 original-role domain")
            B.need(row["top_level_keys"] == sorted(set(row["top_level_keys"]))
                   and all(type(key) is str for key in row["top_level_keys"])
                   and integer(row["complete_nested_identity_fields"])
                   and row["incomplete_identity_fields"] == [],
                   "Exact fixed51 metadata projection")
            roles.extend(selected)
            paths.append(row["canonical_path"])
        B.need(len(roles) == len(set(roles)) == 5 and not prior_roles.intersection(roles)
               and len(set(paths)) == 4,
               "Five additional roles and four owners cannot replace earlier roles")
        _FIXED51_BINDINGS = table
    return _FIXED51_BINDINGS


def fixed51_primary_sources(value):
    if value["schema"].endswith("_FRESH_CACHE_V1"):
        selected = [(row, "copied-external-original-object" if "origin" in row else "copied-prior-object")
                    for row in value["restored_rows"]]
        selected += [({"module": row["module"], "source": row["fresh"]["source"],
                       "status": row["fresh"]["origin"]}, "recorded-fresh-object")
                     for row in value["verified_new_guard_objects"]]
    else:
        selected = [(row, "planned-new-source") for row in value["build_order"]]
    return [{"kind": kind, "module": row["module"], "source": B.content_pin(row["source"]),
             "relative_source": row.get("relative_source"),
             "ordered_audits": row.get("audits", row.get("ordered_public_audits", row.get("ordered_audits", []))),
             "recorded_status": row.get("status", row.get("scope",
                 row.get("origin", {}).get("literal_recorded_status", row.get("origin", {}).get("kind"))))}
            for row, kind in selected]


def fixed51_native_rows(restored):
    B.need(type(restored) is list and len(restored) == len({row["module"] for row in restored}),
           "Unique historical native object rows")
    separated = []
    for row in restored:
        B.need(B.module(row["module"]), "Historical native module")
        B.content_pin(row["source"])
        B.content_pin(row["object"])
        zero_fields(row, ("provider_compiler_invocations", "source_compiler_invocations"),
                    "Copied provider cannot gain a current source invocation")
        if row["status"] == "RESTORED_EXACT_PRIOR_FRESH_OBJECT":
            B.need(fixed51_equal(B.content_pin(row["source"]), B.content_pin(row["member_pins"]["source"]))
                   and fixed51_equal(B.content_pin(row["object"]), B.content_pin(row["member_pins"]["object"]))
                   and set(row["original_members"]) == set(row["member_pins"])
                   and all(B.safe_path(path) for path in row["original_members"].values())
                   and row["historical_original37_object_identity_claim"] is False,
                   "Original fresh-member identities and qualification")
            for pin in row["member_pins"].values():
                B.content_pin(pin)
            exact_run(row["original_run"])
        elif row["status"] == "RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT":
            zero_fields(row, ("historical_registry_or_ledger_writes", "imported_type_audit_invocations",
                              "original_endpoint_requests"), "Prior qualification is not a new execution")
            for key in ("original_inventory", "original_receipt", "qualified_receipt", "imported_type_receipt"):
                B.content_pin(row[key])
            B.need("member_pins" not in row and "original_members" not in row,
                   "Qualified and original-fresh receipt shapes remain distinct")
            if "original_run" in row:
                exact_run(row["original_run"])
                B.need(integer(row["original_source_run"], 1), "Exact original source run")
            else:
                B.need(row["module"] == SAME_OBJECT, "Only the literal same-object qualification has split runs")
                exact_run(row["original_source_run"])
                exact_run(row["original_type_run"])
                B.need(row["original_source_run"]["run_id"] != row["original_type_run"]["run_id"],
                       "Prior source and later imported-type qualification are distinct")
                B.content_pin(row["historical_rejected_qualification"])
                separated.append(row)
        else:
            raise ValueError("Unknown historical native cache status")
    B.need(len(separated) == 1, "One retained same-object source/type split")
    return separated[0]


def fixed51_external_rows(rows):
    B.need(type(rows) is list and len(rows) == 21 and len({row["module"] for row in rows}) == 21,
           "Exact twenty-one external copied objects")
    api_by_module = {
        "P196.SaturatedProfile.TemplateStep": [
            "Agent109.normalize", "Agent109.norm", "Agent109.carryWord", "Agent109.normalize_eq_norm",
            "Agent109.norm_append", "Agent109.kOf", "Agent109.tOf", "Agent109.norm_band_tail", "Agent109.norm_band"],
        "P196.RunLengthDynamics.ThreeRun.Normalize": ["PaperThreeRun.three"],
        "P196.RunLengthDynamics.ThreeRun.Count": [
            "PaperThreeRun.runCount", "PaperThreeRun.runCount_cons", "PaperThreeRun.Run",
            "PaperThreeRun.Reduced", "PaperThreeRun.expand", "PaperThreeRun.reduced_exists",
            "PaperThreeRun.runCount_expand"],
    }
    kinds, scopes, claim_shapes = [], [], []
    for row in rows:
        B.need(B.module(row["module"]) and B.strings(row["imports"]), "External original module/import metadata")
        B.content_pin(row["source"])
        B.content_pin(row["object"])
        origin = row["origin"]
        B.need(origin["no_compile"] is True and origin["no_replay"] is True,
               "Historical copy cannot become a current compile or replay")
        zero_fields(origin, ("full_public_type_audits_granted",), "No new external full-public-type credit")
        kinds.append(origin["kind"])
        if origin["kind"] == "UNCHANGED_ACCEPTED_PAIR":
            B.content_pin(origin["authority"])
            B.need(type(origin["donor_id"]) is str and origin["donor_id"], "Original accepted-pair donor")
        elif origin["kind"] == "UNCHANGED_ORIGINAL_THREE_GATE_PASS":
            api = api_by_module.get(row["module"])
            expected_scope = "EXISTING_CANONICAL_SOURCE_VALIDATION" if api is not None else "PUBLIC_THEOREM_AUDITS"
            B.need(origin["literal_recorded_status"] == "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"
                   and origin["verification_scope"] == expected_scope
                   and fixed51_equal(origin["imported_api_type_checks"], api if api is not None else [])
                   and integer(origin["source_inline_audit_count"])
                   and (origin["source_inline_audit_count"] == 0 if api is not None
                        else origin["source_inline_audit_count"] > 0),
                   "Retain original named-theorem versus imported-API audit scope")
            scopes.append(expected_scope)
            B.content_pin(origin["receipt"])
            B.content_pin(origin["runtime_receipt"])
            claim = origin["official_checker_claim"]
            if type(claim) is str:
                B.need(claim == "ORIGINAL_EXACT_SAME_OBJECT_CHECKER_EXIT0_PRESERVED",
                       "Original scalar checker claim remains scalar without invented counters")
                claim_shapes.append("string")
            else:
                expected_kind = ("ORIGINAL_SAME_OBJECT_OFFICIAL_CHECKER_AND_INDEPENDENT_IMPORTED_API_AUDIT_PASS"
                                 if api is not None else
                                 "ORIGINAL_SAME_OBJECT_OFFICIAL_CHECKER_AND_INDEPENDENT_IMPORTED_AUDIT_PASS")
                B.need(type(claim) is dict and claim["kind"] == expected_kind
                       and claim["checker_commit"] == "e11f65c651edd58d68ba260015d2bfde5102cd7f"
                       and all(type(claim[key]) is int and claim[key] == 1
                               for key in ("checker_invocations", "compile_invocations", "imported_audit_invocations"))
                       and fixed51_equal(B.content_pin(claim["receipt"]), B.content_pin(origin["receipt"])),
                       "Retain the structured original checker claim without executing or recrediting it")
                claim_shapes.append("structured")
            artifact = origin["compile_artifact"]
            B.need(integer(artifact["artifact_id"], 1) and integer(artifact["run"], 1)
                   and B.digest(artifact["head"], 40), "Original external artifact identity")
            B.content_pin(artifact["inner_archive"])
        else:
            raise ValueError("Unknown fixed51 external qualification kind")
    B.need(kinds.count("UNCHANGED_ACCEPTED_PAIR") == 3
           and kinds.count("UNCHANGED_ORIGINAL_THREE_GATE_PASS") == 18
           and scopes.count("PUBLIC_THEOREM_AUDITS") == 15
           and scopes.count("EXISTING_CANONICAL_SOURCE_VALIDATION") == 3
           and claim_shapes.count("string") == 8 and claim_shapes.count("structured") == 10,
           "Exact external pair, theorem/API and scalar/structured original claim domains")


def verify_fixed51_cache(value):
    B.need(value["schema"] in FIXED51_SCHEMAS[:2], "Exact fixed51 historical cache schema")
    generation = 17 if value["schema"] == FIXED51_SCHEMAS[0] else 18
    zero_fields(value, ("dependency_compiler_invocations", "restored_provider_compiler_invocations",
                       "historical_objects_copied", "historical_registry_or_ledger_writes",
                       "prior_passed_type_audit_reexecutions", "quarantined_original_proof_recompilations",
                       "quarantined_original_objects_copied"),
                "Historical cache metadata cannot grant new work")
    restored = value["restored_rows"]
    expected = 59 if generation == 17 else 83
    B.need(type(restored) is list and value["rows"] == []
           and type(value["copied_dependency_count"]) is int
           and type(value["prior_ready_object_count"]) is int
           and len(restored) == value["copied_dependency_count"] == value["prior_ready_object_count"] == expected
           and len({row["module"] for row in restored}) == expected,
           "Exact original complete provider count")
    native = restored if generation == 17 else value["native_restored_rows"]
    B.need(len(native) == (59 if generation == 17 else 62), "Exact native prior-provider count")
    separated = fixed51_native_rows(native)
    B.need(type(value["prior_same_object_qualification_copied"]) is int
           and value["prior_same_object_qualification_copied"] == 1
           and fixed51_equal(B.content_pin(value["historical_guard15_same_object_qualification"]),
                             B.content_pin(separated["qualified_receipt"])),
           "Literal later same-object type qualification remains separate")
    if generation == 18:
        external = value["root361_restored_rows"]
        fixed51_external_rows(external)
        B.need(fixed51_equal(restored, native + external)
               and type(value["root361_objects_copied"]) is int and value["root361_objects_copied"] == 21,
               "Complete native-plus-external provider inverse")
        zero_fields(value, ("root361_new_full_public_type_audits",), "Copied external objects gain no type credit")
        copied = value["root361_copy"]
        zero_fields(copied, ("checker_invocations", "imported_type_audit_invocations",
                            "new_full_public_type_credit", "provider_compiler_invocations",
                            "source_compiler_invocations"), "Copy metadata is not a new proof/checker run")
        counts = copied["counts"]
        B.need(all(integer(number) for number in counts.values())
               and counts["copy_modules"] == 21 and counts["closure_modules"] == 22
               and counts["reuse_existing_modules"] == 1
               and counts["original_three_stage_pairs"] == 18 and counts["accepted_archive_pairs"] == 3
               and counts["full_public_type_audits_granted"] == 0
               and counts["copied_object_bytes"] == sum(row["object"]["bytes"] for row in external) == 8934672
               and copied["namespace_isolated"] is True, "Exact external copy census and scope")
        B.need(sum(row["object"]["bytes"] for row in native) == 46252208,
               "Exact native prior-object byte census")
    else:
        B.need(sum(row["object"]["bytes"] for row in native) == 45115904,
               "Exact original Guard17 prior-object byte census")
    fresh = value["verified_new_guard_objects"]
    B.need(type(fresh) is list and len(fresh) == 3 and len({row["module"] for row in fresh}) == 3
           and not ({row["module"] for row in fresh} & {row["module"] for row in restored}),
           "Three exact recorded new-object rows, distinct from restored providers")
    expected_indices = [0, 1, 3] if generation == 17 else [1, 2, 4]
    B.need([row["fresh"]["index"] for row in fresh] == expected_indices
           and all(type(row["fresh"]["index"]) is int for row in fresh),
           "Failed source positions cannot become recorded fresh objects")
    for row in fresh:
        B.need(B.module(row["module"]) and row["fresh"]["origin"] == "ORIGINAL_GUARD" + str(generation) + "_SOURCE_BUILD",
               "Exact recorded original fresh-object origin")
        B.content_pin(row["fresh"]["source"])
        B.content_pin(row["fresh"]["object"])
    B.need(sum(row["fresh"]["object"]["bytes"] for row in fresh) == (1136304 if generation == 17 else 865944),
           "Complete recorded fresh-object bytes")


def verify_fixed51_guard19(value):
    B.need(value["schema"] in FIXED51_SCHEMAS[2:], "Exact disabled Guard19 control or selection")
    if value["schema"] == FIXED51_SCHEMAS[3]:
        B.need(value["status"] == "FIXED_FIVE_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY",
               "Original disabled selection cannot become an execution receipt")
    else:
        B.need(fixed51_equal(B.content_pin(value["selection"]), FIXED51_SELECTION_PIN),
               "Exact complete Guard19 selection identity")
    common = {key: child for key, child in value.items() if key not in {"schema", "selection", "status"}}
    B.need(value["result_scope"] == "ACTUAL_LEAN_SOURCE_COMPILATION_ORDERED_AXIOMS_AND_IMPORTED_TYPES"
           and value["separate_official_object_checker"] is False
           and value["automatic_retry_allowed"] is False
           and fixed51_equal(value["limits"], GUARD_LIMITS),
           "Declared original scope and fixed limits are not actual execution")
    selected = value["build_order"]
    B.need(type(selected) is list and len(selected) == 5
           and [row["index"] for row in selected] == list(range(5))
           and [row["new_subject_index"] for row in selected] == list(range(5))
           and all(type(row["index"]) is int and type(row["new_subject_index"]) is int for row in selected)
           and len({row["module"] for row in selected}) == 5,
           "Five exact planned source positions")
    for index, row in enumerate(selected):
        B.need(B.module(row["module"]) and row["relative_source"] == row["module"].replace(".", "/") + ".lean"
               and row["role"] == "new_guard_source" and row["evidence_kind"] == "LEAN_THEOREM_AND_DEFINITION_SOURCE"
               and B.strings(row["imports"]) and B.strings(row["audits"])
               and B.strings(row["literal_ordered_audits"])
               and row["status"] == ("FRESH_NEW_SOURCE_UNCOMPILED" if index < 3
                                     else "FRESH_MEASURED_SOURCE_REPAIR_UNCOMPILED"),
               "Planned current source cannot inherit original failed or passed status")
        B.content_pin(row["source"])
        audit_descriptor(row["public_type_audit"])
        B.need(integer(row["public_type_count"])
               and row["public_type_count"] == row["public_type_audit"]["public_type_count"]
               and fixed51_equal(row["public_type_audit"]["audits"], row["audits"]),
               "Complete planned type count and ordered audit labels")
        B.need(row["public_type_audit"]["literal_ordered_audits"]
               == ["#print axioms " + name for name in row["audits"]],
               "Literal imported-type audit sequence")
        if index >= 3:
            B.content_pin(row["current_readiness"])
            B.content_pin(row["original_failed_evidence"])
            B.need(type(row["historical_original_guard18_index"]) is int
                   and row["historical_original_guard18_index"] == (0 if index == 3 else 3),
                   "Original rejected source positions remain explicit")
    counts = value["counts"]
    B.need(type(counts) is dict and all(integer(count) for count in counts.values())
           and counts["new_guard_sources"] == counts["source_processes_max"] == counts["imported_type_audits_max"] == 5
           and counts["source_bytes"] == sum(row["source"]["bytes"] for row in selected) == 68704
           and counts["total_source_ordered_axioms"] == sum(len(row["audits"]) for row in selected) == 52
           and counts["new_public_types"] == sum(row["public_type_count"] for row in selected) == 74
           and counts["driver_bytes"] == sum(row["public_type_audit"]["source"]["bytes"] for row in selected) == 32212,
           "Original planned source/type/byte arithmetic")
    zero_fields(counts, ("external_new_full_public_type_credit", "dependency_cache_sources",
                        "bounded_computational_sources", "quarantined_objects",
                        "quarantined_type_audits", "old_source_or_type_replays"),
                "Disabled preparation has no new prior-provider work")
    B.need(fixed51_equal(value["new_source_public_type_audits"], [row["public_type_audit"] for row in selected])
           and fixed51_equal(value["public_type_audits_by_module"],
                             {row["module"]: row["public_type_audit"] for row in selected}),
           "Complete planned descriptor list and keyed correspondence")

    policy = value["global_qualification_policy"]
    B.need(policy["registry_replacement"] is False
           and policy["external_original_named_audits_preserved"] is True
           and all(integer(policy[key]) for key in ("prior_native_pool", "prior_external_pool",
                   "selected_native_objects", "selected_external_objects", "omitted_qualified_objects"))
           and policy["prior_native_pool"] == 65 and policy["prior_external_pool"] == 21
           and policy["selected_native_objects"] == counts["native_qualified_objects"] == 37
           and policy["selected_external_objects"] == counts["external_original_objects"] == 21
           and policy["omitted_qualified_objects"] == 28
           and counts["restored_qualified_objects"] == 58
           and counts["restored_object_bytes"] == counts["native_object_bytes"] + counts["external_object_bytes"] == 44989448
           and counts["native_object_bytes"] == 36054776 and counts["external_object_bytes"] == 8934672,
           "Local fifty-eight-object subset does not replace the original global qualification")
    zero_fields(policy, ("external_new_full_public_type_credit", "new_prior_provider_source_or_type_credit"),
                "No new full type/provider credit from prior metadata")
    B.content_pin(policy["prior_native_adoption"])
    B.content_pin(policy["full_original_inventory"])
    subjects = value["source_reviews"]["subjects"]
    B.need(type(subjects) is list and len(subjects) == 5, "All original source-review correspondences")
    for row, subject in zip(selected, subjects):
        B.need(row["module"] == subject["module"] and fixed51_equal(row["source"], subject["source"])
               and all(fixed51_equal(row[key], subject[key]) for key in
                       ("author_api", "independent_peer", "source_authority_binding", "driver_authority")),
               "Source-only reviews remain joined to their exact planned source and driver")
    for key in ("source_bundle", "public_types", "guard18_snapshot", "restoration_helper",
                "current_consumption_context", "current_dependency_bindings"):
        B.content_pin(value[key])
    runtime = value["runtime"]
    B.need(runtime["version"] == "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)",
           "Original runtime metadata version")
    for key in ("hydration_pin", "original_result_pin", "executable"):
        B.content_pin(runtime[key])
    B.need(B.identity(fixed51_json(common)) == FIXED51_GUARD19_COMMON_PIN,
           "Whole control and disabled-selection common projection")


def verify_fixed51_metadata(value, binding):
    B.need(type(value) is dict and value.get("schema") == binding["schema"]
           and sorted(value) == binding["top_level_keys"]
           and fixed51_equal(value.get("status", value.get("result_scope")), binding["recorded_status"]),
           "Exact fixed51 schema, key domain and retained status")
    if value["schema"] in FIXED51_SCHEMAS[:2]:
        verify_fixed51_cache(value)
    elif value["schema"] in FIXED51_SCHEMAS[2:]:
        verify_fixed51_guard19(value)
    else:
        raise ValueError("No fixed51 schema implementation")
    complete, incomplete = nested_identities(value)
    sources, statuses = fixed51_primary_sources(value), B.status_fields(value)
    B.need(complete == binding["complete_nested_identity_fields"] and incomplete == []
           and binding["incomplete_identity_fields"] == [],
           "Whole fixed51 nested identity census")
    B.need(fixed51_equal(sources, binding["primary_source_rows"])
           and fixed51_equal(statuses, binding["status_fields"]),
           "Exact source/status qualification projection")
    B.need(B.identity(fixed51_json(value)) == binding["canonical_json_identity"],
           "Complete typed JSON value remains literal, with order-independent keys")
    return {"source_identity_rows": sources, "recorded_status_fields": statuses,
            "complete_nested_identity_fields": complete, "incomplete_identity_fields": [],
            "historical_qualification": binding["historical_qualification"],
            "external_payloads_rehashed": False, "source_or_object_execution": False,
            "current_compilation_claimed": False, "separate_official_object_checker_executed_here": False,
            "recorded_external_checker_claims_verified_here": False,
            "native_acceptance": False, "canonical_module_verified": False,
            "runtime_authority_granted": False, "proof_promotion": False,
            "native_invocations": 0, "current_official_replay_credit": 0}


def inspect_fixed51(name, value, rows, *, root, validator_role=None):
    original_role = validator_role or name
    prior_roles = {role for row in list(bindings().values()) + list(B.bindings().values())
                   for role in row["original_roles"]}
    if original_role in prior_roles:
        return None
    table = fixed51_bindings()
    candidates = [row for row in table.values() if original_role in row["original_roles"]]
    known_schema = type(value) is dict and value.get("schema") in FIXED51_SCHEMAS
    if not candidates and not known_schema:
        return None
    scope = "exact fixed51 original JSON and qualified historical metadata; no current verification authority"
    try:
        B.need(B.safe_path(original_role) and candidates, "Exact fixed51 original validator role required")
        maximum = max(row["identity"]["bytes"] for row in candidates)
        raw = B.read_regular(root, name, maximum)
        observed = B.identity(raw)
        selected = [row for row in candidates if fixed51_equal(row["identity"], observed)]
        B.need(len(selected) == 1, "Complete fixed51 original bytes and role differ")
        binding = selected[0]
        B.need(fixed51_equal(json.loads(raw), value), "Typed parsed value differs from complete original bytes")
        metadata = verify_fixed51_metadata(value, binding)
        rows.append({"manifest": name, "declared_path": original_role, "resolved_path": name,
                     "role": "fixed51-original-manifest-byte-custody", "status": "verified",
                     "expected_sha256": observed["sha256"], "actual_sha256": observed["sha256"],
                     "expected_git_blob_sha1": observed["git_blob"], "actual_git_blob_sha1": observed["git_blob"],
                     "expected_bytes": observed["bytes"], "bytes": observed["bytes"],
                     "current_compilation_claimed": False, "native_acceptance": False})
        return {"path": name, "original_validator_path": original_role, "schema": scope, "status": "inspected",
                "original_schema": binding["schema"], "original_manifest_identity": observed,
                "recorded_manifest_status": binding["recorded_status"], **metadata,
                "note": "Complete original metadata only. Copied-provider, original source/type and original external checker claims retain their recorded scope; none is newly executed or recredited. Guard19 remains disabled source preparation. Current canonical compilation, registry, official replay and preservation checks remain mandatory."}
    except (OSError, ValueError, TypeError, KeyError, IndexError, AttributeError, UnicodeError, RecursionError) as error:
        return {"path": name, "original_validator_path": original_role, "schema": scope,
                "status": "needs-schema-review", "errors": [str(error)], "native_invocations": 0,
                "proof_promotion": False, "native_acceptance": False, "current_official_replay_credit": 0}


# Additive fixed99 inspection. Prior tables, functions, dispatcher and 106 tests stay literal.
FIXED99_DATA_FILE = "fixed99_manifest_bindings.json"
FIXED99_DATA_PIN = {"bytes":464602,"sha256":"ab3511c86552af3ea3f78f3f2a7d23c07badd3d9c25c4c71d72037714a9f5d0e","git_blob":"08d7aed30883d6a57fa321840026206d40f53134"}
FIXED99_ORIGINAL_ROLES = {
    "research/checkpoints/494839-original-guard20/MANIFEST.json": "6575fc85469ed1da0cc00fe8b73d6fd84f1794b5",
    "research/checkpoints/494839-original-guard20/SELECTION.json": "d99a3caaa4b5d28b082fad385b909c93b6c02e26",
    "research/checkpoints/494839-original-guard21/MANIFEST.json": "5fb5f54858e7a730d3a2beec8b146d3bfad78827",
    "research/checkpoints/494839-original-guard21/SELECTION.json": "a9b68353d4453fdfbda58c8626f5390dbb17e05d",
    "research/checkpoints/494839-original-guard22/MANIFEST.json": "6b4f5ee1885bc884a8b31a63c8d3945877709c78",
    "research/checkpoints/494839-original-guard22/SELECTION.json": "21ea666e3e29b501528f29f3a6e443d8bf94d715",
    "research/checkpoints/494839-original-guard23/MANIFEST.json": "cf16e9e7bdb8afd5aa4c717c4d46fcea8b4fcdde",
    "research/checkpoints/494839-original-guard23/SELECTION.json": "50b85bd5d3d00f61cd0fe89ba8f3489fa34be176",
    "research/checkpoints/494839-original-guard23/inverses/MANIFEST.json": "35ebc25349022c7d416503ea2ec2e9e50f4ad67f",
    "research/checkpoints/494839-original-guard23/inverses/SELECTION.json": "d2d2c9af666084d76c08cc8499a67efd50cf1871",
    "research/checkpoints/494839-original-guard19/original-run-53021627327/raw/FRESH_CACHE_MANIFEST.json": "befcb66276893391590aa98261e4b4a38c7341e2",
    "research/checkpoints/494839-original-guard19/original-run-53021627327/raw/MANIFEST.json": "0f81db26307cb436ddbdbe6e12098df5e38a50a8",
    "research/checkpoints/494839-original-guard19/original-run-53021627327/raw/SELECTION.json": "4cb52fef9085890c2dfbf3bea1191f26281d15d7",
    "research/checkpoints/494839-original-guard20-result/original/control_evidence/FRESH_CACHE_MANIFEST.json": "15c7d7527dc60498ce8a2d8a12071a938ca0a0e8",
    "research/checkpoints/494839-original-guard20-result/original/control_evidence/MANIFEST.json": "6575fc85469ed1da0cc00fe8b73d6fd84f1794b5",
    "research/checkpoints/494839-original-guard20-result/original/control_evidence/SELECTION.json": "d99a3caaa4b5d28b082fad385b909c93b6c02e26",
    "research/checkpoints/494839-original-guard21-result/original/control_evidence/FRESH_CACHE_MANIFEST.json": "0d1684362fd887acf4a2005f89eab7c0fa12f1a2",
    "research/checkpoints/494839-original-guard21-result/original/control_evidence/MANIFEST.json": "5fb5f54858e7a730d3a2beec8b146d3bfad78827",
    "research/checkpoints/494839-original-guard21-result/original/control_evidence/SELECTION.json": "a9b68353d4453fdfbda58c8626f5390dbb17e05d",
    "research/checkpoints/494839-original-guard19/original-run-53021627327/raw/control_evidence/FRESH_CACHE_MANIFEST.json": "befcb66276893391590aa98261e4b4a38c7341e2",
    "research/checkpoints/494839-original-guard19/original-run-53021627327/raw/control_evidence/MANIFEST.json": "0f81db26307cb436ddbdbe6e12098df5e38a50a8",
    "research/checkpoints/494839-original-guard19/original-run-53021627327/raw/control_evidence/SELECTION.json": "4cb52fef9085890c2dfbf3bea1191f26281d15d7",
    "research/checkpoints/494839-original-guard22/results/emitted/control_evidence/FRESH_CACHE_MANIFEST.json": "50f8c9dbff57a09ab8756b4f9c7acad3390eb2b6",
    "research/checkpoints/494839-original-guard22/results/emitted/control_evidence/MANIFEST.json": "6b4f5ee1885bc884a8b31a63c8d3945877709c78",
    "research/checkpoints/494839-original-guard22/results/emitted/control_evidence/SELECTION.json": "21ea666e3e29b501528f29f3a6e443d8bf94d715",
    "research/checkpoints/494839-cp586/disabled/SELECTION.json": "21ea666e3e29b501528f29f3a6e443d8bf94d715",
    "research/checkpoints/494839-cp586/disabled/MANIFEST.json": "6b4f5ee1885bc884a8b31a63c8d3945877709c78"
}
FIXED99_BODY_PINS = {
    "befcb66276893391590aa98261e4b4a38c7341e2": {
        "bytes": 864659,
        "sha256": "bc8e4cbc9fe8789278998baf12d637df24b44d29610467cfd77b53d9fe0a180a",
        "git_blob": "befcb66276893391590aa98261e4b4a38c7341e2"
    },
    "6575fc85469ed1da0cc00fe8b73d6fd84f1794b5": {
        "bytes": 64290,
        "sha256": "c9c88c3ff21d9f3e7f1f3fb54df78731c54b9c5e35eb351e187e2999e48a250a",
        "git_blob": "6575fc85469ed1da0cc00fe8b73d6fd84f1794b5"
    },
    "d99a3caaa4b5d28b082fad385b909c93b6c02e26": {
        "bytes": 64170,
        "sha256": "1ad8eb6cab02248a0acd1a905c5763dfbf60c8221ba3a9c65aaeb7a36392bb4e",
        "git_blob": "d99a3caaa4b5d28b082fad385b909c93b6c02e26"
    },
    "15c7d7527dc60498ce8a2d8a12071a938ca0a0e8": {
        "bytes": 257104,
        "sha256": "acdaf01dcc6215195c4625c73cc049ab8af97e8bdbb409d048adcb0a7c0b9c22",
        "git_blob": "15c7d7527dc60498ce8a2d8a12071a938ca0a0e8"
    },
    "5fb5f54858e7a730d3a2beec8b146d3bfad78827": {
        "bytes": 39171,
        "sha256": "862c1ac97d060a60983985e121a397e250cae6546fff2f9410f15659f4ea5825",
        "git_blob": "5fb5f54858e7a730d3a2beec8b146d3bfad78827"
    },
    "a9b68353d4453fdfbda58c8626f5390dbb17e05d": {
        "bytes": 39052,
        "sha256": "67f8a384fffdb2a839ecc637c37b46f7eeabcb8f578ff8e36a91c6cd4efe3277",
        "git_blob": "a9b68353d4453fdfbda58c8626f5390dbb17e05d"
    },
    "0d1684362fd887acf4a2005f89eab7c0fa12f1a2": {
        "bytes": 150185,
        "sha256": "6147992740662b3af1ac269eedd4fbb1d56957fe86a8ab3a6c3e7113b97ac65a",
        "git_blob": "0d1684362fd887acf4a2005f89eab7c0fa12f1a2"
    },
    "6b4f5ee1885bc884a8b31a63c8d3945877709c78": {
        "bytes": 52016,
        "sha256": "b0db3bb82e52efed9335e0a7a6368101976171ed9793adb4c4c80cf0562890ba",
        "git_blob": "6b4f5ee1885bc884a8b31a63c8d3945877709c78"
    },
    "21ea666e3e29b501528f29f3a6e443d8bf94d715": {
        "bytes": 51897,
        "sha256": "aafce00372c657ee7d9ad0d255d788986234a8849403282a07514887ca1cec60",
        "git_blob": "21ea666e3e29b501528f29f3a6e443d8bf94d715"
    },
    "50f8c9dbff57a09ab8756b4f9c7acad3390eb2b6": {
        "bytes": 477327,
        "sha256": "0c170373ae79c3f8928eecbc633aa043ba3ade01c4df89df5a1046793f2decb8",
        "git_blob": "50f8c9dbff57a09ab8756b4f9c7acad3390eb2b6"
    },
    "cf16e9e7bdb8afd5aa4c717c4d46fcea8b4fcdde": {
        "bytes": 65788,
        "sha256": "f01c40a60fd19f51b3765a7402b57836eaa3368aadf3892641d45e6614fbdcb7",
        "git_blob": "cf16e9e7bdb8afd5aa4c717c4d46fcea8b4fcdde"
    },
    "50b85bd5d3d00f61cd0fe89ba8f3489fa34be176": {
        "bytes": 65670,
        "sha256": "c13bc6396c2c141905f4339f17a735de4036e0d65be875a2ccf4285b2c907264",
        "git_blob": "50b85bd5d3d00f61cd0fe89ba8f3489fa34be176"
    },
    "0f81db26307cb436ddbdbe6e12098df5e38a50a8": {
        "bytes": 73916,
        "sha256": "eef7bcc38e9d2acbb3e383fc432f7ffd37bc6b9d77f026edcb9ab1f50702a344",
        "git_blob": "0f81db26307cb436ddbdbe6e12098df5e38a50a8"
    },
    "4cb52fef9085890c2dfbf3bea1191f26281d15d7": {
        "bytes": 73797,
        "sha256": "d03b899806e2ee4d9d4e9efbe059da77020ce9de567214e8682b3905d61ba5ed",
        "git_blob": "4cb52fef9085890c2dfbf3bea1191f26281d15d7"
    },
    "35ebc25349022c7d416503ea2ec2e9e50f4ad67f": {
        "bytes": 127063,
        "sha256": "f4ff84502947c930421acc34a1e4a2fa1f3395707094e6aa67baae73923d5d23",
        "git_blob": "35ebc25349022c7d416503ea2ec2e9e50f4ad67f"
    },
    "d2d2c9af666084d76c08cc8499a67efd50cf1871": {
        "bytes": 126803,
        "sha256": "5fbc1714a16179ebc471a3b8adef1105ad64af6759f78d37aec4b8dc88a6b9b7",
        "git_blob": "d2d2c9af666084d76c08cc8499a67efd50cf1871"
    }
}
FIXED99_EXCLUSIVE_SCHEMAS = [
    "P196_GUARD23_WHOLE_DATA_INVERSE_V1",
    "P196_ORIGINAL_GUARD19_FRESH_CACHE_V1",
    "P196_ORIGINAL_GUARD20_EXACT_SELECTION_V1",
    "P196_ORIGINAL_GUARD20_FRESH_CACHE_V1",
    "P196_ORIGINAL_GUARD20_NATIVE_MANIFEST_V1",
    "P196_ORIGINAL_GUARD21_EXACT_SELECTION_V1",
    "P196_ORIGINAL_GUARD21_FRESH_CACHE_V1",
    "P196_ORIGINAL_GUARD21_NATIVE_MANIFEST_V1",
    "P196_ORIGINAL_GUARD22_EXACT_SELECTION_V1",
    "P196_ORIGINAL_GUARD22_FRESH_CACHE_V1",
    "P196_ORIGINAL_GUARD22_NATIVE_MANIFEST_V1",
    "P196_ORIGINAL_GUARD23_EXACT_SELECTION_V1",
    "P196_ORIGINAL_GUARD23_NATIVE_MANIFEST_V1"
]
_FIXED99_BINDINGS = None


def fixed99_bindings():
    global _FIXED99_BINDINGS
    if _FIXED99_BINDINGS is None:
        B.need(type(FIXED99_DATA_PIN) is dict, "Fixed99 canonical path selection is not bound")
        pin = B.content_pin(FIXED99_DATA_PIN)
        B.need(0 < pin["bytes"] <= MAX_TABLE, "Unchanged complete sidecar size limit")
        raw = B.read_regular(Path(__file__).resolve().parent, FIXED99_DATA_FILE, MAX_TABLE)
        B.need(fixed51_equal(B.identity(raw), pin), "Exact complete fixed99 sidecar changed")
        table = json.loads(raw)
        B.need(type(table) is dict and set(table) == set(FIXED99_BODY_PINS),
               "Exact selected fixed99 body domain")
        prior_tables = list(B.bindings().values()) + list(bindings().values()) + list(fixed51_bindings().values())
        prior_roles = {role for row in prior_tables for role in row["original_roles"]}
        all_roles = {}
        current_paths = {}
        for blob, row in table.items():
            B.need(type(row) is dict and fixed51_equal(B.content_pin(row["identity"]), FIXED99_BODY_PINS[blob])
                   and 0 < row["identity"]["bytes"] <= MAX_BODY and B.safe_path(row["canonical_path"]),
                   "Exact original bytes and explicitly selected canonical path")
            selected = row["original_roles"]
            B.need(type(selected) is list and selected and len(selected) == len(set(selected))
                   and all(B.safe_path(role) for role in selected), "Exact fixed99 original-role list")
            for role in selected:
                B.need(role not in all_roles and role not in prior_roles
                       and FIXED99_ORIGINAL_ROLES.get(role) == blob,
                       "New role cannot replace an old inspector or select a different whole body")
                all_roles[role] = blob
            path = row["canonical_path"]
            B.need(path not in current_paths, "One exact canonical body owner per sidecar row")
            current_paths[path] = blob
            for prior in prior_tables:
                if prior["canonical_path"] == path:
                    B.need(fixed51_equal(prior["identity"], row["identity"]),
                           "A retained existing canonical path cannot change its payload")
            B.need(type(row["schema"]) is str and row["schema"] in FIXED99_EXCLUSIVE_SCHEMAS
                   + FIXED51_SCHEMAS[2:] and type(row["top_level_keys"]) is list
                   and all(type(key) is str for key in row["top_level_keys"])
                   and row["top_level_keys"] == sorted(set(row["top_level_keys"]))
                   and integer(row["complete_nested_identity_fields"])
                   and row["incomplete_identity_fields"] == [],
                   "Exact finite fixed99 schema and typed metadata projection")
            B.content_pin(row["canonical_json_identity"])
            B.need(type(row["primary_source_rows"]) is list and type(row["status_fields"]) is list
                   and type(row["historical_qualification"]) is dict and type(row["constraints"]) is dict,
                   "Complete fixed99 source/status/constraint projection")
        B.need(all_roles == FIXED99_ORIGINAL_ROLES, "Every selected original role is represented once")
        _FIXED99_BINDINGS = table
    return _FIXED99_BINDINGS


def fixed99_primary_sources(value):
    if value["schema"] == "P196_GUARD23_WHOLE_DATA_INVERSE_V1":
        operation = value["operations"][0]
        return [dict(row, kind="inverse-before/" + row["kind"])
                for row in fixed99_primary_sources(json.loads(operation["before"]))] + [
                    dict(row, kind="inverse-after/" + row["kind"])
                    for row in fixed99_primary_sources(json.loads(operation["after"]))]
    if "build_order" in value:
        selected = [(row, "planned-new-source") for row in value["build_order"]]
    else:
        selected = [(row, "copied-external-original-object" if row["kind"] == "ROOT361_ORIGINAL_NAMED_AUDITS"
                     else "copied-native-original-object") for row in value["restored_rows"]]
        selected += [({"module": row["module"], "source": row["fresh"]["source"],
                       "status": row["fresh"]["origin"]}, "recorded-fresh-object")
                     for row in value["verified_new_guard_objects"]]
    return [{"kind": kind, "module": row["module"], "source": B.content_pin(row["source"]),
             "relative_source": row.get("relative_source"),
             "ordered_audits": row.get("audits", row.get("ordered_public_audits", row.get("ordered_audits", []))),
             "recorded_status": row.get("status", row.get("scope"))}
            for row, kind in selected]


def verify_fixed99_control(value, binding):
    constraints = binding["constraints"]
    generation = constraints["generation"]
    B.need(type(generation) is int and generation in (20, 21, 22, 23),
           "Exact additional Guard control generation")
    prefix = "P196_ORIGINAL_GUARD" + str(generation)
    B.need(value["schema"] in (prefix + "_NATIVE_MANIFEST_V1", prefix + "_EXACT_SELECTION_V1"),
           "Control and selection remain exact distinct schemas")
    if value["schema"].endswith("_EXACT_SELECTION_V1"):
        status = {20: "FIXED_SIX_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY",
                  21: "FIXED_FOUR_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY",
                  22: "FIXED_FIVE_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY",
                  23: "FIXED_SEVEN_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY"}[generation]
        B.need(value["status"] == status, "Disabled original selection is not a result or grant")
    else:
        B.need(fixed51_equal(B.content_pin(value["selection"]), constraints["selection_identity"]),
               "Exact whole original selection identity")
    common = {key: child for key, child in value.items() if key not in {"schema", "selection", "status"}}
    B.need(fixed51_equal(B.identity(fixed51_json(common)), constraints["common_identity"]),
           "Complete manifest/selection common projection")
    scope = ("SEVEN_FIRST_NATIVE_SOURCES_WITH_EXACT_PUBLIC_TYPES_AND_38_ORIGINAL_QUALIFIED_PROVIDER_COPIES"
             if generation == 23 else "ACTUAL_LEAN_SOURCE_COMPILATION_ORDERED_AXIOMS_AND_IMPORTED_TYPES")
    B.need(value["result_scope"] == scope and value["separate_official_object_checker"] is False
           and value["automatic_retry_allowed"] is False and fixed51_equal(value["limits"], GUARD_LIMITS),
           "Original limits, declared type scope and no separate checker remain literal")
    B.need(value["task"] == "root494839-original-guard" + str(generation)
           and value["checkpoint_root"] == "research/checkpoints/494839-original-guard" + str(generation)
           and value["activation_path"] == value["checkpoint_root"] + "/ACTIVATE.json"
           and value["workflow_path"] == ".github/workflows/research-494839-original-guard"
           + str(generation) + "-once.yml", "Original task/path fields are historical data only")
    selected = value["build_order"]
    count = {20: 6, 21: 4, 22: 5, 23: 7}[generation]
    B.need(type(selected) is list and len(selected) == count
           and [row["index"] for row in selected] == list(range(count))
           and [row["new_subject_index"] for row in selected] == list(range(count))
           and all(type(row["index"]) is int and type(row["new_subject_index"]) is int for row in selected)
           and len({row["module"] for row in selected}) == count,
           "Complete ordered planned source domain")
    B.need(fixed51_equal([row["status"] for row in selected], constraints["planned_statuses"])
           and fixed51_equal([row["literal_ordered_audits"] for row in selected],
                             constraints["planned_literal_audits"]),
           "Original uncompiled/repair statuses and literal audit spelling cannot change")
    for row in selected:
        B.need(B.module(row["module"]) and row["relative_source"] == row["module"].replace(".", "/") + ".lean"
               and row["role"] == "new_guard_source" and row["partition"] == "new_original_proof"
               and row["evidence_kind"] == "LEAN_THEOREM_AND_DEFINITION_SOURCE"
               and B.strings(row["imports"]) and B.strings(row["options"])
               and B.strings(row["audits"]) and B.strings(row["literal_ordered_audits"])
               and type(row["audit_namespace"]) is str,
               "Exact planned original source/driver metadata")
        B.content_pin(row["source"])
        audit_descriptor(row["public_type_audit"])
        B.need(integer(row["public_type_count"])
               and row["public_type_count"] == row["public_type_audit"]["public_type_count"]
               and fixed51_equal(row["public_type_audit"]["audits"], row["audits"])
               and fixed51_equal(row["public_type_audit"]["literal_ordered_audits"], row["audits"]),
               "Exact imported public-type count and ordered labels")
    counts = value["counts"]
    B.need(type(counts) is dict and all(integer(number) for number in counts.values())
           and fixed51_equal(counts, constraints["counts"]),
           "Every original finite count retains its integer type and exact value")
    B.need(counts["new_guard_sources"] == counts["source_processes_max"]
           == counts["imported_type_audits_max"] == count
           and counts["source_bytes"] == sum(row["source"]["bytes"] for row in selected)
           and counts["driver_bytes"] == sum(row["public_type_audit"]["source"]["bytes"] for row in selected)
           and counts["new_public_types"] == sum(row["public_type_count"] for row in selected)
           and counts["total_source_ordered_axioms"] == sum(len(row["audits"]) for row in selected)
           and counts["restored_qualified_objects"] == counts["native_qualified_objects"]
           + counts["external_original_objects"]
           and counts["restored_object_bytes"] == counts["native_object_bytes"] + counts["external_object_bytes"],
           "Complete original planned work/provider arithmetic")
    zero_fields(counts, ("external_new_full_public_type_credit", "dependency_cache_sources",
                        "bounded_computational_sources", "quarantined_objects",
                        "quarantined_type_audits", "old_source_or_type_replays"),
                "Historical preparation cannot grant prior-provider work or full-type credit")
    expected_audits = {row["module"]: row["public_type_audit"] for row in selected}
    B.need(fixed51_equal(value["public_type_audits_by_module"], expected_audits),
           "Complete keyed driver/source correspondence")
    if generation != 23:
        B.need(fixed51_equal(value["new_source_public_type_audits"],
                             [row["public_type_audit"] for row in selected]),
               "Complete ordered original imported-type descriptor list")
    else:
        B.need("new_source_public_type_audits" not in value, "Original Guard23 absent field stays absent")
    subjects = value["source_reviews"]["subjects"]
    B.need(type(subjects) is list and len(subjects) == count, "Every original source review stays bound")
    for row, subject in zip(selected, subjects):
        B.need(all(fixed51_equal(row[key], subject[key]) for key in
                   ("module", "source", "author_api", "independent_peer",
                    "source_authority_binding", "driver_authority")),
               "Exact source/API/peer/driver review joins")
    B.need(fixed51_equal(B.identity(fixed51_json(value["runtime"])), constraints["runtime_identity"]),
           "Whole original runtime metadata identity")
    if generation in (22, 23):
        B.need(counts["restored_qualified_objects"] == counts["saved_git_objects"] + counts["first_carrier_objects"]
               and counts["restored_object_bytes"] == counts["saved_git_object_bytes"]
               + counts["first_carrier_object_bytes"]
               and counts["new_external_archive_acquisitions"] == counts["first_carrier_objects"],
               "Saved carriers and first-copy requirements remain separate")
    if generation == 22:
        pool = value["global_pool_accounting"]
        B.need(all(integer(pool[key]) for key in ("available_current_provider_count", "required_prior_object_count",
               "omitted_available_current", "historical_qualified_omissions_retained", "omitted_qualified_objects"))
               and pool["available_current_provider_count"] == 50 and pool["required_prior_object_count"] == 48
               and pool["omitted_available_current"] == 2 and pool["historical_qualified_omissions_retained"] == 48
               and pool["omitted_qualified_objects"] == 50 and len(pool["unselected_current_native_objects"]) == 2,
               "Original omitted Guard21 objects are retained without becoming current inputs")
    if generation == 23:
        owner = value["owner_freeze"]
        B.need(owner["root_rechecks_first_native_ownership_before_activation"] is True
               and owner["activation_and_endpoints_owner"] == "Root only"
               and owner["source_status"] == "All seven exact source identities remain uncompiled by this preparation."
               and all(row["status"] == "FRESH_NEW_SOURCE_UNCOMPILED" for row in selected),
               "Original conditional ownership remains inert metadata, never a present grant")
        B.content_pin(owner["saved_bounded_ownership_read"])


def fixed99_provider_rows(rows):
    B.need(type(rows) is list and len(rows) == len({row["module"] for row in rows}),
           "Unique complete original provider rows")
    for row in rows:
        B.need(type(row) is dict and B.module(row["module"]), "Exact original provider module")
        B.content_pin(row["source"])
        B.content_pin(row["object"])


def fixed99_copy_only_row(row):
    B.need(row["schema"] == "P196_GUARD22_COPY_ONLY_CARRIER_IMPORT_RECEIPT_V1"
           and row["status"] == "EXACT_ORIGINAL_QUALIFIED_OBJECT_COPIED_AFTER_FIRST_CARRIER_VERIFICATION"
           and row["kind"] == "ROOT361_ORIGINAL_NAMED_AUDITS"
           and row["verification_scope"] == "PUBLIC_THEOREM_AUDITS"
           and row["proof_claim"] == "EXACT_ORDERED_AUDITED_THEOREMS_ONLY"
           and B.strings(row["original_named_audits"]),
           "Original first-copy receipt retains named-theorem scope only")
    zero_fields(row, ("existing_guard_1_through_21_endpoint_rereads", "imported_type_audit_invocations",
                     "new_full_public_type_credit", "official_checker_invocations",
                     "original_full_public_type_credit", "provider_compiler_invocations",
                     "source_compiler_invocations"), "First-copy metadata is not a current native/checker invocation")
    B.need(type(row["new_external_archive_acquisitions"]) is int
           and row["new_external_archive_acquisitions"] == 1 and row["historical_records_unchanged"] is True
           and row["new_object_cloud_bytes_must_be_emitted"] is True
           and B.safe_path(row["retained_object_path"]) and B.safe_path(row["retained_source_path"]),
           "One historical first-copy acquisition does not authorize another")
    for key in ("exact_original_inner_archive", "exact_original_outer_archive",
                "original_adoption", "original_receipt"):
        B.content_pin(row[key])


def verify_fixed99_cache(value, binding):
    constraints = binding["constraints"]
    generation = constraints["generation"]
    B.need(type(generation) is int and generation in (19, 20, 21, 22)
           and value["schema"] == "P196_ORIGINAL_GUARD" + str(generation) + "_FRESH_CACHE_V1",
           "Exact additional original-cache schema")
    scalar_fields = {key: child for key, child in value.items() if type(child) in (int, bool, float)}
    B.need(fixed51_equal(scalar_fields, constraints["scalar_fields"]),
           "All original cache scalar fields retain exact JSON types")
    zero_fields(value, ("dependency_compiler_invocations", "restored_provider_compiler_invocations",
                       "historical_registry_or_ledger_writes", "old_archive_downloads",
                       "old_original_endpoint_requests", "prior_passed_type_audit_reexecutions",
                       "quarantined_original_objects_copied", "quarantined_original_proof_recompilations",
                       "root361_new_full_public_type_audits"),
                "Historical copy cannot authorize new compilation, endpoint or registry work")
    B.need(value["rows"] == [] and value["global_prior_qualification_scope_unchanged"] is True,
           "Historical copied scopes remain unchanged")
    restored, native, external = value["restored_rows"], value["native_restored_rows"], value["root361_restored_rows"]
    for rows in (restored, native, external):
        fixed99_provider_rows(rows)
    B.need(fixed51_equal([row["module"] for row in restored], constraints["restored_order"])
           and fixed51_equal([row["module"] for row in native], constraints["native_order"])
           and fixed51_equal([row["module"] for row in external], constraints["external_order"]),
           "All original provider list orders are literal, including interleaved histories")
    by_module = {row["module"]: row for row in native + external}
    B.need(len(by_module) == len(native) + len(external) == len(restored)
           and fixed51_equal({row["module"]: row for row in restored}, by_module),
           "Complete native/external typed partition without reordering the original list")
    B.need(len(restored) == value["copied_dependency_count"] == value["prior_ready_object_count"]
           and len(native) == value["native_objects_copied"]
           and len(external) == value["root361_objects_copied"]
           and sum(row["object"]["bytes"] for row in restored) == value["required_prior_object_bytes"]
           and sum(row["object"]["bytes"] for row in native) == constraints["native_object_bytes"]
           and sum(row["object"]["bytes"] for row in external) == constraints["external_object_bytes"],
           "Original copied object census and bytes")
    B.need(fixed51_equal([B.identity(fixed51_json(row)) for row in restored], constraints["restored_row_pins"]),
           "Every complete original provider qualification and locator stays literal")
    first_copies = value.get("first_carrier_import_rows", [])
    first_modules = {row["module"] for row in first_copies}
    for row in restored:
        if row["module"] in first_modules:
            fixed99_copy_only_row(row)
            continue
        B.need(row["status"] == "RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT"
               and row["original_qualification_scope_unchanged"] is True,
               "Copied prior qualification is not a fresh source result")
        zero_fields(row, ("historical_registry_or_ledger_writes", "imported_type_audit_invocations",
                         "new_full_public_type_credit", "old_archive_downloads", "original_endpoint_requests",
                         "provider_compiler_invocations", "source_compiler_invocations"),
                    "Original prior-provider copy retains zero execution counters")
        carrier = row["retained_carrier"]
        B.need(fixed51_equal(B.content_pin(carrier["object"]), B.content_pin(row["object"]))
               and B.safe_path(carrier["retained_path"]), "Exact prior carrier/object correspondence")
        B.content_pin(carrier["payload"])
        if carrier["kind"] == "EXACT_RAW_GIT_OBJECT":
            B.need(fixed51_equal(B.content_pin(carrier["payload"]), B.content_pin(row["object"])),
                   "Raw object carrier is byte-identical")
        else:
            B.need(carrier["kind"] == "EXACT_ZLIB_ORIGINAL_OBJECT" and carrier["algorithm"] == "zlib",
                   "Exact recorded compressed carrier format; no decompression is performed")
            B.content_pin(carrier["carrier_descriptor"])
        if generation != 19:
            for stem in ("original_qualification", "original_snapshot"):
                B.content_pin(row[stem + "_digest"])
                locator = row[stem + "_locator"]
                B.content_pin(locator["document"])
                B.need(type(locator["path"]) is list and locator["path"]
                       and all(type(x) is str and x or type(x) is int and x >= 0 for x in locator["path"]),
                       "Exact original digest locator retains typed string/index components")
        else:
            B.need(type(row["original_qualification"]) is dict and type(row["original_snapshot"]) is dict,
                   "Guard19 retains complete original qualification bodies")
    fresh = value["verified_new_guard_objects"]
    B.need(type(fresh) is list and len(fresh) == len({row["module"] for row in fresh})
           and not ({row["module"] for row in fresh} & set(by_module))
           and fixed51_equal([row["fresh"]["index"] for row in fresh], constraints["fresh_indices"])
           and all(type(row["fresh"]["index"]) is int for row in fresh),
           "Only exact successful original positions have recorded fresh objects")
    projection = []
    for row in fresh:
        entry = row["fresh"]
        B.need(B.module(row["module"]) and entry["origin"] == "ORIGINAL_GUARD" + str(generation) + "_SOURCE_BUILD",
               "Recorded original fresh-object origin")
        projection.append({"module": row["module"], "source": B.content_pin(entry["source"]),
                           "object": B.content_pin(entry["object"]), "index": entry["index"],
                           "origin": entry["origin"]})
    B.need(fixed51_equal(projection, constraints["fresh_source_objects"])
           and sum(row["fresh"]["object"]["bytes"] for row in fresh) == constraints["fresh_object_bytes"],
           "Exact original source versions and objects; rejected variants cannot substitute")
    if generation != 19:
        B.need(value["available_current_provider_count"] == value["copied_dependency_count"]
               + value["omitted_available_current"]
               and value["omitted_qualified_objects"] == value["historical_qualified_omissions_retained"]
               + value["omitted_available_current"], "Original local selection does not erase omitted qualifications")
    if generation == 22:
        B.need(len(first_copies) == value["first_carrier_objects_copied"] == 3
               and len(value["saved_git_restored_rows"]) == value["saved_git_objects_copied"] == 45
               and fixed51_equal(restored, value["saved_git_restored_rows"] + first_copies)
               and fixed51_equal(external[-3:], first_copies)
               and value["root361_saved_objects_copied"] == 21,
               "Complete saved-object and first-carrier split")
        counters = value["copy_only_carrier_import_counts"]
        zero_fields(counters, ("existing_guard_1_through_21_endpoint_rereads", "imported_type_audit_invocations",
                              "new_full_public_type_credit", "official_checker_invocations",
                              "provider_compiler_invocations", "refs_written", "source_compiler_invocations"),
                    "The original carrier import gave no new proof or official-checker credit")
        B.need(all(type(counters[key]) is int and counters[key] == 3 for key in
                   ("artifact_metadata_requests", "artifact_redirect_requests", "bounded_public_download_attempts",
                    "new_external_archive_acquisition_attempts", "new_external_archive_acquisitions",
                    "providers_installed")), "Exactly three original first-copy acquisitions")
        B.content_pin(value["copy_only_carrier_import_result"]["pin"])
    else:
        B.need("first_carrier_import_rows" not in value, "No first-copy receipt is invented in earlier caches")


def verify_fixed99_inverse(value, binding, table):
    constraints = binding["constraints"]
    B.need(value["schema"] == "P196_GUARD23_WHOLE_DATA_INVERSE_V1"
           and value["role"] == constraints["role"] and value["role"] in ("manifest", "selection")
           and value["coordinate_system"] == "UTF16 offsets in the sequential intermediate text"
           and value["scope"] == "Complete original Guard22 data retained; one exact whole-region replacement. No source or native execution.",
           "Exact historical Guard23 data inverse scope")
    operations = value["operations"]
    B.need(type(operations) is list and len(operations) == 1 and type(operations[0]) is dict
           and set(operations[0]) == {"start_utf16", "before", "after"},
           "Exactly one complete inverse region, with no hidden operation")
    operation = operations[0]
    B.need(type(operation["start_utf16"]) is int and operation["start_utf16"] == 0
           and type(operation["before"]) is str and type(operation["after"]) is str,
           "Whole-region offset and complete UTF8 before/after texts")
    before_raw, after_raw = operation["before"].encode("utf-8"), operation["after"].encode("utf-8")
    before_pin, after_pin = B.content_pin(value["before"]), B.content_pin(value["after"])
    B.need(len(before_raw) <= MAX_BODY and len(after_raw) <= MAX_BODY
           and fixed51_equal(before_pin, constraints["before"]) and fixed51_equal(after_pin, constraints["after"])
           and fixed51_equal(B.identity(before_raw), before_pin)
           and fixed51_equal(B.identity(after_raw), after_pin),
           "Complete original before/after identities, including final newlines")
    old_text = operation["before"].encode("utf-16-le")
    new_text = operation["after"].encode("utf-16-le")
    start = operation["start_utf16"] * 2
    forward = old_text[:start] + new_text + old_text[start + len(old_text):]
    reverse = new_text[:start] + old_text + new_text[start + len(new_text):]
    B.need(forward == new_text and reverse == old_text
           and forward.decode("utf-16-le").encode("utf-8") == after_raw
           and reverse.decode("utf-16-le").encode("utf-8") == before_raw,
           "Exact full UTF16 forward and reverse reconstruct both original UTF8 bodies")
    before, after = json.loads(before_raw), json.loads(after_raw)
    suffix = "_NATIVE_MANIFEST_V1" if value["role"] == "manifest" else "_EXACT_SELECTION_V1"
    B.need(before["schema"] == "P196_ORIGINAL_GUARD22" + suffix
           and after["schema"] == "P196_ORIGINAL_GUARD23" + suffix,
           "Inverse cannot cross original roles or invent an accepted-source transition")
    for parsed, pin in ((before, before_pin), (after, after_pin)):
        child = table[pin["git_blob"]]
        B.need(fixed51_equal(child["identity"], pin)
               and fixed51_equal(B.identity(fixed51_json(parsed)), child["canonical_json_identity"]),
               "Embedded original text joins the separate whole-body binding")
        verify_fixed99_control(parsed, child)


def verify_fixed99_metadata(value, binding, table):
    B.need(type(value) is dict and value.get("schema") == binding["schema"]
           and sorted(value) == binding["top_level_keys"]
           and fixed51_equal(value.get("status", value.get("result_scope")), binding["recorded_status"]),
           "Exact fixed99 schema, complete key domain and original status")
    blob = binding["identity"]["git_blob"]
    if blob in FIXED51_BLOBS[2:]:
        prior = fixed51_bindings()[blob]
        B.need(fixed51_equal(binding["identity"], prior["identity"])
               and fixed51_equal(binding["canonical_json_identity"], prior["canonical_json_identity"]),
               "Copied Guard19 roles reuse the literal prior body, not a later outcome")
        verify_fixed51_guard19(value)
        sources = fixed51_primary_sources(value)
    elif value["schema"] == "P196_GUARD23_WHOLE_DATA_INVERSE_V1":
        verify_fixed99_inverse(value, binding, table)
        sources = fixed99_primary_sources(value)
    elif value["schema"].endswith("_FRESH_CACHE_V1"):
        verify_fixed99_cache(value, binding)
        sources = fixed99_primary_sources(value)
    else:
        verify_fixed99_control(value, binding)
        sources = fixed99_primary_sources(value)
    complete, incomplete = nested_identities(value)
    statuses = B.status_fields(value)
    B.need(complete == binding["complete_nested_identity_fields"] and incomplete == []
           and binding["incomplete_identity_fields"] == [],
           "Every complete nested identity remains typed and no missing pin is invented")
    B.need(fixed51_equal(sources, binding["primary_source_rows"])
           and fixed51_equal(statuses, binding["status_fields"]),
           "Complete original source/status projections remain literal")
    B.need(fixed51_equal(B.identity(fixed51_json(value)), binding["canonical_json_identity"]),
           "Whole typed JSON including all original qualifiers remains exact")
    return {"source_identity_rows": sources, "recorded_status_fields": statuses,
            "complete_nested_identity_fields": complete, "incomplete_identity_fields": [],
            "historical_qualification": binding["historical_qualification"],
            "external_payloads_rehashed": False, "source_or_object_execution": False,
            "current_compilation_claimed": False, "separate_official_object_checker_executed_here": False,
            "recorded_external_checker_claims_verified_here": False,
            "native_acceptance": False, "canonical_module_verified": False,
            "runtime_authority_granted": False, "proof_promotion": False,
            "native_invocations": 0, "current_official_replay_credit": 0}


def inspect_fixed99(name, value, rows, *, root, validator_role=None):
    original_role = validator_role or name
    known = type(value) is dict and value.get("schema") in FIXED99_EXCLUSIVE_SCHEMAS
    if original_role not in FIXED99_ORIGINAL_ROLES and not known:
        return None
    scope = "exact fixed99 original JSON and qualified historical metadata; no current verification authority"
    try:
        B.need(B.safe_path(original_role) and original_role in FIXED99_ORIGINAL_ROLES,
               "Exact new original role is required; schema recognition never grants admission")
        table = fixed99_bindings()
        binding = table[FIXED99_ORIGINAL_ROLES[original_role]]
        B.need(original_role in binding["original_roles"], "Original role and complete body must agree")
        raw = B.read_regular(root, name, binding["identity"]["bytes"])
        observed = B.identity(raw)
        B.need(fixed51_equal(observed, binding["identity"]), "Exact fixed99 whole original bytes differ")
        B.need(fixed51_equal(json.loads(raw), value),
               "Parsed fixed99 value differs from complete bytes or original JSON types")
        metadata = verify_fixed99_metadata(value, binding, table)
        rows.append({"manifest": name, "declared_path": original_role, "resolved_path": name,
                     "role": "fixed99-original-manifest-byte-custody", "status": "verified",
                     "expected_sha256": observed["sha256"], "actual_sha256": observed["sha256"],
                     "expected_git_blob_sha1": observed["git_blob"], "actual_git_blob_sha1": observed["git_blob"],
                     "expected_bytes": observed["bytes"], "bytes": observed["bytes"],
                     "current_compilation_claimed": False, "native_acceptance": False})
        return {"path": name, "original_validator_path": original_role, "schema": scope, "status": "inspected",
                "original_schema": binding["schema"], "original_manifest_identity": observed,
                "recorded_manifest_status": binding["recorded_status"], **metadata,
                "note": "Frozen source plans, copied providers, recorded source/type results and whole data inverses retain their separate original scopes. No cache restore, source execution, object checking or authority operation occurs. Guard23 stays disabled at this original cut. Current canonical compilation, registry, official replay and preservation gates remain mandatory."}
    except (OSError, ValueError, TypeError, KeyError, IndexError, AttributeError, UnicodeError, RecursionError) as error:
        return {"path": name, "original_validator_path": original_role, "schema": scope,
                "status": "needs-schema-review", "errors": [str(error)], "native_invocations": 0,
                "proof_promotion": False, "native_acceptance": False, "current_official_replay_credit": 0}


# Separate fixed99 FFBA/fixed-five entry. Delete this suffix for the whole Guard predecessor.
_fixed99_guard_inspect = inspect


def inspect(name, value, rows, *, root, validator_role=None):
    from audit_fixed99_ffba_manifests import inspect as inspect_fixed99_ffba
    observed = inspect_fixed99_ffba(name, value, rows, root=root, validator_role=validator_role)
    if observed is not None:
        return observed
    return _fixed99_guard_inspect(name, value, rows, root=root, validator_role=validator_role)


# Additive fixed177 historical admission; the complete predecessor remains literal.
_fixed177_predecessor_inspect = inspect

def inspect(name, value, rows, *, root, validator_role=None):
    from audit_fixed177_manifests import inspect as inspect_fixed177
    observed = inspect_fixed177(name, value, rows, root=root, validator_role=validator_role)
    if observed is not None:
        return observed
    return _fixed177_predecessor_inspect(name, value, rows, root=root, validator_role=validator_role)
