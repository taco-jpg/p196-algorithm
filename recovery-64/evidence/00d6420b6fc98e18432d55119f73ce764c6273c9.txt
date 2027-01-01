"""Exact fixed99 FFBA and fixed-five historical metadata, without execution.

The preceding Guard adapter and its complete tests remain literal. Every accepted
body is authenticated at its selected canonical path and original role. Historical
frozen, prepared, failed and accepted outcomes do not authorize current execution.
"""
import json
import math
from pathlib import Path
import audit_fixed_original_manifests as B

DATA_FILE = "fixed99_ffba_manifest_bindings.json"
DATA_PIN = {"bytes":497451,"sha256":"84def7d205c6d0282b36e32fc8b4b6e6315fb9309f8073703479468c6684eece","git_blob":"0d88c0097174371a2625402531c00c564721c917"}
SELECTION_PIN = {"bytes":8517,"sha256":"21b02d414bb6e09c627ff717a42fb3037fcb42b47e9f451dd7e6ca13fa8fb625","git_blob":"b4ca9de05711773fe74cebb5d22eabdcab74c3cf"}
DEPENDENCY_PIN = {"bytes":31784,"sha256":"2191c6507114146162374487f3ac919bc00fae1c4a178107d61781c19145f9f1","git_blob":"a2b53bcf249a9f3125cd7a260808ca4e5b954ec7"}
MAX_BODY = 1270677
MAX_TABLE = 540582
MAX_NODES = 200000
MAX_DEPTH = 64
ROLE_BODIES = {
    "research/checkpoints/ffba-left-tail-verified52/root361-padded-repair04-zero-entry-continuation/MANIFEST.json": [
        "00b3736f5ea29bf84335c9ee0070d888d8232edb",
        "d2e83b6317e1e05f713fc01bd7aa2d72a5c1bff3"
    ],
    "research/checkpoints/ffba-left-tail-verified52/root361-seventeen-eighteen-port-artifact-only/MANIFEST.json": [
        "09f52d014888645f69898dd9b1555498e0dd6d6d"
    ],
    "research/checkpoints/ffba-left-tail-verified52/root361-global-rank-transport-zero-entry-continuation/MANIFEST.json": [
        "214ef619d1db0d0d9e310bcd450accd87818da82"
    ],
    "research/checkpoints/direct196-5c8c/root239/original-queue3/MANIFEST.json": [
        "258bd4a92def83f3e83361c725c19494a8a49bdc"
    ],
    "research/checkpoints/ffba-left-tail-verified52/root361-global-rank-transport-zero-entry-continuation/prepared-history/MANIFEST.json": [
        "3178b47921741d574c9a12c98cd0ba9d5976a014"
    ],
    "research/checkpoints/ffba-left-tail-verified52/root361-generic-nine-carry-membership-repair-artifact-only/prepared-history/MANIFEST.json": [
        "3e342ae5e288f92672d6b8c789e303a8d96193cd"
    ],
    "research/checkpoints/ffba-left-tail-verified52/root361-late-eighteen-audit-template-artifact-only/MANIFEST.json": [
        "818920f1fe04d922dc99b28eacb8dda3a60a6f62"
    ],
    "research/checkpoints/ffba-left-tail-verified52/root361-positive-heads-eighteen-head-nine-repair-artifact-only/MANIFEST.json": [
        "ab13f2faec88f486de781615b3ea628fed173577"
    ],
    "research/checkpoints/ffba-left-tail-verified52/root361-late-eighteen-selection-repair-artifact-only/MANIFEST.json": [
        "b08af0281b68eb6e4a1f743b6a88f8cb5429a4a4"
    ],
    "research/checkpoints/ffba-left-tail-verified52/root361-positive-heads-eighteen-head-nine-repair-artifact-only/history-superseded-two-target/MANIFEST.json": [
        "b0d99913c127394a8a95583ff3942da0939e11d9"
    ],
    "research/checkpoints/ffba-left-tail-verified52/root361-generic-nine-carry-membership-repair-artifact-only/MANIFEST.json": [
        "b5b879e8e33c67a3e4cce51c13ee4c9e6900d5ab"
    ],
    "research/checkpoints/ffba-left-tail-verified52/root361-head-nine-late-eighteen-composition-artifact-only/MANIFEST.json": [
        "d0e13ae39e9e9b21b2e2f194093b5f0af7d9d78e"
    ],
    "research/checkpoints/ffba-left-tail-verified52/root361-padded-repair04-zero-entry-continuation/prepared-history/MANIFEST.json": [
        "d2e83b6317e1e05f713fc01bd7aa2d72a5c1bff3"
    ],
    "research/checkpoints/ffba-left-tail-verified52/root361-seventeen-eighteen-port-artifact-only/prepared-history/MANIFEST.json": [
        "e17a2828ba1762198e041d6f11a81b50fc86c265"
    ],
    "research/checkpoints/ffba-left-tail-verified52/root361-positive-heads-eighteen-head-nine-repair-artifact-only/history-prepared/MANIFEST.json": [
        "fec67448975e3cb9f18ed2caaebfe6de7157a177"
    ],
    "research/checkpoints/ffba-left-tail-verified52/root361-actual-seventeen-six-source-artifact-only/MANIFEST.json": [
        "ffdc31fb5f62ffc2c36a86062d1438eafd0e714d"
    ]
}
SCHEMAS = (
    "FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1",
    "FFBA_PADDED_ZERO_ENTRY_CONTINUATION_MANIFEST_V1",
    "FFBA_TRANSPORT_ZERO_ENTRY_CONTINUATION_MANIFEST_V1",
    "P196_ROOT972_FIXED_FIVE_ORIGINAL_BLOB_MANIFEST_V1",
)
EXCLUSIVE_SCHEMAS = SCHEMAS[1:]
_BINDINGS = None


def integer(value, minimum=0, maximum=9007199254740991):
    return type(value) is int and minimum <= value <= maximum


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")


def equal(left, right):
    return canonical(left) == canonical(right)


def strict(raw):
    def pairs(items):
        value = {}
        for key, item in items:
            B.need(key not in value, "Duplicate original JSON key")
            value[key] = item
        return value
    def reject(value):
        raise ValueError("Nonfinite JSON constant: " + value)
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=reject)


def scan(value):
    nodes = 0
    depth_max = 0
    count = 0
    def visit(item, depth):
        nonlocal nodes, depth_max, count
        nodes += 1
        depth_max = max(depth_max, depth)
        B.need(nodes <= MAX_NODES and depth <= MAX_DEPTH, "Unchanged finite metadata traversal")
        if type(item) is dict:
            B.need(all(type(k) is str for k in item), "JSON metadata keys are strings")
            if "bytes" in item and "sha256" in item and any(k in item for k in B.PIN_KEYS):
                ids = [item[k] for k in B.PIN_KEYS if k in item]
                B.need(all(type(x) is str and B.digest(x, 40) for x in ids),
                       "All declared content identities retain string type")
                B.content_pin(item)
                count += 1
            for child in item.values():
                visit(child, depth + 1)
        elif type(item) is list:
            for child in item:
                visit(child, depth + 1)
        elif type(item) is float:
            B.need(math.isfinite(item), "Finite original elapsed-time value")
        elif type(item) is int:
            B.need(integer(item, -9007199254740991), "Exact finite JSON integer")
        else:
            B.need(item is None or type(item) in (bool, str), "JSON primitive metadata")
    visit(value, 0)
    return {"nodes": nodes, "maximum_depth": depth_max, "complete_identities": count}


def bindings():
    global _BINDINGS
    if _BINDINGS is None:
        directory = Path(__file__).resolve().parent
        dependency = B.read_regular(directory, "audit_fixed_original_manifests.py", DEPENDENCY_PIN["bytes"])
        B.need(equal(B.identity(dependency), DEPENDENCY_PIN), "Literal original byte reader dependency")
        raw = B.read_regular(directory, DATA_FILE, MAX_TABLE)
        B.need(equal(B.identity(raw), DATA_PIN), "Whole selected FFBA sidecar identity")
        table = strict(raw)
        B.need(type(table) is dict and len(table) == 16, "Exact sixteen-body sidecar")
        projection, roles, paths = {}, {}, set()
        fields = {"identity", "canonical_path", "original_roles", "schema", "recorded_status",
                  "kind", "top_level_keys", "field_identities", "complete_nested_identity_fields",
                  "metadata_nodes", "maximum_metadata_depth", "status_fields", "primary_sources",
                  "selection_shape", "counts", "historical_only"}
        for blob, row in table.items():
            B.need(type(blob) is str and B.digest(blob, 40) and type(row) is dict
                   and set(row) == fields, "Exact sidecar row field domain")
            pin = B.content_pin(row["identity"])
            B.need(pin["git_blob"] == blob and 0 < pin["bytes"] <= MAX_BODY
                   and B.safe_path(row["canonical_path"]) and row["canonical_path"] not in paths,
                   "Unique exact canonical body owner")
            selected = row["original_roles"]
            B.need(type(selected) is list and selected and len(selected) == len(set(selected))
                   and all(B.safe_path(p) for p in selected), "Exact original role list")
            for role in selected:
                roles.setdefault(role, []).append(blob)
            paths.add(row["canonical_path"])
            B.need(row["schema"] in SCHEMAS and type(row["recorded_status"]) is str
                   and row["historical_only"] is True
                   and row["kind"] in {"ffba-control", "fixed-five-custody"}
                   and row["selection_shape"] in {"array", "source_order", "fixed-five"},
                   "Typed schema, original status and historical-only boundary")
            B.need(type(row["top_level_keys"]) is list
                   and row["top_level_keys"] == sorted(set(row["top_level_keys"]))
                   and all(type(k) is str for k in row["top_level_keys"])
                   and type(row["field_identities"]) is dict
                   and set(row["field_identities"]) == set(row["top_level_keys"]),
                   "Complete top-level field projection")
            for identity in row["field_identities"].values():
                B.content_pin(identity)
            B.need(integer(row["complete_nested_identity_fields"])
                   and integer(row["metadata_nodes"], 1, MAX_NODES)
                   and integer(row["maximum_metadata_depth"], 0, MAX_DEPTH)
                   and type(row["status_fields"]) is list and type(row["primary_sources"]) is list
                   and type(row["counts"]) is dict, "Finite typed source/status census")
            projection[blob] = {k: row[k] for k in
                                ("identity", "canonical_path", "original_roles", "schema")}
        roles = {k: sorted(v) for k, v in roles.items()}
        B.need(equal(roles, ROLE_BODIES) and len(paths) == 16
               and sum(map(len, roles.values())) == 17,
               "Both versions of one original role and every exact destination are retained")
        B.need(equal(B.identity(canonical(projection)), SELECTION_PIN),
               "Selected original-role/body/path domain cannot be rebound")
        _BINDINGS = table
    return _BINDINGS


def primary_sources(value):
    if value["schema"].startswith("FFBA_"):
        selection = value["source_selection"]
        selected = selection if type(selection) is list else selection["source_order"]
        return [{"kind": "planned-or-qualified-historical-source", "module": row["module"],
                 "source": B.content_pin(row["source"]), "ordered_audits": row["ordered_audits"],
                 "predecessor": row.get("predecessor"), "source_review": row.get("source_review"),
                 "source_peer": row.get("source_peer"),
                 "original_native_disposition": row.get("original_native_disposition")}
                for row in selected]
    return [{"kind": "original-fixed-five-source", "index": row["index"],
             "module": row["module"], "source": B.content_pin(row["source"]),
             "full": B.content_pin(row["full"]), "imported": B.content_pin(row["imported"]),
             "events": row["events"],
             "recorded_outcome": value["original_links"]["leaf_outcomes"][i]["observed_aggregate_state"],
             "original_four_gate_accepted": value["original_links"]["leaf_outcomes"][i]["original_four_gate_accepted"],
             "object": value["original_links"]["leaf_outcomes"][i]["object"]}
            for i, row in enumerate(value["fixed_source_contracts"])]


def zero(value, keys, label):
    for key in keys:
        if key in value:
            B.need(type(value[key]) is int and value[key] == 0, label + ": " + key)


def selected_sources(value):
    selection = value["source_selection"]
    if type(selection) is list:
        return selection
    B.need(type(selection) is dict and set(selection) == {
        "imported_audit_vector", "inline_audit_vector", "native_entries_at_preparation",
        "selected_target_dependencies", "source_count", "source_order"},
        "Exact later FFBA source-order wrapper")
    ordered = selection["source_order"]
    B.need(type(ordered) is list and integer(selection["source_count"], 1, 6)
           and selection["source_count"] == len(ordered), "Exact finite planned source count")
    zero(selection, ("native_entries_at_preparation",), "No preparation native entry")
    vector = [len(row["ordered_audits"]) for row in ordered]
    B.need(equal(selection["inline_audit_vector"], vector)
           and equal(selection["imported_audit_vector"], vector),
           "Ordered inline/imported audit counts remain original")
    dependencies = selection["selected_target_dependencies"]
    B.need(type(dependencies) is list, "Complete planned dependency list")
    seen = set()
    for row in dependencies:
        B.need(type(row) is dict and set(row) ==
               {"consumer_target", "module", "provider_target", "required_status", "source"},
               "Exact planned dependency record")
        a, b = row["provider_target"], row["consumer_target"]
        B.need(integer(a, 1, len(ordered)) and integer(b, 1, len(ordered)) and a < b
               and (a, b) not in seen, "Unique prior-provider planned dependency")
        seen.add((a, b))
        provider = ordered[a - 1]
        B.need(row["module"] == provider["module"]
               and equal(B.content_pin(row["source"]), B.content_pin(provider["source"]))
               and row["required_status"] == "REQUIRE_FULL_PASS",
               "Planned dependency binds the exact source, without claiming actual PASS")
    return ordered


def verify_ffba(value, binding):
    B.need(value["schema"] in SCHEMAS[:3] and value["repository"] == "taco-jpg/p196-algorithm",
           "Exact historical FFBA schema and repository")
    B.need(equal(value["limits"],
                 {"address_space_bytes": 8589934592, "per_process_seconds": 1200, "threads": 1})
           and equal(value["allowed_axioms"], ["propext", "Classical.choice", "Quot.sound"])
           and equal(value["checker"], {
               "commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f",
               "repository": "https://github.com/leanprover/lean4checker", "tag": "v4.19.0"}),
           "Original exact resource, checker and axiom gates")
    B.need(equal(value["runtime"], {
        "asset_url": "https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst",
        "lean_binary_sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
        "version": "4.19.0"}), "Literal original runtime metadata")
    B.need("repository_api_mutations" in value, "Original mutation counter required")
    zero(value, ("host_calls_during_preparation", "native_source_entries_at_preparation",
                 "repository_api_mutations", "root_continuation_files_created_at_preparation",
                 "original_global_files_modified_at_preparation"),
         "Historical preparation does not gain calls, mutations or source entry")
    if "preparation" in value:
        zero(value["preparation"], ("native_entries", "host_calls", "ref_changes",
             "source_entry_files_created", "artifact_payload_acquisitions", "native_processes",
             "old_job_log_endpoint_calls", "provider_payload_acquisitions", "ref_mutations",
             "source_definitions_modified_by_controller_author", "source_entry_file_creates",
             "activations", "job_log_endpoint_recalls", "provider_compiles", "provider_replays",
             "source_entries"), "Literal preparation counters")
        for key in ("activation_file_created", "Python_parse_or_execution_claim"):
            if key in value["preparation"]:
                B.need(value["preparation"][key] is False, "Preparation cannot claim activation or Python")
    for key in ("source_catalog", "provider_catalog", "standard_object_catalog", "controller_identity",
                "workflow_identity", "launcher_identity", "action_identity"):
        if key in value:
            B.content_pin(value[key])
    selected = selected_sources(value)
    B.need(type(selected) is list and 1 <= len(selected) <= 6
           and len({row["module"] for row in selected}) == len(selected),
           "Unique finite original source selection")
    for row in selected:
        B.need(type(row) is dict and B.module(row["module"])
               and type(row["ordered_audits"]) is list and row["ordered_audits"]
               and B.strings(row["ordered_audits"])
               and len(set(row["ordered_audits"])) == len(row["ordered_audits"]),
               "Exact original module and ordered public audit names")
        B.content_pin(row["source"])
        if type(value["source_selection"]) is list:
            B.need(row["verification_scope"] == "PUBLIC_THEOREM_AUDITS"
                   and row["proof_claim"] == "EXACT_ORDERED_AUDITED_THEOREMS_ONLY"
                   and row["source_review"]["status"] in {
                       "CLOSED_SOURCE_API_ONLY_NO_NATIVE_ENTRY",
                       "CLOSED_SOURCE_API_ONLY_NATIVE_PERFORMANCE_PENDING",
                       "CLOSED_SOURCE_API_ONLY_NATIVE_PENDING"},
                   "Source review and planned audits are not current native acceptance")
        else:
            B.content_pin(row["source_peer"])
            B.content_pin(row["source_peer_API"])
        prior = row["predecessor"]
        if prior is None:
            continue
        if type(prior) is str:
            B.need(B.digest(prior, 40), "Exact historical predecessor blob")
        elif type(prior) is dict and "disposition" not in prior:
            B.content_pin(prior)
        else:
            B.need(type(prior) is dict and
                   prior["disposition"] == "CONSUMED_COMPILE_WALL_TIMEOUT_NO_DIAGNOSTIC",
                   "Only the selected complete original timeout record is admitted")
            for key in ("source", "receipt", "compile_stdout", "compile_stderr"):
                B.content_pin(prior[key])
            B.need(integer(prior["run_id"], 1) and integer(prior["job_id"], 1)
                   and integer(prior["attempt"], 1) and type(prior["exit_code"]) is int
                   and prior["exit_code"] == -9 and prior["wall_timeout"] is True
                   and type(prior["elapsed_seconds"]) in (int, float)
                   and math.isfinite(prior["elapsed_seconds"]) and prior["elapsed_seconds"] >= 1200,
                   "Original deterministic timeout identity and finite outcome")
            B.need(all(prior[key] is False for key in
                       ("object_produced", "checker_entered", "imported_audit_entered",
                        "timeout_declaration_identified", "performance_improvement_established")),
                   "No original object, checker entry or measured improvement may be invented")
    provider = value["provider_policy"]
    B.need(type(provider) is dict, "Historical provider policy")
    zero(provider, ("native_inline_only", "source_compiles", "source_replays",
                     "accepted_provider_compiles", "accepted_provider_replays"),
         "Copied providers cannot gain current or original re-execution")
    B.need(("source_compiles" in provider and "source_replays" in provider)
           or ("accepted_provider_compiles" in provider and "accepted_provider_replays" in provider),
           "Complete original provider execution counters")
    route = value["read_only_route"]
    if "api_methods" in route:
        B.need(equal(route["api_methods"], ["GET"])
               and type(route["api_cap"]) is int and route["api_cap"] == 750
               and type(route["entry_guard_remaining_requests"]) is int
               and route["entry_guard_remaining_requests"] == 150,
               "Literal historical read-only request cap and reserve")
    else:
        B.need(route["API_methods"] == "GET_ONLY"
               and type(route["request_hard_cap"]) is int and route["request_hard_cap"] == 750
               and type(route["entry_request_reserve"]) is int and route["entry_request_reserve"] == 150
               and equal(route["permissions"], {"actions": "read", "contents": "read", "issues": "read"})
               and route["standard_token_only"] is True,
               "Exact later GET-only historical route")
        zero(route, ("runner_repository_mutations",), "Original runner mutations remain zero")
    if "zero_entry_continuation_policy" in value:
        policy = value["zero_entry_continuation_policy"]
        B.need(type(policy) is dict
               and type(policy["maximum_total_selected_source_native_entries"]) is int
               and policy["maximum_total_selected_source_native_entries"] == 1
               and all(policy[k] is False for k in
                       ("recursive_continuation", "original_file_mutation", "source_identity_change")),
               "Historical once-only proposal cannot become recursion, mutation or source change")
        contracts = policy["source_contracts"]
        B.need(type(contracts) is list and len(contracts) == len(selected),
               "Every original continuation source contract retained")
        for row, source in zip(contracts, selected):
            B.need(row["module"] == source["module"]
                   and equal(B.content_pin(row["source"]), B.content_pin(source["source"]))
                   and equal(row["ordered_audits"], source["ordered_audits"]),
                   "Continuation contract is the exact original source and audit order")
            B.content_pin(row["original_binding_identity"])
            B.need(B.digest(row["original_binding_commit"], 40)
                   and B.digest(row["original_head"], 40)
                   and B.safe_path(row["original_global_path"])
                   and B.safe_path(row["proposed_once_only_continuation_path"])
                   and row["original_global_path"] != row["proposed_once_only_continuation_path"],
                   "Original binding remains distinct from the proposed continuation")
    if "performance_successor_qualification" in value:
        prior = value["performance_successor_qualification"]
        B.need(all(prior[k] is False for k in ("native_limit_increased",
               "performance_improvement_established", "specific_timeout_declaration_identified"))
               and prior["public_statements_and_audits_unchanged"] is True,
               "Unmeasured performance successor stays unmeasured")
    B.need(len(selected) == binding["counts"]["sources"]
           and sum(len(row["ordered_audits"]) for row in selected) == binding["counts"]["ordered_audits"],
           "Complete exact source and audit count")
    return {"historical_source_count": len(selected),
            "historical_source_status": value["status"],
            "historical_continuation_proposal": "zero_entry_continuation_policy" in value,
            "historical_fields_only": True, "current_continuation_authority": False}


def verify_fixed_five(value, binding):
    B.need(value["schema"] == SCHEMAS[3]
           and value["status"] == "ORIGINAL_BYTES_VERIFIED_BEFORE_PUBLICATION"
           and value["repository"] == "taco-jpg/p196-algorithm",
           "Exact original fixed-five custody schema and recorded status")
    artifact = value["original_artifact"]
    B.need(integer(value["original_run"], 1) and integer(value["original_job"], 1)
           and B.digest(value["original_head"], 40)
           and integer(value["publication_run"], 1) and B.digest(value["publication_head"], 40)
           and type(artifact) is dict
           and type(artifact["run"]) is int and artifact["run"] == value["original_run"]
           and type(artifact["job"]) is int and artifact["job"] == value["original_job"]
           and artifact["head"] == value["original_head"]
           and integer(artifact["run_attempt"], 1) and integer(artifact["artifact"], 1)
           and artifact["conclusion"] == "failure",
           "Original failed run stays separate from historical custody publication")
    archive = B.content_pin(value["original_archive"])
    B.need(type(artifact["archive_bytes"]) is int and archive["bytes"] == artifact["archive_bytes"]
           and archive["sha256"] == artifact["archive_sha256"],
           "Complete original archive identity")
    inventory = value["original_inventory"]
    B.need(type(inventory) is list and len(inventory) == 776
           and type(artifact["expected_file_count"]) is int
           and artifact["expected_file_count"] == len(inventory), "Complete original 776-member census")
    by_name = {}
    inventory_fields = {"name", "git_blob", "bytes", "sha256", "is_directory", "zip_crc32",
                        "compressed_bytes", "compression", "flags", "external_attr",
                        "header_offset", "date_time"}
    for row in inventory:
        B.need(type(row) is dict and set(row) == inventory_fields
               and B.safe_path(row["name"]) and row["name"] not in by_name
               and row["is_directory"] is False, "Unique ordinary original member")
        B.content_pin(row)
        B.need(integer(row["zip_crc32"], 0, 4294967295)
               and integer(row["compressed_bytes"], 0, archive["bytes"])
               and type(row["compression"]) is int and row["compression"] in (0, 8)
               and integer(row["flags"], 0, 65535)
               and integer(row["external_attr"], 0, 4294967295)
               and integer(row["header_offset"], 0, archive["bytes"])
               and type(row["date_time"]) is list and len(row["date_time"]) == 6
               and all(integer(x) for x in row["date_time"]),
               "Typed original ZIP CRC, layout and timestamp metadata")
        by_name[row["name"]] = row
    selected, auxiliary = value["selected"], value["auxiliary_original_members_verified_not_posted"]
    B.need(type(selected) is list and len(selected) == 73
           and type(auxiliary) is list and len(auxiliary) == 43,
           "Complete selected and auxiliary original domains")
    roles = {}
    for sequence, selected_now in ((selected, True), (auxiliary, False)):
        for row in sequence:
            B.need(type(row) is dict and type(row["role"]) is str and row["role"]
                   and row["role"] not in roles and B.safe_path(row["original_member"])
                   and row["original_member"] in by_name,
                   "Each exact original role names a present inventory member")
            B.need(equal(B.content_pin(row["original"]),
                         B.content_pin(by_name[row["original_member"]])),
                   "Selected/auxiliary whole identity equals inventory")
            if not selected_now:
                B.need(type(row["qualification"]) is str and row["qualification"],
                       "Unposted auxiliary custody qualification retained")
            roles[row["role"]] = row
    first = {}
    expected_aliases = []
    for row in selected:
        token = canonical(B.content_pin(row["original"]))
        if token in first:
            expected_aliases.append({"role": row["role"], "same_post_as": first[token],
                                     "original": row["original"]})
        else:
            first[token] = row["role"]
    B.need(len(first) == 60 and len(expected_aliases) == 13
           and equal(value["identical_payload_aliases"], expected_aliases),
           "All thirteen exact aliases retain the first original role and complete bytes")
    links = value["original_links"]
    presence = links["presence"]
    B.need(type(presence) is list and len(presence) == 98
           and len({r["role"] for r in presence}) == len(presence),
           "Complete original presence and absent-member domain")
    will_publish = set()
    for row in presence:
        B.need(type(row) is dict and type(row["present"]) is bool
               and type(row["will_publish"]) is bool and B.safe_path(row["suffix"]),
               "Typed original presence is not a non-entry inference")
        if row["present"]:
            members = [r for name, r in by_name.items()
                       if name == row["suffix"] or name.endswith("/" + row["suffix"])]
            B.need(len(members) == 1
                   and equal(B.content_pin(row["original"]), B.content_pin(members[0])),
                   "Present original suffix has one exact complete member")
        else:
            B.need(row["original"] is None and row["will_publish"] is False,
                   "Absent original cannot gain an object or publication")
        if row["will_publish"]:
            B.need(row["role"] in roles
                   and equal(B.content_pin(row["original"]), B.content_pin(roles[row["role"]]["original"])),
                   "Original selected publication role is byte-bound")
            will_publish.add(row["role"])
    B.need(will_publish == {r["role"] for r in selected},
           "Exactly the selected original roles are publication eligible")
    contracts = value["fixed_source_contracts"]
    order = value["fixed_source_order"]
    outcomes = links["leaf_outcomes"]
    B.need(type(contracts) is list and len(contracts) == 5
           and type(order) is list and len(order) == len(set(order)) == 5
           and all(B.digest(x, 40) for x in order) and equal(links["source_order"], order)
           and type(outcomes) is list and len(outcomes) == 5,
           "Complete ordered five-source custody join")
    stage_order = ["compile", "default_replay", "imported_axiom_audit", "full_literal_audit"]
    accepted = []
    for i, (row, outcome) in enumerate(zip(contracts, outcomes)):
        B.need(type(row["index"]) is int and row["index"] == i + 1
               and B.module(row["module"]) and B.content_pin(row["source"])["git_blob"] == order[i],
               "Exact original source contract order and identity")
        for key in ("full", "imported"):
            B.content_pin(row[key])
        B.need(type(row["events"]) is list and len(row["events"]) == 4
               and all(integer(x) for x in row["events"])
               and type(row["queue_dependencies"]) is list,
               "Original event/type-audit counts remain integers")
        spec = row["spec"]
        B.need(spec["enabled"] is False and spec["source_status"] == "SOURCE_ONLY_UNCOMPILED"
               and spec["module"] == row["module"]
               and equal(spec["ordered_native_events"], row["events"])
               and equal(spec["required_leaf_stage_order"], stage_order)
               and type(spec["required_leaf_stage_count"]) is int and spec["required_leaf_stage_count"] == 4
               and spec["source_git_sha1"] == order[i]
               and equal(spec["source_pin"], [row["source"]["bytes"], row["source"]["sha256"]]),
               "Original disabled input spec cannot become current authority")
        for key, contract_key in (("source", "source"), ("audit", "full"), ("imported_axiom", "imported")):
            entry = row["files"][key]
            B.need(B.safe_path(entry["path"]) and equal(B.content_pin(entry["pin"]), B.content_pin(row[contract_key])),
                   "Whole original input-file contract")
        B.need(outcome["source"] == order[i] and outcome["module"] == row["module"]
               and equal(outcome["source_contract"],
                         {k: row[k] for k in ("source", "full", "imported", "events", "queue_dependencies")})
               and all(outcome[k] is True for k in ("marker_present", "report_present",
                                                   "completion_present", "ready_present"))
               and type(outcome["absence_qualification"]) is str and outcome["absence_qualification"],
               "Complete original outcome and explicit absence qualification")
        expected_pass = i != 2
        B.need(all(outcome[k] is expected_pass for k in
                   ("original_four_gate_accepted", "original_queue_qualified", "object_publication_eligible")),
               "Only four selected original outcomes were accepted")
        stages = outcome["stages"]
        if expected_pass:
            B.need(outcome["observed_aggregate_state"] == "ACCEPTED_FOUR_GATES"
                   and type(stages) is list and [s["kind"] for s in stages] == stage_order,
                   "Original four-stage acceptance remains exact")
            B.content_pin(outcome["object"])
            object_role = order[i] + "/accepted_object"
            B.need(object_role in roles
                   and equal(B.content_pin(roles[object_role]["original"]), B.content_pin(outcome["object"])),
                   "Accepted original object is the selected whole member")
            for stage in stages:
                B.need(stage["status"] == "PASS" and type(stage["returncode"]) is int
                       and stage["returncode"] == 0 and stage["started"] is True,
                       "Original successful stage retains exact typed status")
                B.content_pin(stage["log"])
            accepted.append(order[i])
        else:
            B.need(outcome["observed_aggregate_state"] == "FAILED_CONSUMED"
                   and outcome["object"] is None and type(stages) is list and len(stages) == 1
                   and stages[0]["kind"] == "compile" and stages[0]["status"] == "FAILED_ACTUAL_STAGE"
                   and type(stages[0]["returncode"]) is int and stages[0]["returncode"] == 1
                   and stages[0]["started"] is True
                   and order[i] + "/accepted_object" not in roles
                   and order[i] + "/work_object" not in roles,
                   "The consumed compiler failure has no accepted object or later stage")
            B.content_pin(stages[0]["log"])

    B.need(equal(links["original_qualified_sources"], accepted)
           and links["recorded_aggregate_status"] == "PARTIAL_OR_FAILED_QUEUE_PRESERVED"
           and links["recorded_aggregate_completion_present"] is True
           and links["original_entry_marker_seen"] is True,
           "Partial original queue outcome is not promoted to complete success")
    preflights = links["preflights"]
    B.need(type(preflights) is list and len(preflights) == 4
           and equal([r["expected_original_count"] for r in preflights], [14, 8, 18, 10]),
           "Historical four preflight domains remain exact")
    for row in preflights:
        B.need(row["process_present"] is True and row["recorded_pass"] is True
               and type(row["qualification"]) is str and row["qualification"],
               "Original preflight is a retained transcript, not a new invocation")
        B.content_pin(row["process"])
        B.content_pin(row["transcript"])
    control = links["controls"]
    B.need(type(control["original_provider_count"]) is int and control["original_provider_count"] == 88
           and type(control["source_contracts_verified"]) is int and control["source_contracts_verified"] == 5
           and control["native_entry_controls_required"] is True
           and equal(sorted(control["native_code"]), control["present_control_roles"]),
           "Original native controls remain historical data")
    for key, identity in control["native_code"].items():
        B.need("control/" + key in roles
               and equal(B.content_pin(identity), B.content_pin(roles["control/" + key]["original"])),
               "Original control is an exact unexecuted auxiliary member")
    io = value["io_policy"]
    B.need(equal(io, {"git_blob_posts_maximum": 99, "other_git_writes": 0,
           "original_artifact_download_requests": 1, "wrapper_artifact_download_requests": 0,
           "job_log_requests": 0, "compiler_calls": 0, "provider_calls": 0,
           "runtime_calls": 0, "test_calls": 0, "target_calls": 0, "automatic_retry": False}),
           "Historical custody limits and zero native calls remain literal")
    policy = value["write_policy"]
    B.need(policy["repository"] == "taco-jpg/p196-algorithm" and policy["method"] == "POST"
           and policy["endpoint"] == "https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs"
           and policy["encoding"] == "base64"
           and type(policy["maximum_original_roles"]) is int and policy["maximum_original_roles"] == 98
           and type(policy["maximum_post_attempts_including_manifest"]) is int
           and policy["maximum_post_attempts_including_manifest"] == 99
           and all(policy[k] is True for k in ("deduplicate_identical_raw_bytes", "manifest_last",
               "all_original_members_verified_before_first_post", "whole_git_blob_readback_after_each_post"))
           and policy["automatic_retry"] is False
           and type(policy["other_git_writes"]) is int and policy["other_git_writes"] == 0
           and policy["unknown_outcome"] == "STOP_NO_RETRY_PRESERVE_ATTEMPT",
           "Retained old publication policy grants no present write or retry")
    return {"historical_inventory_members": len(inventory), "historical_selected_roles": len(selected),
            "historical_unique_selected_payloads": len(first), "historical_aliases": 13,
            "historical_auxiliary_roles": len(auxiliary), "historical_accepted_sources": accepted,
            "historical_failed_source": order[2], "historical_publication_only": True,
            "external_original_members_rehashed_here": False, "current_publication_authority": False}


def verify_metadata(value, binding):
    B.need(type(value) is dict and value.get("schema") == binding["schema"]
           and sorted(value) == binding["top_level_keys"]
           and value.get("status") == binding["recorded_status"],
           "Exact historical schema, complete field domain and original status")
    measured = scan(value)
    B.need(measured == {"nodes": binding["metadata_nodes"],
                       "maximum_depth": binding["maximum_metadata_depth"],
                       "complete_identities": binding["complete_nested_identity_fields"]},
           "Complete typed metadata and content-identity census")
    if value["schema"].startswith("FFBA_"):
        metadata = verify_ffba(value, binding)
    else:
        metadata = verify_fixed_five(value, binding)
    for key in sorted(value):
        B.need(equal(B.identity(canonical(value[key])), binding["field_identities"][key]),
               "Complete original typed field changed: " + key)
    sources = primary_sources(value)
    statuses = B.status_fields(value)
    B.need(equal(sources, binding["primary_sources"])
           and equal(statuses, binding["status_fields"]),
           "Complete original source/status qualifications remain literal")
    return {**metadata, "original_source_rows": sources, "recorded_status_fields": statuses,
            "complete_nested_identity_fields": measured["complete_identities"],
            "current_compilation_claimed": False, "current_official_replay_credit": 0,
            "native_invocations": 0, "native_acceptance": False, "proof_promotion": False,
            "runtime_authority_granted": False, "external_payloads_rehashed": False,
            "source_or_object_execution": False}


def inspect(name, value, rows, *, root, validator_role=None):
    original_role = validator_role or name
    known_exclusive = type(value) is dict and value.get("schema") in EXCLUSIVE_SCHEMAS
    selected_role = type(original_role) is str and original_role in ROLE_BODIES
    if not selected_role and not known_exclusive:
        return None
    scope = "exact fixed99 FFBA/fixed-five historical bytes and metadata; no current authority"
    try:
        B.need(B.safe_path(original_role) and original_role in ROLE_BODIES,
               "Exact selected FFBA original role required")
        table = bindings()
        candidates = [table[blob] for blob in ROLE_BODIES[original_role]]
        raw = B.read_regular(root, name, max(row["identity"]["bytes"] for row in candidates))
        observed = B.identity(raw)
        selected = [row for row in candidates if equal(row["identity"], observed)]
        B.need(len(selected) == 1, "Complete original role/version bytes differ")
        binding = selected[0]
        B.need(name == binding["canonical_path"], "Exact current canonical owner path required")
        parsed = strict(raw)
        B.need(equal(parsed, value), "Typed parsed JSON differs from the complete original bytes")
        metadata = verify_metadata(parsed, binding)
        rows.append({"manifest": name, "declared_path": original_role, "resolved_path": name,
                     "role": "fixed99-ffba-original-manifest-byte-custody", "status": "verified",
                     "expected_sha256": observed["sha256"], "actual_sha256": observed["sha256"],
                     "expected_git_blob_sha1": observed["git_blob"], "actual_git_blob_sha1": observed["git_blob"],
                     "expected_bytes": observed["bytes"], "bytes": observed["bytes"],
                     "current_compilation_claimed": False, "native_acceptance": False})
        return {"path": name, "original_validator_path": original_role, "schema": scope,
                "status": "inspected", "original_schema": binding["schema"],
                "original_manifest_identity": observed,
                "recorded_manifest_status": binding["recorded_status"], **metadata,
                "note": "Original frozen/prepared/failed/accepted records are retained metadata only. "
                        "No archived control is imported, no original payload is acquired or replayed, "
                        "and no current ownership, continuation, publication or native acceptance is granted."}
    except (OSError, ValueError, TypeError, KeyError, IndexError, AttributeError, UnicodeError, RecursionError) as error:
        return {"path": name, "original_validator_path": original_role, "schema": scope,
                "status": "needs-schema-review", "errors": [str(error)],
                "native_invocations": 0, "proof_promotion": False, "native_acceptance": False,
                "current_official_replay_credit": 0, "runtime_authority_granted": False}
