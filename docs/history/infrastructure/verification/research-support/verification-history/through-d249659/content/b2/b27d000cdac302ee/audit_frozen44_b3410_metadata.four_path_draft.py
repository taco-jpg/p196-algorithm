"""Typed custody/control inspection for four exact historical manifests.

This module never downloads, restores, decodes or executes a provider. Snapshot
inventory verification delegates to the unchanged original Git snapshot helper.
B3410 validation checks retained text and Git-tree locator correspondence, not
the raw payload SHA256 values or fresh receiver availability. No activation or
new proof acceptance follows from an inspected metadata result.
"""
import hashlib
import json
from pathlib import Path
import re
import stat
import subprocess

import git_evidence_reuse as evidence
import git_snapshot_reuse as snapshot
import audit_frozen_subtree_custody as subtree

OBSERVED_COMMIT = "65521c1032c7b0bd1d9aafb038c76923264d5cab"
BASE = "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter"
TRANSPORT = BASE + "/transport-evidence"
MAX_METADATA = 2 << 20
REPOSITORY = "taco-jpg/p196-algorithm"
PIN_KEYS = ("bytes", "sha256", "git_blob")
require = evidence.require

BINDINGS = {
  "research/checkpoints/frozen-native44/CUSTODY_MANIFEST.json": {
    "kind": "snapshot",
    "schema": "p196-git-frozen-snapshot-v1",
    "pin": {
      "bytes": 973,
      "sha256": "fcdfb6bddf112a53b3a1573deb53cf0acba1a92df22c222714ebb3d247d12420",
      "git_blob": "ae3e9e665c6060550c2c2231964209306f5c2108"
    },
    "status": "FROZEN_SOURCE_ONLY_UNACTIVATED"
  },
  "research/checkpoints/frozen-native44/CANCELLED_ACTIVATION_MANIFEST.json": {
    "kind": "snapshot",
    "schema": "p196-git-frozen-snapshot-v1",
    "pin": {
      "bytes": 1045,
      "sha256": "402308b06dad9abe2207e002facb4c47ed7280b6c00893e37118c0c3b4a8ecd5",
      "git_blob": "b2548a81e1773d8024b0587ae456d1c41706603c"
    },
    "status": "PRE_NATIVE_CANCELLED_ACTIVATION_REQUEST"
  },
  "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/CLOSED_ACCEPTED_OBJECT_MANIFEST.json": {
    "kind": "b3410_table",
    "schema": "p196.b3410.portable129.transport-inventory.v1",
    "pin": {
      "bytes": 875453,
      "sha256": "3501e6b974fc80484cc3f448f91cd2823fcfff9d1129317879dc1375e5c05c6a",
      "git_blob": "37031d44789d405567b2a497a11a42dba8e04271"
    },
    "status": "EXACT_IMMUTABLE_ROUTE_METADATA_NOT_NEW_BINARY_CUSTODY"
  },
  "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/transport-evidence/MANIFEST.json": {
    "kind": "b3410_manifest",
    "schema": "p196.b3410.closed-provider-transport-manifest.v1",
    "pin": {
      "bytes": 23789,
      "sha256": "a9808d5b2699dc079d572902d5f01dec928d746f50b589d448d6a4549cd5a249",
      "git_blob": "a11bc86df80d7808f2681b80980c2de2edd475ae"
    },
    "status": "EXACT129_LOCATORS_COMPLETE_RECEIVER_VERIFICATION_PENDING"
  }
}

SUPPORT_PINS = {
  "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/SELECTED129_DEPENDENCY_PLAN.json": {
    "bytes": 204141,
    "sha256": "5d0f7979a2bb7a7745da06ea2b3ce8f3ff94fbf007ca94bb2d4c8aa98dde19ea",
    "git_blob": "eb23508c8fe7476b186c954bba25dacaf346214d"
  },
  "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/transport-evidence/reference/source_plan.json": {
    "bytes": 204141,
    "sha256": "5d0f7979a2bb7a7745da06ea2b3ce8f3ff94fbf007ca94bb2d4c8aa98dde19ea",
    "git_blob": "eb23508c8fe7476b186c954bba25dacaf346214d"
  },
  "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/transport-evidence/reference/original_transport.json": {
    "bytes": 875543,
    "sha256": "1c68622173805e5d110ee2b344cd8ae275179e928b53226dc551cd9f570d79b2",
    "git_blob": "11d8617c25e273ea8e027070cdcc655053d37cf3"
  },
  "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/transport-evidence/reference/original_metadata_report.json": {
    "bytes": 4780,
    "sha256": "443ff673d95fa7c82edc66b98eb228d9c9243b82da163deb9b1cba930924d3e8",
    "git_blob": "a3c5cdc04c67b7e2b50a98145eff5cf24d670b9b"
  },
  "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/transport-evidence/reference/codec_note.json": {
    "bytes": 1842,
    "sha256": "f046b18327a6a0f508f1e7030409322290964d9d7f7dea820e2fd654998ef4f6",
    "git_blob": "0d47f871caa02612bb277e5cdd5e0ffb6161fc6f"
  },
  "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/transport-evidence/route_corrections.json": {
    "bytes": 3434,
    "sha256": "c6af2fe11291098fb3911355bdd5f518822579751d0d72fc57f09ea69ac4e1e8",
    "git_blob": "37afc3cbd49473288e3ca2fc74a59581b5ae432c"
  },
  "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/transport-evidence/metadata_observations.json": {
    "bytes": 19671,
    "sha256": "e441c14c6f6eb5cd504d1c3e257ddc8e75c90b7c1253df8388a4eb9b6fccce76",
    "git_blob": "c9c8cb7fb4b8dd33734fe281770f541fba49f30b"
  },
  "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/transport-evidence/carrier_aliases.proposed.json": {
    "bytes": 56009,
    "sha256": "a35994ac9a2fae1b6625199a092b5a487e4a15f15dbbd973bca707cc7afd7ae0",
    "git_blob": "9662a36e76a7835b53317ef50a1da4cfb2dc0ef0"
  },
  "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/transport-evidence/NORMALIZED_DESCRIPTOR.json": {
    "bytes": 67319,
    "sha256": "745b0672ec926c0d189a666f087c63ed2f08f9ad1e6ce718e8a57d35e94e9d22",
    "git_blob": "c806118ff7a6157299fdc3e976055a49859dab69"
  },
  "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/transport-evidence/decoder_contracts.json": {
    "bytes": 5280,
    "sha256": "4e54e7416812c374e9b47c85014a5e58c6e3542b3adbfb8fe828681a59927aaf",
    "git_blob": "c3a0c5080cb4b52caadbbd84f1d08e06fd663789"
  },
  "research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/ACTIVATION.disabled.json": {
    "bytes": 4346,
    "sha256": "b32eb6d2478c95434f218525f7701617ccbbdfa91b200db7dcd274813ae90f55",
    "git_blob": "9136054184e04447221f65b86e05747c67acba39"
  }
}

HELPER_PINS = {
  "tools/git_evidence_reuse.py": {
    "bytes": 12658,
    "sha256": "e4475b5c0fb6999be3bcfd0df2f671c897f948495d61755e21787302a6e59620",
    "git_blob": "a7261b0b4974a95112102fb5adbccc08e9d168f8"
  },
  "tools/git_snapshot_reuse.py": {
    "bytes": 14626,
    "sha256": "604073ec74e9d9b7f58506124d79b7d9c61941594a8ca3988672ce04b280f554",
    "git_blob": "6eb352b9f3e5b5aaa088346cdb8d9646b42fd67f"
  },
  "tools/audit_frozen_subtree_custody.py": {
    "bytes": 5630,
    "sha256": "43dbbc85f2e5e71c657897d15876444104db048945945974eb9247be685d9fb6",
    "git_blob": "fc25d4e5430f540b911beca3c2030602aead3a8e"
  }
}


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(
                b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}


def pin_fields(value):
    require(isinstance(value, dict), "Identity is not a record")
    require(type(value.get("bytes")) is int and 0 <= value["bytes"] <= (8 << 30),
            "Invalid recorded byte count")
    require(isinstance(value.get("sha256"), str) and
            re.fullmatch(r"[0-9a-f]{64}", value["sha256"]), "Invalid SHA256")
    require(isinstance(value.get("git_blob"), str) and
            re.fullmatch(r"[0-9a-f]{40}", value["git_blob"]), "Invalid Git identity")
    return {key: value[key] for key in PIN_KEYS}


def same_pin(a, b):
    return pin_fields(a) == pin_fields(b)


def bad_constant(value):
    raise ValueError("Non-finite JSON value: " + value)


def parse(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=evidence.unique_object,
                      parse_constant=bad_constant)


def read_metadata(root, name, pin):
    expected = pin_fields(pin)
    require(expected["bytes"] <= MAX_METADATA, "Metadata size exceeds fixed bound")
    relative = evidence.safe_path(name)
    path = root
    for index, part in enumerate(relative.split("/")):
        path = path / part
        info = path.lstat()
        require(not stat.S_ISLNK(info.st_mode), "Symlink metadata custody path")
        if index + 1 < len(relative.split("/")):
            require(stat.S_ISDIR(info.st_mode), "Non-directory metadata parent")
        else:
            require(stat.S_ISREG(info.st_mode) and not info.st_mode & 0o111,
                    "Expected regular Git mode 100644 metadata")
            require(info.st_size == expected["bytes"], "Metadata size differs")
    require(path.resolve() == path, "Metadata path resolution differs")
    with path.open("rb") as stream:
        raw = stream.read(expected["bytes"] + 1)
    require(identity(raw) == expected, "Exact metadata identity differs: " + name)
    return raw


def verify_helpers(root):
    for name, pin in HELPER_PINS.items():
        read_metadata(root, name, pin)


def snapshot_control(root, name, value, binding):
    require(value["status"] == binding["status"], "Historical snapshot status differs")
    snapshot.validate(value)
    result = snapshot.inspect(name, value, [], root=root)
    require(isinstance(result, dict) and result.get("status") == "inspected-archive-metadata",
            "Original snapshot verifier failed: " + str(
                result.get("error") if isinstance(result, dict) else result))
    require(result["compiler_acceptance_claimed"] is False and
            result["payload_bytes_rehashed"] is False,
            "Snapshot helper reported an unsupported stronger scope")
    result.update(
        retained_control_manifest_pin=binding["pin"],
        original_verifier="git_snapshot_reuse.inspect",
        archive_bytes_acquired=False, raw_object_bytes_acquired=False,
        fresh_native_admission_claimed=False,
        note="Original strict tag/commit/add-only inventory/non-live checks were executed; "
             "payload bytes were not acquired or rehashed by this metadata inspection.")
    return result


def zero_fields(record, label):
    require(isinstance(record, dict) and record and
            all(type(v) is int and v == 0 for v in record.values()),
            "Historical nonexecution fields differ: " + label)


def table_rows(value, plan):
    require(value["schema"] == "p196.b3410.portable129.transport-inventory.v1" and
            value["status"] == "EXACT_IMMUTABLE_ROUTE_METADATA_NOT_NEW_BINARY_CUSTODY"
            and value["repository"] == REPOSITORY, "Wrong closed transport schema/status")
    require(plan["accepted_provider_count"] == 129 and plan["pending_provider_count"] == 0
            and plan["node_count"] == 130 and plan["status"] == "SOURCE_ONLY_UNCOMPILED",
            "Original selected source plan status/count differs")
    providers = plan["providers"]
    rows = value["rows"]
    require(type(value["provider_count"]) is int and value["provider_count"] == 129
            and isinstance(rows, list) and len(rows) == 129 and
            isinstance(providers, dict) and len(providers) == 129,
            "Incomplete 129-provider table")
    modules = [row["module"] for row in rows]
    require(len(set(modules)) == 129 and set(modules) == set(providers),
            "Duplicate or changed selected providers")
    target = plan["target"]
    require(value["module"] == target["module"] ==
            "P196.Direct196Overflow.BThreeFourTenSaturated" and
            target["full_theorem_count"] == 5 and target["definition_count"] == 0,
            "Original selected target differs")
    graph = plan["graph"]
    order = plan["topological_order"]
    require(isinstance(graph, dict) and set(graph) == set(modules) | {target["module"]}
            and isinstance(order, list) and len(order) == 130 and
            len(set(order)) == 130 and set(order) == set(graph),
            "Selected graph or complete order differs")
    require(value["topological_order"] ==
            [m for m in order if m != target["module"]],
            "Transport provider order differs from selected plan")
    positions = {m: i for i, m in enumerate(order)}
    for module, imports in graph.items():
        selected = target if module == target["module"] else providers[module]
        require(imports == selected["imports"], "Selected source imports differ")
        for parent in imports:
            require(parent in graph or parent in ("Lean", "Std"),
                    "Unbound project provider")
            if parent in graph:
                require(positions[parent] < positions[module], "Invalid dependency order")
    require(sum(p.startswith("P196.") for ps in graph.values() for p in ps) == 200,
            "Original project-edge count differs")
    counts = {"actions_artifact_member": 0, "historical_encoded_object": 0,
              "accepted_zip_member": 0, "ordinary_git_file": 0}
    source_total = object_total = 0
    for row in rows:
        module = row["module"]
        require(row["selected_record"] == providers[module] and
                row["imports"] == providers[module]["imports"],
                "Complete literal selected-provider record differs: " + module)
        require(same_pin(row["raw_source"], providers[module]["source"]) and
                same_pin(row["raw_object"], providers[module]["object"]),
                "Raw source/object tuple differs: " + module)
        stem = module.replace(".", "/")
        require(row["destination"] == {
                    "source": "stage/sources/" + stem + ".lean",
                    "object": "stage/lib/" + stem + ".olean"},
                "Hierarchical owned destination differs")
        require(row["current_receiver_bytes_verified"] is False,
                "Historical receiver availability was upgraded")
        source_total += row["raw_source"]["bytes"]
        object_total += row["raw_object"]["bytes"]
        source, obj = row["source_transport"], row["object_transport"]
        kind = obj["kind"]
        require(kind in counts, "Unknown object route kind")
        counts[kind] += 1
        require(same_pin(obj["raw_pin"], row["raw_object"]),
                "Raw object locator target differs")
        if kind in ("actions_artifact_member", "accepted_zip_member"):
            archive = value["archives"][obj["archive"]]
            evidence.safe_path(obj["member"])
            require(obj["member"].endswith(stem + ".olean"), "Wrong logical object member")
            if kind == "actions_artifact_member":
                require(source["kind"] == "actions_artifact_member" and
                        source["archive"] == obj["archive"] == "original334_actions",
                        "Original Actions pair differs")
                require(same_pin(source["raw_pin"], row["raw_source"]),
                        "Original Actions source tuple differs")
                for route, suffix in ((source, ".lean"), (obj, ".olean")):
                    evidence.safe_path(route["member"])
                    evidence.safe_path(route["alternate_member"])
                    require(route["member"].endswith(stem + suffix) and
                            route["member"].startswith(archive["payload_prefix"]) and
                            route["alternate_member"].startswith(
                                archive["alternate_literal_copy_prefix"]) and
                            route["member_status"] == "EXACT_PRODUCER_PATH_NOT_FRESHLY_EXTRACTED",
                            "Original unextracted artifact member differs")
            else:
                require(obj["fresh_decode"] is False and
                        same_pin(archive["object_member"], row["raw_object"]) and
                        archive["object_member"]["path"] == obj["member"],
                        "Individual accepted ZIP locator differs")
        if source["kind"] == "git_utf8_blob":
            require(same_pin(source["physical"], row["raw_source"]) and
                    source["url"] == "https://api.github.com/repos/" + REPOSITORY +
                    "/git/blobs/" + row["raw_source"]["git_blob"] and
                    source["whole_readback_equal"] is True,
                    "Original physical source locator differs")
        elif source["kind"] != "actions_artifact_member":
            require(source["kind"] == kind == "ordinary_git_file",
                    "Unsupported paired source route")
        if kind == "historical_encoded_object":
            require(source["kind"] == "git_utf8_blob" and obj["fresh_decode"] is False and
                    obj["codec"] in ("json-zlib-base64-file", "base64-gzip",
                                     "concat-base64-gzip", "json-zlib-base64-payload") and
                    isinstance(obj["physical"], list) and obj["physical"],
                    "Historical carrier route differs")
            for physical in obj["physical"]:
                pin_fields(physical)
        if kind == "ordinary_git_file":
            for route, raw, encoding in ((source, row["raw_source"], "utf-8"),
                                         (obj, row["raw_object"], "base64")):
                require(route["repository"] == REPOSITORY and
                        route["ref"] == value["m203_route_commit"] ==
                        "01d0d35da774b830313f7a4b0f15cb5c2c220a06" and
                        route["encoding"] == encoding and same_pin(route["raw_pin"], raw) and
                        same_pin(route["route_record"], value["m203_original_routes"]) and
                        route["raw_object_download_performed_in_this_handoff"] is False,
                        "Original ordinary Git route differs")
                evidence.safe_path(route["path"])
    m203 = next(row for row in rows if row["module"] ==
                "P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming")
    original_m203 = m203["original_authority"]
    require(original_m203["kind"] == "EXISTING_ORIGINAL_THREE_STAGE_FULL6_ACCEPTANCE"
            and original_m203["original_stages"] == ["compile", "replay", "audit"]
            and original_m203["full_public_types"] == 6
            and original_m203["qualified_receipt_review"] is True
            and original_m203["no_new_proof_actions"] is True,
            "Original M203 three-stage full6 qualification differs")
    require(counts == {"actions_artifact_member": 84, "historical_encoded_object": 38,
                       "accepted_zip_member": 2, "ordinary_git_file": 5},
            "Original route categories differ")
    require(value["categories"] == {
                "original334_actions": 84, "historical_physical_carriers": 38,
                "individual_accepted_archives": 2, "m203_ordinary_git_files": 5},
            "Original declared route counts differ")
    require(value["raw_totals"] == {
                "provider_sources": source_total, "provider_objects": object_total,
                "target_source": target["source"]["bytes"], "target_audit": target["audit"]["bytes"]},
            "Expected raw totals differ from metadata")
    authority = value["authority_policy"]
    require(authority["selected_provider_records_literal"] is True and
            authority["historical_fourth_gate_imputed"] is False and
            authority["receiver_current_availability_established"] is False,
            "Original authority qualification was upgraded")
    require(sum(authority["original_qualification_counts"].values()) == 124,
            "Original baseline qualification count differs")
    require(value["receiver_overlap"]["exact_received_manifest_read"] is False and
            value["receiver_overlap"]["overlap_count"] is None and
            value["receiver_overlap"]["missing_difference"] is None,
            "Unobserved receiver overlap was manufactured")
    zero_fields(value["fresh_activity"], "closed table")
    return rows

def manifest_control(value, table, plan):
    require(value["schema"] == "p196.b3410.closed-provider-transport-manifest.v1" and
            value["status"] == "EXACT129_LOCATORS_COMPLETE_RECEIVER_VERIFICATION_PENDING"
            and value["repository"] == REPOSITORY, "Wrong transport control schema/status")
    require((value["provider_count"], value["project_node_count"],
             value["pending_provider_count"]) == (129, 130, 0),
            "Transport control counts differ")
    require(value["provider_table"]["path"] == "transport129.corrected.json" and
            value["provider_table"]["json_pointer"] == "/rows" and
            value["provider_table"]["count"] == 129,
            "Closed provider-table mapping differs")
    target = value["target"]
    original = plan["target"]
    require(target["module"] == original["module"] and
            same_pin(target["source"], original["source"]) and
            same_pin(target["audit"], original["audit"]) and
            target["imports"] == original["imports"] and
            (target["full_theorem_count"], target["definition_count"],
             target["native_status"]) == (5, 0, "UNINVOKED"),
            "Historical source-only target contract differs")
    require(value["carrier_route_counts"] == {
                "actions_artifact_pairs": 84, "historical_encoded_objects": 38,
                "accepted_zip_object_members": 2, "ordinary_m203_pairs": 5},
            "Transport route counts differ")
    require(value["physical_input_counts"] == {
                "standalone_utf8_sources": 40, "historical_carrier_occurrences": 38,
                "unique_historical_carriers": 35, "ordered_zip_parts": 15,
                "unique_text_inputs": 90, "ordinary_m203_files": 10, "actions_archives": 1},
            "Physical locator counts differ")
    require(value["archives"] == table["archives"] and
            value["original_qualification_policy"] == table["authority_policy"],
            "Original archive/authority metadata changed")
    totals = table["raw_totals"]
    require(value["expected_raw_bytes"] == {**totals, "total": sum(totals.values())}
            and value["raw_totals_are_expected_not_receiver_measurements"] is True,
            "Expected counts became receiver measurements")
    require(value["receiver_observations"] and
            all(x is None for x in value["receiver_observations"].values()) and
            value["missing_carrier_identifiers"] == [],
            "Unobserved receiver availability was upgraded")
    policy = value["policy_separation"]
    require(policy["historical_entrypoint_stage_seconds"] == 1200 and
            policy["historical_entrypoint_unchanged"] is True and
            policy["fresh_requested_stage_seconds"] == 600 and
            policy["fresh_requested_memory_bytes"] == 8589934592 and
            policy["fresh_requested_cpu_count"] == policy["fresh_requested_thread_count"] == 1
            and policy["accepted_provider_execution_count"] == 0 and
            policy["fresh_controller_reviewed_by_this_packet"] is False and
            policy["workflow_activation"] is False and
            policy["execution_permission_granted_by_manifest"] is False,
            "Historical policy separation or false activation changed")
    limits = value["historical_limitations"]
    require(limits["original9789_preflight_is_observation_only"] is True and
            limits["original_B3410_sealed_manifest_existed"] is False and
            limits["unrelated_attempts"] == {
                "6697": "Preserved timeout; not rerun.",
                "8810": "Original host-loss outcome UNKNOWN; not accessed.",
                "30107": "Terminal UNKNOWN; not rerun."},
            "Historical missing/unknown evidence was upgraded")
    require(value["reused_metadata_review"]["reexecuted"] is False,
            "Historical metadata check was relabeled as new")
    zero_fields(value["fresh_activity"], "transport manifest")


def physical_locators(table):
    expected = {}
    def add(value):
        p = pin_fields(value)
        previous = expected.get(p["git_blob"])
        require(previous is None or previous == p, "Conflicting physical locator pins")
        expected[p["git_blob"]] = p
    for row in table["rows"]:
        source, obj = row["source_transport"], row["object_transport"]
        if source["kind"] == "git_utf8_blob":
            add(source["physical"])
        if obj["kind"] == "historical_encoded_object":
            for p in obj["physical"]:
                add(p)
    for key in ("349", "1018"):
        archive = table["archives"][key]
        require(archive["kind"] == "complete_accepted_zip" and
                archive["fresh_archive_decode"] is False and
                archive["archive_identity_is_logical_not_a_download_url"] is True,
                "Historical ZIP was upgraded to fresh custody")
        pin_fields(archive["archive"])
        for index, part in enumerate(archive["parts"]):
            require(part["path"] == "archive.part%03d.b64" % index,
                    "Original archive-part order differs")
            add(part["pin"])
    require(table["archives"]["349"]["qualification"] ==
            "BYTE_IDENTICAL_POST_HOST_LOSS_FOUR_GATE_REPRODUCTION_NOT_A_NEW_ORIGINAL"
            and table["archives"]["1018"]["qualification"] == "ORIGINAL_FOUR_GATE_ACCEPTANCE",
            "Individual historical gate qualifications differ")
    artifact = table["archives"]["original334_actions"]
    require(artifact["kind"] == "github_actions_artifact_zip" and
            artifact["artifact_id"] == 17973092001 and artifact["run_id"] == 52100455722
            and artifact["bytes"] == 472674181 and artifact["sha256"] ==
            "37e63e87654d43afbbe8aca517ea96f6b974f16fd799321ea52e5460935013dc"
            and artifact["fresh_archive_download"] is False and
            artifact["fresh_raw_member_verification"] is False,
            "Original artifact identity or acquisition scope differs")
    inputs = table["physical_git_inputs"]
    require(isinstance(inputs, list) and len(inputs) == len(expected) == 90,
            "Incomplete physical Git input list")
    actual = {}
    for entry in inputs:
        p = pin_fields(entry["pin"])
        require(p["git_blob"] not in actual and
                entry["path"] == "blobs/" + p["git_blob"] + ".txt" and
                entry["url"] == "https://api.github.com/repos/" + REPOSITORY +
                "/git/blobs/" + p["git_blob"] and
                isinstance(entry["roles"], list) and entry["roles"],
                "Invalid or duplicate original physical locator")
        actual[p["git_blob"]] = p
    require(actual == expected, "Physical locator list omits or adds carrier pins")
    return expected


def exact_aliases(aliases, descriptor, table, table_pin, manifest_pin, plan_pin):
    physical = physical_locators(table)
    require(aliases["schema"] == "p196.b3410.proposed-carrier-aliases.v1" and
            aliases["status"] == "TREE_REFERENCE_ENTRIES_PROPOSED_NOT_COMMITTED" and
            aliases["source_transport"] == table_pin["git_blob"] and
            aliases["relative_prefix"] == "carriers/git" and aliases["commit"] is None and
            aliases["packet_repository_prefix"] is None and aliases["alias_count"] == 90,
            "Original proposed-alias status or table binding differs")
    require(all(aliases[k] == 0 for k in
                ("new_carrier_bytes", "raw_object_reads", "carrier_reads", "ref_mutations")),
            "Alias metadata claims fresh payload activity")
    expected = {}
    for entry in aliases["entries"]:
        p = pin_fields(entry["expected_pin"])
        name = BASE + "/" + evidence.safe_path(entry["path"])
        require(entry["path"] == "carriers/git/" + p["git_blob"] + ".bin" and
                entry["mode"] == "100644" and entry["type"] == "blob" and
                entry["sha"] == p["git_blob"] and physical.get(p["git_blob"]) == p and
                name not in expected, "Proposed alias identity/path differs")
        expected[name] = ("100644", p["git_blob"])
    require(len(expected) == 90, "Incomplete exact alias list")
    require(descriptor["schema"] == "p196.b3410.normalized-loader-descriptor.v1" and
            descriptor["status"] == "EXACT129_ROUTES_BOUND_ALIASES_NOT_YET_COMMITTED" and
            same_pin(descriptor["manifest"], manifest_pin) and
            same_pin(descriptor["complete_provider_table"], table_pin) and
            same_pin(descriptor["selected_source_plan"], plan_pin) and
            descriptor["provider_count"] == 129 and
            descriptor["standard_runtime_roots"] == ["Lean", "Std"],
            "Original normalized descriptor differs")
    require(descriptor["fetch_map"]["new_commit"] is None and
            descriptor["fetch_map"]["new_packet_prefix"] is None and
            descriptor["fetch_map"]["count"] == 90 and
            descriptor["receiver_observations"] and
            all(x is None for x in descriptor["receiver_observations"].values()) and
            descriptor["raw_object_reads"] == descriptor["encoded_carrier_reads"] ==
            descriptor["native_actions"] == 0,
            "Normalized descriptor availability/activation was upgraded")
    require(len(descriptor["modules"]) == 129, "Incomplete normalized module list")
    for index, (entry, row) in enumerate(zip(descriptor["modules"], table["rows"])):
        require(entry["module"] == row["module"] and entry["row_pointer"] == "/rows/" + str(index)
                and entry["source_relative_path"] == row["destination"]["source"][6:]
                and entry["object_relative_path"] == row["destination"]["object"][6:],
                "Normalized module points to another provider or destination")
    return expected


def locator_tree_checks(root, table, manifest, expected_aliases):
    # These calls read commit/tree metadata only. No blob payload helper is used.
    tree, _, retained = subtree.metadata(root, "HEAD", BASE + "/carriers")
    require(tree == "1c3ca192537be4b3f09be997782da3faa81d878d" and
            retained == expected_aliases,
            "Actual retained carrier Git tree differs")
    route = manifest["ordinary_m203_routes"]
    require(route["commit"] == table["m203_route_commit"] ==
            "01d0d35da774b830313f7a4b0f15cb5c2c220a06" and route["prefix"] ==
            "research/checkpoints/direct196-5c8c/m203-original-object-routes" and
            route["tree"] == "3ef2d22ce866eb7023fd6f87f1196e56e9f4bb62",
            "Original ordinary-file route anchor differs")
    m203_tree, _, original = subtree.metadata(root, route["commit"], route["prefix"])
    require(m203_tree == route["tree"], "Actual original M203 subtree differs")
    count = 0
    for row in table["rows"]:
        if row["object_transport"]["kind"] != "ordinary_git_file":
            continue
        for key in ("source_transport", "object_transport"):
            locator = row[key]
            require(locator["path"].startswith(route["prefix"] + "/") and
                    original.get(locator["path"]) == ("100644", locator["raw_pin"]["git_blob"]),
                    "Original M203 source/object path does not bind the selected blob")
            count += 1
    require(count == 10 and original.get(route["prefix"] + "/ROUTES.json") ==
            ("100644", table["m203_original_routes"]["git_blob"]),
            "Original M203 route metadata tree entry differs")
    return {"retained_carrier_tree": tree, "retained_carrier_entries": 90,
            "original_m203_commit": route["commit"], "original_m203_tree": m203_tree,
            "original_m203_source_object_entries": count,
            "carrier_or_object_payload_bytes_rehashed": False,
            "recorded_payload_sha256_values_recomputed": False}


def verify_route_correction(original_raw, selected_raw, correction):
    require(correction["schema"] == "p196.b3410.source-route-correction.v1" and
            correction["status"] == "TWO_LOCATORS_CORRECTED_UNCHANGED_SOURCE_OBJECT_IDENTITIES"
            and correction["accepted_records_changed"] is False and
            correction["provider_source_or_object_bytes_changed"] is False and
            correction["native_failure_claimed"] is False and
            len(correction["changes"]) == 2,
            "Original two-path correction scope differs")
    text = original_raw.decode("utf-8")
    for change in correction["changes"]:
        before, after = (json.dumps(change[k], ensure_ascii=False)
                         for k in ("original", "selected"))
        require(text.count(before) == 1, "Original locator correction is not unique")
        text = text.replace(before, after)
    require(text.encode("utf-8") == selected_raw,
            "Selected transport has changes beyond the two original path corrections")
    for change in reversed(correction["changes"]):
        before, after = (json.dumps(change[k], ensure_ascii=False)
                         for k in ("original", "selected"))
        require(text.count(after) == 1, "Inverse locator correction is not unique")
        text = text.replace(after, before)
    require(text.encode("utf-8") == original_raw, "Exact locator correction inverse differs")


def b3410_control(root):
    raw = {}
    for name, binding in BINDINGS.items():
        if binding["kind"].startswith("b3410"):
            raw[name] = read_metadata(root, name, binding["pin"])
    for name, p in SUPPORT_PINS.items():
        raw[name] = read_metadata(root, name, p)
    docs = {name: parse(body) for name, body in raw.items()}
    table_name = BASE + "/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"
    manifest_name = TRANSPORT + "/MANIFEST.json"
    table, manifest = docs[table_name], docs[manifest_name]
    plan_name = BASE + "/SELECTED129_DEPENDENCY_PLAN.json"
    plan = docs[plan_name]
    require(raw[plan_name] == raw[TRANSPORT + "/reference/source_plan.json"] and
            same_pin(table["selected_plan"], identity(raw[plan_name])),
            "Retained duplicate selected plans differ")
    table_rows(table, plan)
    manifest_control(manifest, table, plan)
    for field in ("provider_table", "source_plan", "original_transport",
                  "reused_metadata_review", "route_corrections",
                  "metadata_observations", "codec_note"):
        descriptor = manifest[field]
        path = TRANSPORT + "/" + evidence.safe_path(descriptor["path"])
        body = read_metadata(root, path, descriptor)
        if field == "provider_table":
            require(body == raw[table_name], "Duplicate closed-provider table differs")
        else:
            require(path in raw and body == raw[path], "Retained support mapping differs")
    original = raw[TRANSPORT + "/reference/original_transport.json"]
    correction = docs[TRANSPORT + "/route_corrections.json"]
    verify_route_correction(original, raw[table_name], correction)
    require(same_pin(correction["original_transport"], identity(original)) and
            same_pin(correction["corrected_transport"], identity(raw[table_name])),
            "Original correction pin joins differ")
    review = docs[TRANSPORT + "/reference/original_metadata_report.json"]
    require(review["status"] == "PASS_METADATA_ONLY_RECEIVER_INTAKE_PENDING" and
            (review["passed"], review["failed"]) == (3325, 0) and
            review["independent_controller_review_completed_for_receiver"] is False and
            review["fresh_receiver_preflight"] is False,
            "Original metadata review was upgraded")
    aliases = docs[TRANSPORT + "/carrier_aliases.proposed.json"]
    descriptor = docs[TRANSPORT + "/NORMALIZED_DESCRIPTOR.json"]
    require(same_pin(descriptor["decoder_contracts"],
                     identity(raw[TRANSPORT + "/decoder_contracts.json"])),
            "Recorded decoder-contract metadata pin differs")
    expected_aliases = exact_aliases(
        aliases, descriptor, table, identity(raw[table_name]),
        identity(raw[manifest_name]), identity(raw[plan_name]))
    disabled = docs[BASE + "/ACTIVATION.disabled.json"]
    require(disabled["enabled"] is False and disabled["activation_id"] is None and
            disabled["approved_preparation_commit"] is None and disabled["task"] is None and
            disabled["approved_task_id"] is None and
            all(disabled["required_actor"][k] is None for k in ("task", "fence", "expiresAt"))
            and disabled["source_plan"] == identity(raw[plan_name])["git_blob"] and
            disabled["transport_compact_manifest"] == identity(raw[manifest_name])["git_blob"]
            and disabled["closed_manifest_pin"] ==
            [identity(raw[table_name])["bytes"], identity(raw[table_name])["sha256"]],
            "Original disabled control binding was altered")
    tree_result = locator_tree_checks(root, table, manifest, expected_aliases)
    return {
        "status": "inspected-archive-metadata",
        "original_transport_status": table["status"],
        "original_manifest_status": manifest["status"],
        "original_target_status_at_manifest_creation": manifest["target"]["native_status"],
        "original_false_activation_retained": True,
        "provider_count": 129, "project_node_count": 130, "project_edges": 200,
        "exact_metadata_files_rehashed": len(raw) + 1,
        "locator_tree_checks": tree_result,
        "provider_raw_bytes_acquired": False, "archives_acquired_or_decoded": False,
        "historical_gate_qualification_upgraded": False,
        "receiver_current_availability_claimed": False,
        "compiler_acceptance_claimed": False, "fresh_native_admission_claimed": False,
        "note": "Pinned retained metadata and actual Git-tree locator relations only. "
                "Raw source/object SHA256 values and archive/member contents are not recomputed. "
                "Original historical control statuses are not a statement about later executions."}


def verify(root, name, value):
    require(name in BINDINGS, "Unreviewed historical control manifest path")
    root = Path(root).resolve(strict=True)
    require(root.is_dir(), "Missing repository root")
    binding = BINDINGS[name]
    actual = parse(read_metadata(root, name, binding["pin"]))
    require(actual == value and actual["schema"] == binding["schema"],
            "Historical control parsed value or schema differs")
    verify_helpers(root)
    if binding["kind"] == "snapshot":
        return snapshot_control(root, name, actual, binding)
    return b3410_control(root)


def inspect(name, value, rows, *, root):
    # Preserve the original generic snapshot dispatch for all other snapshot paths.
    # Only the two new B3410 schema families are closed to this fixed path allowlist.
    schemas = {binding["schema"] for binding in BINDINGS.values()
               if binding["kind"].startswith("b3410")}
    known = name in BINDINGS
    declared_schema = value.get("schema") if isinstance(value, dict) else None
    same_family = isinstance(declared_schema, str) and declared_schema in schemas
    if not known and not same_family:
        return None
    result = {"path": name, "schema": BINDINGS[name]["schema"] if known else declared_schema,
              "status": "needs-schema-review", "compiler_acceptance_claimed": False}
    try:
        result.update(verify(root, name, value))
    except (ValueError, TypeError, KeyError, IndexError, AttributeError, OSError,
            UnicodeError, OverflowError, RecursionError, subprocess.SubprocessError) as error:
        result["error"] = str(error)
    return result
