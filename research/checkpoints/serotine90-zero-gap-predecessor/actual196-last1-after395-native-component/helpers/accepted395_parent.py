"""Authenticate admitted395 authority and restore only its exact eight-file projection."""
from decimal import Decimal, ROUND_CEILING
import json


def require(value, message):
    if not value:
        raise RuntimeError(message)


def identity(record):
    require(isinstance(record, dict), "Missing original fingerprint")
    count = record.get("bytes", record.get("size"))
    require(type(count) is int and count >= 0, "Invalid original byte count")
    require("bytes" not in record or "size" not in record
            or record["bytes"] == record["size"], "Conflicting original byte counts")
    git = record.get("git_blob", record.get("computed_git_blob"))
    require(isinstance(git, str) and len(git) == 40
            and isinstance(record.get("sha256"), str) and len(record["sha256"]) == 64,
            "Incomplete original identity")
    return {"bytes": count, "sha256": record["sha256"], "git_blob": git}


def project(records):
    return {path: identity(record) for path, record in records.items()}


def at_path(value, path):
    for key in path:
        require(isinstance(value, dict) and key in value, "Missing pinned authority field")
        value = value[key]
    return value


def authored_numbers(value):
    """Decode integer tags only inside already-pinned authored reports."""
    if isinstance(value, list):
        return [authored_numbers(item) for item in value]
    if not isinstance(value, dict):
        return value
    if "$p196_json_number" in value:
        require(set(value) == {"$p196_json_number", "source"}
                and value["$p196_json_number"] == "unsafe-integer"
                and isinstance(value["source"], str), "Unexpected authored number tag")
        number = int(value["source"])
        require(str(number) == value["source"], "Noncanonical authored integer")
        return number
    return {key: authored_numbers(item) for key, item in value.items()}


def authenticate_parent395(gate, g):
    s, b, p = gate.scope, gate.binding, gate.scope["parent395"]
    require(p["state"] == "ROOT_AND_PEER_ADMITTED_ACCEPTED395_THREE_OBJECTS_EIGHT_FILES",
            "Accepted395 authority is unbound")
    actual_paths = set()
    for path in gate.inputs.rglob("*"):
        require(not path.is_symlink() and (path.is_file() or path.is_dir()), "Unsafe direct input")
        if path.is_file():
            actual_paths.add(path.relative_to(gate.inputs).as_posix())
    require(actual_paths == set(s["direct_input_paths"]) and len(actual_paths) == 13,
            "Direct input must contain exactly eight accepted files and five authority/validation originals")

    def original(relative, expected):
        raw = g.read_pinned(gate.inputs, relative, expected, expected["bytes"], gate.protected_inputs)
        g.write_new(gate.evidence / "original395" / relative, raw, True)
        return raw

    adoption = g.load_json(original("authority/root-adoption.original.json", p["root_adoption_record"]),
                           "final395 Root adoption")
    root = g.load_json(original("authority/root-prefix.original.json", p["root_prefix_record"]),
                       "genuine395 Root prefix review")
    peer = g.load_json(original("authority/independent-review.original.json", p["independent_review_record"]),
                       "genuine395 independent prefix review")
    stage_raw = original("authority/stage03.original.json", p["original_stage03_record"])
    stage = g.load_json(stage_raw, "genuine395 complete original03 audit")
    require(adoption["schema"] == "p196-root179-actual395-final-root-adoption-v1"
            and adoption["status"] == "ROOT_AND_PEER_ADMITTED_GENERIC_TRIPLE_ONLY"
            and root["schema"] == "p196-root179-actual395-partial-native-admission-v1"
            and root["status"] == "ROOT_ADMITTED_GENERIC_THREE_ENDPOINTS_ONLY_INDEPENDENT_ACTUAL_PENDING"
            and peer["schema"] == "p196-zero-gap-independent-actual395-completed-generic-prefix-review-v1"
            and peer["status"] == "PASS_INDEPENDENT_ACTUAL395_ONE_GENERIC_MODULE_THREE_FULL_ENDPOINTS_ONLY",
            "Changed exact past authority schemas or historical statuses")
    require(identity(adoption["root_partial_admission"]) == identity(p["root_prefix_record"])
            and identity(adoption["independent_review"]) == identity(p["independent_review_record"])
            and identity(peer["root_partial_record"]) == identity(p["root_prefix_record"])
            and identity(b["root_parent_admission_record"]) == identity(p["root_adoption_record"])
            and identity(b["independent_parent_review_record"]) == identity(p["independent_review_record"]),
            "Current binding or final395 authority chain differs")
    for authority in (adoption, root, peer):
        require(authority["execution"] == p["execution"]
                and project(authority["accepted_context"]) == project(p["accepted_context"])
                and authority["accepted_context_files"] == 8
                and authority["accepted_context_objects"] == 3
                and authority["cumulative_conservative_debit"] == s["prior_native_costs"],
                "Changed admitted395 execution, exact context or cumulative debit")
    require(adoption["module"] == root["accepted_module"] == peer["accepted_module"] == p["accepted_generic_module"]
            and adoption["full_endpoints"] == root["full_endpoints"] == peer["full_endpoints"] == p["accepted_generic_endpoints"]
            and adoption["full_statements"] == root["full_statements"] == peer["full_statements"] == p["accepted_generic_statements"]
            and adoption["full_endpoint_count"] == root["full_endpoint_count"] == peer["full_endpoint_count"] == 3
            and adoption["explicit_argument_count"] == root["explicit_argument_count"] == peer["explicit_argument_count"] == 10,
            "The admitted generic full5/full5/full0 interface changed")
    for field, path_field in (("source", "generic_context_source"), ("object", "generic_context_object"),
                              ("audit", "generic_context_audit")):
        expected = p["accepted_context"][p[path_field]]
        require(identity(adoption[field]) == identity(root["accepted_" + field]) ==
                identity(peer["accepted_" + field]) == identity(expected),
                "Accepted generic source/object/audit differs")
    require(adoption["failed_wrapper_new_credit"] == 0 and adoption["wrapper_repair_compiled"] is False
            and adoption["full_batch_admission"] is False
            and root["failed_or_dependent_endpoint_credit"] == 0
            and root["full_component_admission"] is False and peer["full_component_admission"] is False
            and peer["failed_object_admitted"] is False
            and peer["failed_stage"] == root["failed_stage"] == "04-compile"
            and peer["failed_stage_embedded_process"] is None and peer["failed_stage_context_after"] is None
            and peer["failed_module"] == root["failed_module"] == s["targets"][0]["module"]
            and identity(peer["failed_source"]) == identity(p["failed_wrapper_source"])
            and identity(adoption["wrapper_repair_source"]) == identity(s["targets"][0]["source"])
            and adoption["accepted391_dependency_native_reruns"] == 0
            and peer["accepted391_native_reruns"] == 0,
            "The failed original wrapper cannot become an accepted object or endpoint")

    history = s["retry_history395"]
    require(root["current_measured_cost_lexemes"] == peer["current_measured_cost_lexemes"] ==
                adoption["measured_current_costs"] == history["measured_cost_lexemes"]
            and root["previous_conservative_debit"] == peer["previous_conservative_debit"] == history["previous_charge"]
            and root["current_conservative_debit"] == peer["current_conservative_debit"] == history["current_charge"]
            and root["remaining_native_budget"] == peer["remaining_native_budget"] ==
                adoption["remaining_ancestry_native_budget"] == history["remaining_budget"]
            and root["native_group_caps"] == peer["native_group_caps"] == s["native_group_caps"]
            and root["charged_integers_are_measurements"] is False
            and peer["charged_integers_are_measurements"] is False
            and history["charged_integers_are_measurements"] is False,
            "Exact395 measured lexemes and conservative charges differ")
    wall = Decimal(history["measured_cost_lexemes"]["wall_seconds"])
    cpu = Decimal(history["measured_cost_lexemes"]["measured_child_cpu_seconds"])
    require(wall == Decimal("29.358157342") and cpu == Decimal("4.507999") and wall > 0 and cpu > 0
            and int(wall.to_integral_value(rounding=ROUND_CEILING)) == 30
            and int(cpu.to_integral_value(rounding=ROUND_CEILING)) == 5
            and history["previous_charge"] == {"attempts": 3, "wall_seconds": 201, "cpu_seconds": 152}
            and history["current_charge"] == {"attempts": 1, "wall_seconds": 30, "cpu_seconds": 5}
            and s["prior_native_costs"] == {"attempts": 4, "wall_seconds": 231, "cpu_seconds": 157}
            and history["cumulative_charge"] == s["prior_native_costs"]
            and history["remaining_budget"] == {"wall_seconds": 969, "cpu_seconds": 1043}
            and s["full28_native_costs_included"] is False,
            "Only exact ancestry costs may be charged to the fixed1200 group")

    require(identity(adoption["original_stage03_record"]) == identity(peer["original_stage03_record"]) ==
                identity(root["original_stage03_original"]["record"]) == identity(p["original_stage03_record"])
            and root["original_stage03_original"]["body"].encode("utf-8") == stage_raw,
            "Complete original03 raw bytes differ from admitted395 authority")
    full_epoch, accepted = stage["context_after"], p["accepted_context"]
    require(stage["schema"] == "p196-original18-native-stage-v1" and stage["status"] == "PASS"
            and stage["classification"] == "NEW_SOURCE" and stage["kind"] == "audit"
            and stage["module"] == p["accepted_generic_module"] and stage["error"] is None
            and stage["context_before"] == full_epoch
            and authored_numbers(root["original_stage03_context"]) == full_epoch
            and authored_numbers(peer["original_completed_context"]) == full_epoch
            and stage["canonical_replay_key"] is None and stage["ledger_written"] is False
            and stage["trace_synthesized"] is False,
            "Original395 complete ten-file epoch or full imported audit differs")
    process = stage["process"]
    require(isinstance(process, dict) and process["status"] == "PASS"
            and process["returncode"] == 0 and process["failure"] is None
            and process["name"] == "03-audit" and process["source_commit"] == p["execution"]["source_commit"]
            and process["command"] == stage["command"]
            and process["timed_out"] is False and process["warning_seen"] is False
            and process["stream_limit_exceeded"] is False and process["raw_streams_complete"] is True
            and process["interrupted_signal"] is None and process["cleanup_error"] is None
            and process["residual_group_after_leader_exit"] is False
            and process["virtual_memory_bytes"] == 8589934592 and process["default_stack_unchanged"] is True,
            "Admitted original03 process is not a genuine strict pass")
    require(stage["observed_axioms"] == peer["observed_axioms"]
            and set(stage["observed_axioms"]) == set(p["accepted_generic_endpoints"])
            and all(set(values) <= set(s["allowed_axioms"]) for values in stage["observed_axioms"].values())
            and peer["completed_native_stages"] == ["01-compile", "02-replay", "03-audit"]
            and peer["attempted_native_stages"] == ["01-compile", "02-replay", "03-audit", "04-compile"],
            "Admitted full generic interface or original partial batch differs")
    require(len(full_epoch) == 10 and len(accepted) == 8
            and len([name for name in accepted if name.endswith(".olean")]) == 3
            and set(full_epoch) - set(accepted) == set(p["excluded_uncompiled_context_paths"])
            and len(p["excluded_uncompiled_context_paths"]) == 2
            and {name: identity(full_epoch[name]) for name in accepted} == project(accepted)
            and adoption["excluded_uncompiled_paths"] == root["excluded_uncompiled_context_paths"] ==
                peer["excluded_uncompiled_context_paths"] == p["excluded_uncompiled_context_paths"]
            and s["targets"][0]["context_object"] not in full_epoch
            and identity(full_epoch[s["targets"][0]["context_source"]]) == identity(p["failed_wrapper_source"])
            and identity(full_epoch[s["targets"][0]["context_audit"]]) == identity(s["targets"][0]["audit"]),
            "Accepted eight-file projection or the two excluded failed-source/audit paths differ")
    require(adoption["current_primary_artifact"] == root["current_primary_artifact"] ==
                peer["current_primary_artifact"] == p["historical_primary_artifact"]
            and identity(adoption["current_primary_binding"]) ==
                identity(root["current_primary_binding_record"]) ==
                identity(peer["current_primary_binding_record"]) == identity(p["historical_primary_binding_record"]),
            "Historical395 custody references differ")

    validation_raw = original("authority/host-accepted395-input-validation.json", b["host_input_validation_record"])
    validation = g.load_json(validation_raw, "current accepted395 input validation")
    require(set(validation) == set(s["host_input_validation_contract"]["required_fields"])
            and validation["schema"] == "p196-actual196-last1-accepted395-input-validation-v1"
            and validation["status"] == "AUTHENTICATED_ACCEPTED395_CONTEXT_3_OBJECTS_8_FILES_FOR_LAST1",
            "Wrong complete current accepted395 validation")
    execution_keys = ("source_commit", "base_commit", "run_id", "job_id", "attempt")
    require(set(validation["current_execution"]) == set(execution_keys)
            and all(validation["current_execution"][key] == b[key] for key in execution_keys),
            "Current materialization execution differs")
    physical_parent = validation["parent_execution"]
    require(isinstance(physical_parent, dict)
            and set(physical_parent) == set(execution_keys) | {"terminal_conclusion"}
            and physical_parent["terminal_conclusion"] in ("success", "failure")
            and all(isinstance(physical_parent[key], str) and len(physical_parent[key]) == 40
                    for key in ("source_commit", "base_commit"))
            and all(type(physical_parent[key]) is int and physical_parent[key] > 0
                    for key in ("run_id", "job_id"))
            and physical_parent["attempt"] == 1,
            "Future physical-parent execution must be genuinely supplied")
    require(validation["accepted395_execution"] == p["execution"]
            and identity(validation["current_carrier_record"]) == identity(b["current_carrier_record"])
            and identity(validation["root_parent_admission_record"]) == identity(p["root_adoption_record"])
            and identity(validation["root_prefix_review_record"]) == identity(p["root_prefix_record"])
            and identity(validation["independent_parent_review_record"]) == identity(p["independent_review_record"])
            and identity(validation["original_stage03_record"]) == identity(p["original_stage03_record"])
            and validation["original_stage03_context"] == full_epoch
            and project(validation["accepted_context"]) == project(accepted)
            and validation["accepted_context_objects"] == 3
            and validation["accepted_context_files"] == 8
            and validation["excluded_uncompiled_context_paths"] == p["excluded_uncompiled_context_paths"],
            "Current receipt changed accepted395 provenance or confused historical and physical carriers")
    for key in ("primary_binding_record", "parent_custody_validation_record", "runtime_materialization_record"):
        require(identity(validation[key])["bytes"] > 0, "Missing current physical-custody identity: " + key)
    runtime_zip = identity(validation["exact_runtime_zip_record"])
    require(runtime_zip == identity(p["exact_runtime_zip_record"])
            and runtime_zip["sha256"] == s["runtime"]["zip_sha256"]
            and 0 < runtime_zip["bytes"] <= s["runtime"]["zip_max_bytes"]
            and validation["runtime_manifest_sha256"] == s["runtime"]["manifest_sha256"]
            and validation["runtime_regular_file_count"] == s["runtime"]["regular_file_count"]
            and validation["input_file_count"] == 13
            and validation["all_current_carrier_members_authenticated"] is True
            and validation["all_accepted_context_members_authenticated"] is True
            and validation["original_stage03_context_preserved"] is True
            and validation["failed_wrapper_object_installed"] is False
            and validation["ancestry_prior_native_costs"] == s["prior_native_costs"]
            and validation["full28_native_costs_included"] is False
            and validation["full28_target_objects_installed"] == 0
            and validation["accepted_dependency_compiles"] == 0
            and validation["accepted_dependency_replays"] == 0
            and validation["accepted_dependency_audits"] == 0
            and validation["historical_archive_extractions"] == 0
            and validation["historical_archive_endpoint_requests"] == 0
            and validation["provider_requests_by_native_component"] == 0
            and validation["native_processes_by_reader"] == 0
            and validation["native_acceptance_claimed"] is False,
            "Current exact runtime, ancestry charge or no-rerun boundary differs")
    gate.original_parent_context = full_epoch
    gate.parent_validation_record = g.byte_identity(validation_raw)
    for relative, expected in accepted.items():
        raw = g.read_pinned(gate.inputs, "context/" + relative, expected, expected["bytes"], gate.protected_inputs)
        installed = gate.install(relative, raw)
        if relative.endswith(".olean"):
            gate.objects[relative[:-6].replace("/", ".")] = installed
        else:
            gate.context_fixed[relative] = installed
    gate.parent_snapshot, gate.parent_objects = gate.context_snapshot(), dict(gate.objects)
    require(len(gate.parent_snapshot) == 8 and len(gate.objects) == 3
            and project(gate.parent_snapshot) == project(accepted), "Restored395 context is not3/8")
    return {"schema": "p196-actual196-last1-accepted395-parent-validation-v1",
            "status": "ADMITTED395_EIGHT_FILES_THREE_OBJECTS_RESTORED_NO_ACCEPTED_NATIVE_RERUN",
            "parent_execution": p["execution"], "current_physical_parent_execution": physical_parent,
            "root_adoption_record": p["root_adoption_record"], "root_prefix_record": p["root_prefix_record"],
            "independent_review_record": p["independent_review_record"],
            "current_input_validation_record": gate.parent_validation_record,
            "original_stage03_record": p["original_stage03_record"],
            "original_stage03_context": full_epoch, "accepted_context_identity": accepted,
            "restored_parent_context_epoch": gate.parent_snapshot,
            "restored_parent_object_epoch": gate.parent_objects,
            "excluded_uncompiled_context_paths": p["excluded_uncompiled_context_paths"],
            "original395_batch_outcome": "FAILURE", "failed_wrapper_object_installed": False,
            "accepted_dependency_compiles": 0, "accepted_dependency_replays": 0,
            "accepted_dependency_audits": 0, "historical_archive_extractions": 0,
            "provider_requests_by_component": 0, "canonical_ledger_written": False,
            "prior_native_costs": s["prior_native_costs"], "full28_native_costs_included": False}
