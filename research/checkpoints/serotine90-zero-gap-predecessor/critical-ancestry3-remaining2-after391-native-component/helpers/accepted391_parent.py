"""Authenticate actual391 originals; restore only its accepted five-file projection."""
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


def authenticate_parent391(gate, g):
    s, b, p = gate.scope, gate.binding, gate.scope["parent391"]
    require(p["state"] == "ROOT_AND_PEER_BOUND_ACTUAL391_ACCEPTED_FIRST_ONLY",
            "Original391 prefix authority remains unbound")
    actual_paths = set()
    for path in gate.inputs.rglob("*"):
        require(not path.is_symlink() and (path.is_file() or path.is_dir()), "Unsafe direct input")
        if path.is_file():
            actual_paths.add(path.relative_to(gate.inputs).as_posix())
    require(actual_paths == set(s["direct_input_paths"]) and len(actual_paths) == 41,
            "Direct input must contain exactly five context,31 native,two host,three authority files")

    def original(relative, expected):
        raw = g.read_pinned(gate.inputs, relative, expected, expected["bytes"], gate.protected_inputs)
        g.write_new(gate.evidence / "original391" / relative, raw, True)
        return raw

    root = g.load_json(original("authority/root-admission.json", p["root_admission_record"]),
                       "genuine391 Root prefix admission")
    peer = g.load_json(original("authority/independent-review.json", p["independent_review_record"]),
                       "genuine391 independent prefix review")
    for name, authority in (("root", root), ("peer", peer)):
        assertions = p[name + "_authority_assertions"]
        require(isinstance(assertions, list) and len(assertions) >= 3, "Missing fixed authority joins")
        for assertion in assertions:
            require(at_path(authority, assertion["path"]) == assertion["equals"],
                    "Changed authenticated391 " + name + " authority")
    require(identity(b["root_parent_admission_record"]) == identity(p["root_admission_record"])
            and identity(b["independent_parent_review_record"]) == identity(p["independent_review_record"]),
            "Current binding selected different parent authority")

    raws, native, separate = {}, {}, {}
    require(len(p["native_original_records"]) == 31 and len(p["separate_original_records"]) == 2,
            "Wrong original391 member count")
    for member, record in p["native_original_records"].items():
        raw = original("originals/native/" + member, record)
        raws[member] = raw
        if member.endswith(".json"):
            native[member] = g.load_json(raw, "original391 " + member)
    for member, record in p["separate_original_records"].items():
        separate[member] = g.load_json(original("originals/host/" + member, record), member)
    old_binding, old_copy = separate[p["original_binding_member"]], separate[p["original_copy_member"]]
    for key in ("source_commit", "base_commit", "run_id", "job_id", "attempt"):
        require(old_binding[key] == p["execution"][key] and old_copy[key] == p["execution"][key],
                "Original391 binding/copy execution mismatch")
    require(old_binding["schema"] == "p196-critical-ancestry3-run-binding-v1"
            and old_binding["state"] == "ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_ANCESTRY3"
            and old_binding["supplier_mode"] == "COPY_ONE_FOUNDATION_BUILD_ANCESTRY3"
            and identity(old_binding["controller_record"]) == identity(p["component_controller_record"])
            and identity(old_binding["scope_record"]) == identity(p["component_scope_record"])
            and old_binding["current_native_prior_attempts"] == 2,
            "Changed original391 native binding")
    require(old_copy["schema"] == "p196-critical-ancestry3-foundation-copy-v1"
            and identity(old_binding["foundation_copy_receipt_record"]) ==
                identity(p["separate_original_records"][p["original_copy_member"]])
            and old_copy["copied_files"] == s["foundation_context"],
            "Changed original391 exact Foundation copy")

    attempt = native["attempt-result.json"]
    require(attempt["schema"] == "p196-critical-ancestry3-attempt-v1"
            and attempt["status"] == "FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE"
            and attempt["last_started_stage"] == "04-compile"
            and attempt["completed_prefix_requires_separate_root_and_peer_admission"] is True
            and attempt["partial_object_presence_is_not_acceptance"] is True,
            "Original failed batch must not become a full ancestry acceptance")
    for key in ("source_commit", "base_commit", "run_id", "job_id", "attempt"):
        require(attempt[key] == p["execution"][key], "Original391 attempt execution mismatch")
    require(attempt["prior_native_costs"] == {"attempts": 2, "wall_seconds": 171, "cpu_seconds": 144}
            and attempt["prior_native_history"] == s["retry_history"]
            and attempt["current_retry_native_history"] == s["retry_history385"]
            and attempt["native_group_caps"] == s["native_group_caps"]
            and attempt["retained_prefix_native_runs"] == 0
            and attempt["provider_requests_by_component"] == 0
            and attempt["canonical_ledger_written"] is False and attempt["raw_export_errors"] == [],
            "Original391 historical debit or no-credit boundary changed")
    decimal_attempt = json.loads(raws["attempt-result.json"].decode("utf-8"), parse_float=Decimal)
    costs, lexemes = decimal_attempt["native_costs"], s["retry_history391"]["measured_cost_lexemes"]
    wall, cpu = costs["current_wall_seconds"], costs["current_measured_child_cpu_seconds"]
    require(wall == Decimal(lexemes["wall_seconds"])
            and cpu == Decimal(lexemes["measured_child_cpu_seconds"]) and wall >= 0 and cpu >= 0
            and int(wall.to_integral_value(rounding=ROUND_CEILING)) == 30
            and int(cpu.to_integral_value(rounding=ROUND_CEILING)) == 8
            and s["prior_native_costs"] == {"attempts": 3, "wall_seconds": 201, "cpu_seconds": 152},
            "Exact39130/8 ceilings must add to unchanged171/144")

    first = s["accepted_first"]
    stages = [native["stage-results/" + name + ".json"]
              for name in ("01-compile", "02-replay", "03-audit")]
    full_epoch, accepted = stages[2]["context_after"], p["accepted_context"]
    require(isinstance(full_epoch, dict) and len(full_epoch) == 9, "Missing original nine-file epoch")
    require(stages[0]["context_after"] == stages[1]["context_before"] ==
            stages[1]["context_after"] == stages[2]["context_before"] == full_epoch,
            "Original compile/replay/audit epochs differ")
    require(len(stages[0]["context_before"]) == 8
            and set(full_epoch) - set(stages[0]["context_before"]) == {first["context_object"]}
            and all(full_epoch[path] == record for path, record in stages[0]["context_before"].items()),
            "Original first compile altered an existing file")
    require(len(accepted) == 5 and len([path for path in accepted if path.endswith(".olean")]) == 2
            and set(full_epoch) - set(accepted) == set(p["excluded_uncompiled_context_paths"])
            and len(p["excluded_uncompiled_context_paths"]) == 4
            and {path: identity(full_epoch[path]) for path in accepted} == project(accepted),
            "Five-file projection differs from original nine-file epoch")
    for key in ("object", "source", "audit"):
        require(identity(full_epoch[first["context_" + key]]) == identity(first[key]),
                "Wrong accepted391 first source/object/full audit")

    def check_process(name, passing):
        process = native["stages/" + name + "/process-result.json"]
        started = native["stages/" + name + "/started.json"]
        require(process["schema"] == "p196-original18-owned-stage-result-v1"
                and started["schema"] == "p196-original18-owned-stage-start-v1"
                and process["name"] == name == started["name"]
                and process["source_commit"] == p["execution"]["source_commit"] == started["source_commit"]
                and process["command"] == started["command"] and process["environment"] == started["environment"]
                and process["cwd"] == started["cwd"]
                and process["timed_out"] is False and process["stream_limit_exceeded"] is False
                and process["raw_streams_complete"] is True and process["interrupted_signal"] is None
                and process["cleanup_error"] is None and process["residual_group_after_leader_exit"] is False
                and process["virtual_memory_bytes"] == 8589934592 and process["default_stack_unchanged"] is True,
                "Original process/start/strict-resource mismatch")
        for stream in ("stdout", "stderr"):
            require(identity(process[stream]) == identity(p["native_original_records"][
                    "stages/" + name + "/" + stream + ".bin"]), "Original stream identity mismatch")
        if passing:
            require(process["status"] == "PASS" and process["returncode"] == 0
                    and process["failure"] is None and process["warning_seen"] is False,
                    "Original accepted process did not pass strictly")
        else:
            require(process["status"] == "FAILED" and process["returncode"] == 1,
                    "Original second compiler failure changed")
        return process

    for name, kind, stage in zip(("01-compile", "02-replay", "03-audit"), ("compile", "replay", "audit"), stages):
        process = check_process(name, True)
        require(stage["schema"] == "p196-original18-native-stage-v1" and stage["status"] == "PASS"
                and stage["module"] == first["module"] and stage["classification"] == "NEW_SOURCE"
                and stage["kind"] == kind and stage["process"] == process and stage["command"] == process["command"]
                and stage["error"] is None and stage["canonical_replay_key"] is None
                and stage["ledger_written"] is False and stage["trace_synthesized"] is False,
                "Original accepted first triple changed")
        inputs = native["stage-inputs/" + name + ".json"]
        require(inputs["context_before"] == stage["context_before"]
                and inputs["direct_dependency_objects"] == stage["direct_dependency_objects"]
                and inputs["module"] == first["module"], "Original stage inputs differ")
        require(set(stage["direct_dependency_objects"]) == {s["foundation"]["module"]}
                and identity(stage["direct_dependency_objects"][s["foundation"]["module"]]) ==
                    identity(s["foundation"]["object"]), "Original first dependency changed")
        if kind in ("compile", "audit"):
            observed = g.observed_axioms(raws["stages/" + name + "/stdout.bin"] + b"\n" +
                       raws["stages/" + name + "/stderr.bin"], first["endpoints"], s["allowed_axioms"])
            require(stage["observed_axioms"] == observed, "Original full6+6 observations differ")
        else:
            require(stage["observed_axioms"] is None and stage["context_before"] == stage["context_after"]
                    and process["command"][-2:] == ["-v", first["module"]], "Original replay changed")
    require(stages[0]["observed_axioms"] == stages[2]["observed_axioms"],
            "Original first compiler/audit observations differ")
    failed = native["stage-results/04-compile.json"]
    check_process("04-compile", False)
    require(failed["status"] == "FAILED" and failed["kind"] == "compile"
            and failed["module"] == s["targets"][0]["module"]
            and failed["process"] is None and failed["context_after"] is None
            and failed["context_before"] == full_epoch, "Original failed second stage changed")
    require(len(attempt["completed_stage_records"]) == 4
            and [row["name"] for row in attempt["completed_stage_records"]] ==
                ["01-compile", "02-replay", "03-audit", "04-compile"]
            and [row["status"] for row in attempt["completed_stage_records"]] == ["PASS", "PASS", "PASS", "FAILED"],
            "Original completed-prefix stages differ")
    for row in attempt["completed_stage_records"]:
        require(identity(row["record"]) == identity(p["native_original_records"][
                "stage-results/" + row["name"] + ".json"]), "Original stage-index differs")
    require(set(attempt["accepted_fresh_modules"]) == {first["module"]}
            and set(attempt["present_fresh_objects"]) == {first["module"]}
            and identity(attempt["present_fresh_objects"][first["module"]]) == identity(first["object"]),
            "Failed second source cannot supply an accepted object")
    accepted_first = attempt["accepted_fresh_modules"][first["module"]]
    require(accepted_first["status"] == "STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"
            and identity(accepted_first["source"]) == identity(first["source"])
            and identity(accepted_first["object"]) == identity(first["object"])
            and accepted_first["endpoints"] == first["endpoints"]
            and accepted_first["full_statements"] == first["full_statements"]
            and accepted_first["observed_axioms"] == stages[2]["observed_axioms"]
            and accepted_first["source_observed_axioms"] == stages[0]["observed_axioms"]
            and accepted_first["canonical_replay_key"] is None and accepted_first["ledger_written"] is False,
            "Original accepted full interface differs")
    compiler = native["compiler-before-native.json"]
    require(compiler["schema"] == "p196-original18-exact-compiler-observation-v1"
            and compiler["status"] == "EXACT_VERSION_PASSED" and compiler["phase"] == "before-native"
            and compiler["version"] == s["runtime"]["expected_version"]
            and compiler["lean_identity"]["sha256"] == s["runtime"]["lean_sha256"]
            and compiler["process"] == check_process("compiler-before-native", True)
            and "compiler-after-native.json" not in native, "Original compiler changed or synthesized")
    foundation_validation = native["critical-ancestry3-foundation-validation.json"]
    require(foundation_validation["schema"] == "p196-critical-ancestry3-foundation-validation-v1"
            and foundation_validation["status"] == "EXACT_ONE_FOUNDATION_SOURCE_OBJECT_RESTORED_ONLY"
            and foundation_validation["initial_context_records"] == stages[0]["context_before"]
            and identity(foundation_validation["current_copy_receipt_record"]) ==
                identity(p["separate_original_records"][p["original_copy_member"]]),
            "Original391 initial Foundation restoration differs")

    validation_raw = original("authority/host-current391-input-validation.json", b["host_input_validation_record"])
    validation = g.load_json(validation_raw, "current authenticated391 direct-input receipt")
    require(validation["schema"] == "p196-critical-ancestry3-current391-input-validation-v1"
            and validation["status"] == "WHOLE391_AUTHENTICATED_ACCEPTED_FIRST_CONTEXT_2_OBJECTS_5_FILES_SELECTED",
            "Wrong direct391 input receipt")
    for key in ("source_commit", "base_commit", "run_id", "job_id", "attempt"):
        require(validation["current_execution"][key] == b[key], "Restoration/current execution differs")
    require(validation["parent_execution"] == p["execution"]
            and identity(validation["current_carrier_record"]) == identity(b["current_carrier_record"])
            and identity(validation["primary_binding_record"]) == identity(p["primary_binding_record"])
            and identity(validation["original_stage03_record"]) ==
                identity(p["native_original_records"]["stage-results/03-audit.json"])
            and validation["original_stage03_context"] == full_epoch
            and project(validation["accepted_context"]) == project(accepted)
            and sorted(validation["excluded_uncompiled_context_paths"]) == sorted(p["excluded_uncompiled_context_paths"])
            and project(validation["native_original_records"]) == project(p["native_original_records"])
            and project(validation["separate_original_records"]) == project(p["separate_original_records"])
            and identity(validation["root_admission_record"]) == identity(p["root_admission_record"])
            and identity(validation["independent_review_record"]) == identity(p["independent_review_record"]),
            "Direct-input receipt changed original391 context or authority")
    runtime_zip = identity(validation["exact_runtime_zip_record"])
    require(runtime_zip == identity(p["exact_runtime_zip_record"])
            and runtime_zip["sha256"] == s["runtime"]["zip_sha256"]
            and 0 < runtime_zip["bytes"] <= s["runtime"]["zip_max_bytes"]
            and validation["runtime_materialization"]["manifest_sha256"] == s["runtime"]["manifest_sha256"]
            and validation["runtime_materialization"]["regular_file_count"] == s["runtime"]["regular_file_count"]
            and validation["all_original_members_authenticated"] is True
            and validation["failed_stage04_context_after_is_null"] is True
            and validation["failed_stage04_process_is_null"] is True
            and validation["accepted_dependency_compiles"] == 0 and validation["accepted_dependency_replays"] == 0
            and validation["accepted_dependency_audits"] == 0 and validation["historical_archive_extractions"] == 0
            and validation["provider_requests_by_native_component"] == 0,
            "Direct391 runtime or no-rerun/no-extraction boundary differs")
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
    require(len(gate.parent_snapshot) == 5 and len(gate.objects) == 2
            and project(gate.parent_snapshot) == project(accepted), "Restored391 context is not2/5")
    return {"schema": "p196-critical-ancestry3-accepted391-parent-validation-v1",
            "status": "AUTHENTICATED_ORIGINAL391_FIRST_TRIPLE_RESTORED_TWO_OBJECTS_FIVE_FILES",
            "parent_execution": p["execution"], "root_admission_record": p["root_admission_record"],
            "independent_review_record": p["independent_review_record"],
            "current_input_validation_record": gate.parent_validation_record,
            "original_stage03_record": p["native_original_records"]["stage-results/03-audit.json"],
            "original_stage03_context": full_epoch, "accepted_context_identity": accepted,
            "restored_parent_context_epoch": gate.parent_snapshot,
            "restored_parent_object_epoch": gate.parent_objects,
            "excluded_uncompiled_context_paths": p["excluded_uncompiled_context_paths"],
            "original_native_records": p["native_original_records"],
            "original_separate_records": p["separate_original_records"],
            "original391_batch_outcome": "FAILURE",
            "failed_stage04_process_is_null": True, "failed_stage04_context_after_is_null": True,
            "accepted_first_object_preserved": True, "accepted_dependency_compiles": 0,
            "accepted_dependency_replays": 0, "accepted_dependency_audits": 0,
            "historical_archive_extractions": 0, "provider_requests_by_component": 0,
            "canonical_ledger_written": False}
