"""Validate the admitted original Native15 prefix as copy-only data.

The original old43 validator is a separate unchanged component. This module
never executes a compiler, checker, subprocess, network request, or ref action.
A complete Root admission is mandatory; the construction draft has none.
"""
import hashlib
import json

ORIGINAL_HEAD = "5f4d64d5b56c921a2e21beba0ed86e087d231f70"
ORIGINAL_RUN = "51948832002"
ORIGINAL_JOB = 160615882341
ORIGINAL_CONTROL_SHA256 = "642a68d9b3d20c2406a5a1bfd597053e9aafdf1308ea6f65b5a46e165ccde627"
COMPILER = "/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
CHECKER = "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
LIMITS = {"cpu_seconds": 1200, "memory_bytes": 8589934592, "wall_seconds": 1200}
PASS = "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def pin(raw):
    return {
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
    }


def at(value, pointer):
    for key in pointer:
        value = value[key]
    return value


def audit_text(row):
    require(row["audit_layout"] == "batched"
            and row["audit_query_order"] == "examples_then_queries",
            "Original Native15 audit rendering differs")
    return row["audit_header"] + "\n".join(row["type_examples"]) + "\n" + "".join(
        "#print axioms " + endpoint + "\n" for endpoint in row["endpoints"])


def _root_admission(spec, raw_by_path, original_rows, original_results):
    admission = spec.get("root_admission")
    require(isinstance(admission, dict), "Actual Root prefix admission is unresolved")
    require(admission["role"] == "ACTUAL_ROOT_ACCEPTANCE_NOT_COLLECTOR_OR_REVIEW_PROPOSAL",
            "An actual Root acceptance is required")
    raw = raw_by_path[admission["file"]]
    require(pin(raw) == admission["pin"], "Exact actual Root acceptance bytes differ")
    approval = json.loads(raw)
    expected_status = admission["expected_status"]
    require(expected_status == "ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT"
            and approval["schema"] == "p196-root-native15-original-prefix14-acceptance-v1",
            "Exact actual Root acceptance schema/status required")
    expected = {
        "status": expected_status,
        "original_candidate": ORIGINAL_HEAD,
        "original_workflow_run": int(ORIGINAL_RUN),
        "accepted_prefix_count": 14,
        "accepted_full_endpoint_count": 18,
        "old_native_processes": 0,
        "original_control_sha256": ORIGINAL_CONTROL_SHA256,
    }
    for index, (row, result) in enumerate(zip(original_rows[:14], original_results)):
        stem = "module_%02d_" % index
        expected.update({
            stem + "name": row["module"],
            stem + "source_sha256": row["source_sha256"],
            stem + "audit_sha256": row["audit_sha256"],
            stem + "object_sha256": result["object_sha256"],
            stem + "object_bytes": result["object_bytes"],
            stem + "full_endpoint_count": len(row["endpoints"]),
        })
    require(set(admission["role_pointers"]) == set(expected),
            "Complete actual Root semantic acceptance mapping is required")
    for name, expected_value in expected.items():
        require(at(approval, admission["role_pointers"][name]) == expected_value,
                "Actual Root acceptance semantic field differs: " + name)
    require(approval["accepted_original_stage_count"] == 42
            and approval["completed_import_closure"] == 57
            and approval["original_identity"]["job"] == ORIGINAL_JOB
            and approval["original_identity"]["attempt"] == 1
            and approval["original_plan"]["module_count"] == 15
            and approval["original_plan"]["full_endpoints"] == 19
            and approval["original_plan"]["actual_native_stages"] == 43,
            "Root full original context/stage accounting differs")
    require(len(approval["accepted_modules"]) == 14 and len(approval["full_endpoint_table"]) == 18,
            "Root complete accepted module/type tables required")
    for index, row in enumerate(original_rows[:14]):
        accepted = approval["accepted_modules"][index]
        require(accepted["status"] == "ACCEPTED_ORIGINAL_THREE_STAGE_FULL_AUDIT"
                and accepted["index"] == index and accepted["endpoints"] == row["endpoints"]
                and [entry["record"] for entry in accepted["records"]] == original_results[index]["records"],
                "Root complete original module/stage acceptance differs")
        endpoint_rows = [entry for entry in approval["full_endpoint_table"] if entry["module_index"] == index]
        require([entry["endpoint"] for entry in endpoint_rows] == row["endpoints"]
                and [entry["full_type_example"] for entry in endpoint_rows] == row["type_examples"],
                "Root exact expanded endpoint type acceptance differs")
    return admission["pin"]


def required_files(spec):
    require(isinstance(spec.get("root_admission"), dict),
            "Root admission is required before constructing a runnable prefix adapter")
    return set(spec["evidence"]) | {spec["root_admission"]["file"]}


def validate_prefix(spec, raw_by_path, material_by_module, base_spec, base_context, parse_axioms):
    require(spec["schema"] == "p196-native15-accepted-prefix14-copy-binding-v1"
            and spec["status"] == "READY_WITH_ACTUAL_ROOT_ACCEPTED_PREFIX14",
            "Native15 prefix authority is not ready")
    require(spec["original_candidate"] == ORIGINAL_HEAD
            and spec["original_run"] == ORIGINAL_RUN
            and spec["original_job"] == ORIGINAL_JOB
            and spec["original_attempt"] == 1,
            "Exact original Native15 attempt differs")
    require(required_files(spec) <= set(raw_by_path), "Original prefix evidence is missing")
    for name, expected in spec["evidence"].items():
        require(pin(raw_by_path[name]) == expected, "Original raw evidence identity differs: " + name)

    def body(name):
        require(name in spec["evidence"], "An unpinned original evidence file was requested")
        return raw_by_path[name]

    def value(name):
        return json.loads(body(name))

    control = value(spec["original_control_file"])
    run_control = value(spec["original_run_control_file"])
    original_input = value(spec["original_input_file"])
    root = value(spec["original_root_result_file"])
    runtime = value(spec["original_runtime_file"])
    require(pin(body(spec["original_control_file"]))["sha256"] == ORIGINAL_CONTROL_SHA256,
            "Original UTF-8 prepared control differs")
    require(control == run_control, "Original UTF-8 prepared and ASCII-escaped run controls differ in value")
    require(control["modules"] == original_input["modules"]
            and control["dependencies"] == original_input["dependencies"],
            "Original prepared/input metadata differ")
    rows = control["modules"]
    require(len(rows) == 15 and [row["module"] for row in rows] == spec["original_module_order"]
            and [len(row["endpoints"]) for row in rows] == spec["original_endpoint_counts"]
            and sum(len(row["endpoints"]) for row in rows) == 19,
            "The complete original15/full19 context is required")
    require(len(base_spec["dependencies"]) == 43
            and control["dependencies"] == base_spec["dependencies"]
            and control["runtime"] == base_spec["runtime"]
            and control["toolchain"] == base_spec["toolchain"]
            and control["checker_commit"] == base_spec["checker_commit"],
            "Original old43/runtime context differs")
    require(base_context["semantic_old_count"] == 43
            and base_context["native_processes"] == 0
            and base_context["dependency_compilations"] == 0
            and base_context["dependency_replays"] == 0,
            "The unchanged old43 validation must complete without native execution")
    require(root["status"] == "FAILED" and root["failed_module"] == rows[14]["module"]
            and root["native_processes"] == 43
            and root["source_commit"] == ORIGINAL_HEAD
            and root["workflow_run"] == ORIGINAL_RUN,
            "The original mixed outcome must remain unchanged")
    accepted = root["accepted_modules"]
    require(len(accepted) == 14 and sum(item["full_type_examples"] for item in accepted) == 18,
            "Exactly original prefix14/full18 is eligible for admission")
    admission_pin = _root_admission(spec, raw_by_path, rows, accepted)
    require(runtime["status"] == "EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"
            and runtime["artifact_id"] == 17786433755,
            "Original runtime hydration identity differs")
    for key in ("manifest_sha256", "export_receipt_sha256"):
        require(runtime[key] == control["runtime"][key], "Original runtime pin differs: " + key)
    require(runtime["native_processes_launched"] == runtime["runtime_builds"]
            == runtime["p196_compilations"] == runtime["p196_replays"]
            == runtime["proof_acceptance_credit"] == 0
            and runtime["destination"] == "/workspace/scratch/ffba608bf883/native_runtime"
            and runtime["source_workflow_catalogue_failure_preserved"] is True,
            "Hydration must preserve the exact original runtime without proof acceptance credit")
    require(value(spec["original_context_receipt_file"]) == base_context,
            "Original old43 validation receipt differs from unchanged current validation")
    prefix_names = [row["module"] for row in rows[:14]]
    require(spec["prefix_order"] == prefix_names
            and len(set(prefix_names)) == 14
            and set(material_by_module) == set(prefix_names)
            and not set(prefix_names) & set(base_spec["semantic_order"]),
            "Exact distinct original-prefix14 material set required")
    require(set(spec["dependencies"]) == set(prefix_names),
            "Exact admitted prefix14 dependency identities required")
    bindings = []
    require(len(spec["modules"]) == 14, "Exactly fourteen prefix module bindings required")
    for index, item in enumerate(spec["modules"]):
        row = rows[index]
        name = row["module"]
        require(item["index"] == index and item["module"] == name,
                "Original prefix order differs")
        result = value(item["result_file"])
        aggregate_item = dict(accepted[index])
        result_path = aggregate_item.pop("result_path")
        result_sha256 = aggregate_item.pop("result_sha256")
        require(result == aggregate_item and result["status"] == PASS,
                "Original complete module result differs from aggregate prefix")
        require(result_sha256 == pin(body(item["result_file"]))["sha256"]
                and result_path == item["aggregate_result_path"],
                "Original aggregate result path/hash differs")
        require(result["module"] == name and result["source_commit"] == ORIGINAL_HEAD
                and result["workflow_run"] == ORIGINAL_RUN
                and result["control_sha256"] == ORIGINAL_CONTROL_SHA256
                and result["driver_sha256"] == control["files"]["whole_parent_fifteen_gate.py"]["sha256"],
                "Original module/candidate/control/driver bindings differ")
        require(result["endpoints"] == row["endpoints"]
                and result["explicit_type_examples"] == row["type_examples"]
                and result["full_type_examples"] == len(row["endpoints"])
                and result["source_sha256"] == row["source_sha256"]
                and result["audit_sha256"] == row["audit_sha256"],
                "Original full endpoint/source/audit contract differs")
        require(result["original_source_commit"] == row["original_source_commit"]
                and result["original_source_packet_blob"] == row["source_origin"]["packet_blob"]
                and result["independent_source_review_blob"] == row["source_origin"]["review_blob"]
                and result["independent_source_review_blobs"] == row["source_origin"]["review_blobs"],
                "Original source review authority differs")
        require(result["native_processes"] == 3
                and result["dependency_compilations"] == result["dependency_replays"] == 0,
                "Original three-stage/zero-old-native accounting differs")
        require(value(item["control_file"]) == row, "Original per-module control differs")
        require(body(item["audit_file"]) == audit_text(row).encode("utf-8")
                and pin(body(item["audit_file"])) == item["audit"],
                "Original full literal audit rendering differs")
        material = material_by_module[name]
        require(set(material) == {".lean", ".olean"}, "Original prefix trace must not be invented")
        require(pin(material[".lean"]) == item["source"]
                and item["source"]["bytes"] == row["source_bytes"]
                and item["source"]["sha256"] == row["source_sha256"],
                "Original copied prefix source bytes differ")
        require(pin(material[".olean"]) == item["object"]
                and item["object"]["bytes"] == result["object_bytes"]
                and item["object"]["sha256"] == result["object_sha256"],
                "Original copied prefix object bytes differ")
        require(set(item["material"]) == {".lean", ".olean"}
                and all({key: item["material"][suffix][key] for key in ("bytes", "sha256", "git_blob")}
                        == item[role] for suffix, role in ((".lean", "source"), (".olean", "object"))),
                "Original prefix material locators differ")
        prior = [{"module": previous["module"],
                  "source_sha256": previous["source_sha256"],
                  "object_sha256": previous["object_sha256"],
                  "result_sha256": previous["result_sha256"]}
                 for previous in accepted[:index]]
        reuse = value(item["dependency_file"])
        require(reuse == {"original_dependencies": control["dependencies"],
                          "accepted_prior_targets": prior,
                          "dependency_compilations": 0, "dependency_replays": 0},
                "Original old43 and accepted-prefix context differs")
        require(len(result["records"]) == 3
                and [record["stage"] for record in result["records"]] == ["compile", "replay", "audit"],
                "Original compile/replay/audit records differ")
        work = "/home/runner/work/_temp/r91-q5-whole-parent-fifteen-run/work"
        source_path = work + "/" + name.replace(".", "/") + ".lean"
        object_path = work + "/" + name.replace(".", "/") + ".olean"
        audit_path = "/home/runner/work/_temp/" + item["original_audit_path"]
        commands = {
            "compile": [COMPILER, "-DwarningAsError=true", "-j1", "-o", object_path, source_path],
            "replay": [CHECKER, "-v", name],
            "audit": [COMPILER, "-DwarningAsError=true", "-j1", audit_path],
        }
        for stage, record in zip(("compile", "replay", "audit"), result["records"]):
            stage_files = item["stages"][stage]
            require(value(stage_files["receipt"]) == record,
                    "Original raw stage receipt differs")
            require(record["stage"] == stage and record["status"] == "PASS"
                    and record["exit_code"] == 0 and record["command"] == commands[stage]
                    and record["cwd"] == work and record["LEAN_PATH"] == work
                    and record["LEAN_NUM_THREADS"] == "1" and record["limits"] == LIMITS,
                    "Original strict native command/limits/outcome differ")
            require(record["source_sha256"] == row["source_sha256"]
                    and record["audit_source_sha256"] == row["audit_sha256"]
                    and record["dependency_reuse_sha256"] == pin(body(item["dependency_file"]))["sha256"]
                    and record["log_sha256"] == pin(body(stage_files["log"]))["sha256"]
                    and record["object_sha256"] == item["object"]["sha256"]
                    and record["object_bytes"] == item["object"]["bytes"],
                    "Original stage source/audit/context/log/object bindings differ")
            require(isinstance(record["seconds"], (int, float)) and record["seconds"] >= 0,
                    "Original stage timing is invalid")
            if stage in ("replay", "audit"):
                require(record["input_object_sha256"] == item["object"]["sha256"],
                        "Original same-object replay/audit binding differs")
            else:
                require("input_object_sha256" not in record, "Original new compile had a prior object")
        axioms = parse_axioms(body(item["stages"]["audit"]["log"]).decode("utf-8"), row["endpoints"])
        require(axioms == result["axioms"], "Original imported standard-axiom audit differs")
        dependency = {
            "status": "ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT",
            "source_sha256": item["source"]["sha256"],
            "object_sha256": item["object"]["sha256"],
            "acceptance_source_commit": ORIGINAL_HEAD,
            "acceptance_workflow_run": ORIGINAL_RUN,
            "acceptance_result_sha256": result_sha256,
            "acceptance_audit_sha256": item["audit"]["sha256"],
            "root_acceptance_sha256": admission_pin["sha256"],
            "original_batch_index": index,
            "original_batch_module_count": 15,
            "original_batch_full_endpoint_count": 19,
            "original_accepted_prefix_count": 14,
            "dependency_compilations": 0,
            "dependency_replays": 0,
        }
        require(spec["dependencies"][name] == dependency, "Current admitted prefix dependency differs")
        bindings.append({
            "index": index, "module": name, "source": item["source"], "object": item["object"],
            "audit": item["audit"], "result": pin(body(item["result_file"])),
            "full_endpoint_count": len(row["endpoints"]), "original_context_count": 43 + index,
            "original_source_packet": row["source_origin"]["packet_blob"],
            "original_source_reviews": row["source_origin"]["review_blobs"],
            "original_result_status": result["status"], "original_native_stages": 3,
            "reused_native_stages": 0, "trace": None, "axioms": axioms,
        })
    failed = spec["preserved_failure"]
    failure = value(failed["result_file"])
    compile_record = value(failed["compile_receipt_file"])
    require(failure["status"] == "FAILED" and failure["module"] == rows[14]["module"]
            and failure["source_commit"] == ORIGINAL_HEAD and failure["workflow_run"] == ORIGINAL_RUN
            and failure["native_processes_total"] == 43 and failure["completed_records"] == [],
            "Original final-target failure must remain unchanged")
    require(compile_record["stage"] == "compile" and compile_record["status"] == "FAIL"
            and compile_record["exit_code"] == 1
            and compile_record["source_sha256"] == rows[14]["source_sha256"]
            and compile_record["audit_source_sha256"] == rows[14]["audit_sha256"]
            and compile_record["log_sha256"] == pin(body(failed["compile_log_file"]))["sha256"]
            and "object_sha256" not in compile_record
            and "object_bytes" not in compile_record
            and "input_object_sha256" not in compile_record,
            "Original failed compile/source/raw log/no-object bindings differ")
    require(all(failed[name] == "ABSENT_FROM_ORIGINAL_ARCHIVE"
                for name in ("object_status", "replay_status", "audit_status")),
            "Original missing final object/replay/audit must remain explicit")
    return {
        "schema": "p196-native15-original-prefix14-validation-v1",
        "status": "EXACT_ROOT_ADMITTED_ORIGINAL_PREFIX14_VALIDATED_NO_NATIVE",
        "original_candidate": ORIGINAL_HEAD, "original_workflow_run": ORIGINAL_RUN,
        "original_workflow_job": ORIGINAL_JOB, "original_attempt": 1,
        "original_module_count": 15, "original_full_endpoint_count": 19,
        "original_control_sha256": ORIGINAL_CONTROL_SHA256,
        "original_aggregate_status": "FAILED", "original_attempted_stages": 43,
        "semantic_prefix_count": 14, "full_endpoint_count": 18,
        "original_successful_stage_count": 42, "root_admission": admission_pin,
        "semantic_prefix_modules": prefix_names, "bindings": bindings,
        "base_old_context": {"count": 43, "native_processes": 0},
        "failed_module_excluded": rows[14]["module"],
        "dependency_compilations": 0, "dependency_replays": 0, "native_processes": 0,
        "provider_proof_archives_downloaded": 0,
    }


def make_copy_receipt(spec, validation, material_by_module):
    require(validation["status"] == "EXACT_ROOT_ADMITTED_ORIGINAL_PREFIX14_VALIDATED_NO_NATIVE",
            "Genuine prefix validation must precede copying")
    files = {}
    for item in spec["modules"]:
        name = item["module"]
        for suffix, role in ((".lean", "source"), (".olean", "object")):
            identity = pin(material_by_module[name][suffix])
            require(identity == item[role], "Prefix copy byte identity differs")
            files["work/" + name.replace(".", "/") + suffix] = {
                "module": name, "suffix": suffix, **identity,
                "commit": item["material"][suffix]["commit"],
                "path": item["material"][suffix]["path"],
            }
    require(len(files) == 28, "Exactly twenty-eight prefix source/object copies required")
    return {
        "schema": "p196-native15-original-prefix14-copy-receipt-v1",
        "status": "EXACT_ORIGINAL_PREFIX_SOURCE_OBJECT_BYTES_COPIED",
        "root_admission": validation["root_admission"],
        "original_candidate": ORIGINAL_HEAD, "original_workflow_run": ORIGINAL_RUN,
        "semantic_old_module_count": 14, "copied_file_count": 28, "trace_file_count": 0,
        "files": files, "native_processes": 0,
        "dependency_compilations": 0, "dependency_replays": 0,
        "provider_proof_archives_downloaded": 0,
    }
