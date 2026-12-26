"""Validate the admitted original Physical4 R2 prefix as copy-only data.

The original old3 validator is a separate unchanged component. This module
never executes a compiler, checker, subprocess, network request, or ref action.
The exact separate Root prefix1 admission and independent original review are mandatory.
"""
import hashlib
import json

ORIGINAL_HEAD = "884f6d51c1f106dbb0c8ba17a7096813020dd21c"
ORIGINAL_RUN = "51965751021"
ORIGINAL_JOB = 160668996244
ORIGINAL_CONTROL_SHA256 = "5bf729f115f638c8c420ff99ed9321b52dbb5fa70cd75d8602dc481984b4798c"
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
            "Original Physical4 R2 audit rendering differs")
    return row["audit_header"] + "\n".join(row["type_examples"]) + "\n" + "".join(
        "#print axioms " + endpoint + "\n" for endpoint in row["endpoints"])


def _root_admission(spec, raw_by_path, original_rows, original_results):
    admission = spec.get("root_admission")
    require(isinstance(admission, dict)
            and admission["role"] == "ACTUAL_ROOT_ACCEPTANCE_NOT_COLLECTOR_OR_REVIEW_PROPOSAL",
            "A genuine separate Root acceptance is mandatory")
    raw = raw_by_path[admission["file"]]
    require(pin(raw) == admission["pin"] == {
        "bytes": 20741,
        "sha256": "cd327a4891bb6a750157f51413c0605be3398e898dc53fa186a3b2b44a380ce3",
        "git_blob": "7a7546a5cc439f909b9339d7135aebafef64ac1f"},
        "Actual immutable Root prefix1 admission differs")
    approval = json.loads(raw)
    require(approval["schema"] == "p196-root-mirrored-next-original-prefix1-acceptance-v1"
            and approval["status"] == "ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT"
            and approval["candidate"] == ORIGINAL_HEAD
            and approval["run_id"] == int(ORIGINAL_RUN)
            and approval["job_id"] == ORIGINAL_JOB and approval["attempt"] == 1,
            "Exact Root acceptance identity/status required")
    item, row = spec["modules"][0], original_rows[0]
    result = json.loads(raw_by_path[item["result_file"]])
    original_control = json.loads(raw_by_path[spec["original_control_file"]])
    require(approval["module"] == row["module"] and approval["endpoints"] == row["endpoints"]
            and approval["argument_counts"] == [32, 29]
            and approval["source"] == item["source"] and approval["audit"] == item["audit"]
            and approval["object"] == item["object"] and approval["trace"] is None,
            "Root exact source/object/full2 endpoint acceptance differs")
    require(approval["full_type_examples"] == row["type_examples"]
            and approval["original_stage_table"] == result["records"]
            and approval["axioms"] == result["axioms"]
            and approval["original_module_result"] == pin(raw_by_path[item["result_file"]])
            and original_results[0]["result_sha256"] == approval["original_module_result"]["sha256"],
            "Root complete original types/stages/result must match actual original bytes")
    require(approval["scope"] == {
        "original_plan_modules": 4, "original_plan_full_endpoints": 8,
        "original_attempted_native_stages": 4, "accepted_new_modules": 1,
        "accepted_full_endpoints": 2, "successful_new_native_stages": 3,
        "old_modules": 3, "old_native_stages": 0, "accepted_import_closure": 4},
        "Root original4/full8 and accepted1/full2 context differs")
    require(approval["original_prepared_control"] == pin(raw_by_path[spec["original_control_file"]])
            and approval["original_run_control"] == pin(raw_by_path[spec["original_run_control_file"]])
            and approval["old3_context"] == original_control["dependencies"]
            and approval["dependency_reuse"] == json.loads(raw_by_path[item["dependency_file"]])
            and approval["source_authority"] == row["source_origin"],
            "Root exact original controls, old3, empty prior prefix and source authority differ")
    require(approval["custody_commit"] == spec["custody"]["commit"]
            and approval["custody_manifest"] == spec["custody"]["manifest"]
            and approval["original_log"] == spec["custody"]["original_log"],
            "Root immutable complete original custody differs")
    binary = approval["root_binary_full_readback"]
    require(binary["status"] == "PASS_WHOLE_ACTUAL_GIT_BINARY_READBACK"
            and {key: binary[key] for key in ("bytes", "sha256", "git_blob")} == item["object"]
            and binary["commit"] == item["material"][".olean"]["commit"]
            and binary["path"] == item["material"][".olean"]["path"],
            "Root actual whole object readback binding differs")
    acquisition = approval["original_acquisition"]
    require(acquisition["candidate"] == ORIGINAL_HEAD
            and acquisition["run"] == int(ORIGINAL_RUN) and acquisition["job"] == ORIGINAL_JOB
            and acquisition["attempt"] == 1 and acquisition["log_requests"] == 1
            and acquisition["archive_requests"] == 0
            and acquisition["status"] == "ORIGINAL_LOG_CLOSED_COMPLETE_RAW_FULL_READBACK_EXACT"
            and acquisition["raw_pin"] == spec["custody"]["original_log"],
            "Original closed log1/archive0 custody differs")
    peer = spec["independent_review"]
    peer_raw = raw_by_path[peer["file"]]
    require(pin(peer_raw) == peer["pin"] == approval["independent_original_review"],
            "Actual independent original-prefix report differs")
    review = json.loads(peer_raw)
    require(review["status"] == "PASS_ORIGINAL_PREFIX1_COMPILE_SAME_OBJECT_REPLAY_FULL2_TYPE_AXIOM_AUDIT_ROOT_ADMISSION_PENDING"
            and review["reviewer"] == "/root/verification_route"
            and review["check_count"] == len(review["checks"]) == 482
            and all(check["passed"] is True for check in review["checks"])
            and review["failure_count"] == 0
            and review["finding_count"] == len(review["findings"]) == 22
            and review["proposal"]["original_result"] == result,
            "Actual independent full prefix review must pass without admitting other modules")
    replay = approval["root_independent_replay"]
    require(replay["status"] == "PASS_ROOT_EXECUTED_INDEPENDENT_PYTHON_EXACT_REPORT"
            and replay["checks"] == 482 and replay["findings"] == 22
            and replay["report"] == peer["pin"]
            and replay["execution"]["exit_code"] == 0
            and replay["native_invocations"] == replay["provider_original_acquisitions"] == 0,
            "Actual Root independent replay differs")
    failed = spec["preserved_failure"]
    excluded = approval["excluded"]
    require(excluded["failed_module"] == original_rows[1]["module"]
            and excluded["failed_original_result"] == json.loads(raw_by_path[failed["result_file"]])
            and excluded["failed_original_compile"] == json.loads(raw_by_path[failed["compile_receipt_file"]])
            and excluded["failed_source_sha256"] == original_rows[1]["source_sha256"]
            and excluded["unattempted_modules"] == [row["module"] for row in original_rows[2:]]
            and excluded["aggregate_provider_conclusion"] == "failure"
            and excluded["no_credit_for_failed_or_unattempted"] is True,
            "Failed EightOne and unattempted final2 must remain excluded")
    return admission["pin"]



def required_files(spec):
    require(isinstance(spec.get("root_admission"), dict),
            "Root admission is required before constructing a runnable prefix adapter")
    return set(spec["evidence"]) | {spec["root_admission"]["file"]}


def _original_custody(spec, raw_by_path, material_by_module):
    custody = spec["custody"]
    require(custody["commit"] == "281a739d25ce30fda952a5797a1f1d62f47330d5"
            and custody["prefix"] == "reports/research/Direct196Nongrowth/MirroredPhysicalFourR2/51965751021_1",
            "Exact original custody owner differs")
    manifest_raw = raw_by_path[custody["manifest_file"]]
    require(pin(manifest_raw) == custody["manifest"], "Original custody manifest bytes differ")
    manifest = json.loads(manifest_raw)
    require(manifest["schema"] == "p196-original-physical4-r2-custody-v1"
            and manifest["status"] == "ORIGINAL_LOG_CLOSED_FULL_ALLOWLIST_CUSTODY_NO_NEW_ACCEPTANCE"
            and manifest["candidate"] == ORIGINAL_HEAD
            and str(manifest["run_id"]) == ORIGINAL_RUN
            and manifest["job_id"] == ORIGINAL_JOB and manifest["run_attempt"] == 1
            and manifest["provider_conclusion"] == "failure"
            and manifest["original_log_reads"] == 1 and manifest["archive_reads"] == 0,
            "The complete original failed attempt must remain explicit")
    require(manifest["scope"] == {
        "planned_modules": 4, "planned_endpoints": 8, "successful_modules": 1,
        "failed_compile_modules": 1, "unattempted_modules": 2,
        "successful_native_stages": 3, "failed_native_stages": 1},
        "Original4/full8 mixed outcome differs")
    require(manifest["original_log"] == custody["original_log"]
            and custody["original_log_acquisitions"] == 1
            and custody["original_archive_acquisitions"] == 0,
            "Closed original acquisition accounting differs")
    members = manifest["members"]
    require(len(members) == 77 and len({item["path"] for item in members}) == 77,
            "Whole original 77-entry allowlist is required")
    exact = [item for item in members if item["status"] == "EXACT"]
    absent = [item["path"] for item in members if item["status"] == "ABSENT"]
    require(len(exact) == custody["original_exact_count"] == 46
            and len(absent) == custody["original_absent_count"] == 31,
            "Original exact/absence inventory differs")
    prefix = "original-physical4-r2/actual/"
    object_count = 0
    for item in exact:
        expected = {key: item[key] for key in ("bytes", "sha256", "git_blob")}
        if item["path"].endswith(".olean"):
            object_count += 1
            module = spec["prefix_order"][0]
            require(item["path"] == "r91-mirrored-physical-four-run/work/" + module.replace(".", "/") + ".olean",
                    "Only the original accepted prefix object may be present")
            raw = material_by_module[module][".olean"]
        else:
            raw = raw_by_path[prefix + item["path"]]
        require(pin(raw) == expected, "Original manifest member bytes differ: " + item["path"])
    require(object_count == 1, "Exactly the successful original prefix object must exist")
    require(all(prefix + path not in raw_by_path for path in absent),
            "Absent original exports must not be fabricated")
    require(set(spec["preserved_failure"]["absence_paths"].values()) <= set(absent),
            "Original failed-module object/replay/audit absence differs")
    return {"manifest": pin(manifest_raw), "original_exact_count": 46,
            "original_absent_count": 31, "original_log_acquisitions": 1,
            "original_archive_acquisitions": 0}


def validate_prefix(spec, raw_by_path, material_by_module, base_spec, base_context, parse_axioms):
    require(spec["schema"] == "p196-physical4-r2-accepted-prefix1-copy-binding-v1"
            and spec["status"] == "READY_WITH_ACTUAL_ROOT_ACCEPTED_PREFIX1",
            "Physical4 R2 prefix authority is not ready")
    require(spec["original_candidate"] == ORIGINAL_HEAD
            and spec["original_run"] == ORIGINAL_RUN
            and spec["original_job"] == ORIGINAL_JOB
            and spec["original_attempt"] == 1,
            "Exact original Physical4 R2 attempt differs")
    require(required_files(spec) <= set(raw_by_path), "Original prefix evidence is missing")
    for name, expected in spec["evidence"].items():
        require(pin(raw_by_path[name]) == expected, "Original raw evidence identity differs: " + name)

    def body(name):
        require(name in spec["evidence"], "An unpinned original evidence file was requested")
        return raw_by_path[name]

    def value(name):
        return json.loads(body(name))

    original_custody = _original_custody(spec, raw_by_path, material_by_module)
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
    require(len(rows) == 4 and [row["module"] for row in rows] == spec["original_module_order"]
            and [len(row["endpoints"]) for row in rows] == spec["original_endpoint_counts"]
            and sum(len(row["endpoints"]) for row in rows) == 8,
            "The complete original4/full8 context is required")
    require(len(base_spec["dependencies"]) == 3
            and control["dependencies"] == base_spec["dependencies"]
            and control["runtime"] == base_spec["runtime"]
            and control["toolchain"] == base_spec["toolchain"]
            and control["checker_commit"] == base_spec["checker_commit"],
            "Original old3/runtime context differs")
    require(base_context["semantic_old_count"] == 3
            and base_context["native_processes"] == 0
            and base_context["dependency_compilations"] == 0
            and base_context["dependency_replays"] == 0,
            "The unchanged old3 validation must complete without native execution")
    require(root["status"] == "FAILED" and root["failed_module"] == rows[1]["module"]
            and root["native_processes"] == 4
            and root["source_commit"] == ORIGINAL_HEAD
            and root["workflow_run"] == ORIGINAL_RUN,
            "The original mixed outcome must remain unchanged")
    accepted = root["accepted_modules"]
    require(len(accepted) == 1 and sum(item["full_type_examples"] for item in accepted) == 2,
            "Exactly original prefix1/full2 is eligible for admission")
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
            "Original old3 validation receipt differs from unchanged current validation")
    prefix_names = [row["module"] for row in rows[:1]]
    require(spec["prefix_order"] == prefix_names
            and len(set(prefix_names)) == 1
            and set(material_by_module) == set(prefix_names)
            and not set(prefix_names) & set(base_spec["semantic_order"]),
            "Exact distinct original-prefix1 material set required")
    require(set(spec["dependencies"]) == set(prefix_names),
            "Exact admitted prefix1 dependency identities required")
    bindings = []
    require(len(spec["modules"]) == 1, "Exactly one prefix module binding required")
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
                and result["driver_sha256"] == control["files"]["physical_four_gate.py"]["sha256"],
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
                "Original old3 and accepted-prefix context differs")
        require(len(result["records"]) == 3
                and [record["stage"] for record in result["records"]] == ["compile", "replay", "audit"],
                "Original compile/replay/audit records differ")
        work = "/home/runner/work/_temp/r91-mirrored-physical-four-run/work"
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
            "original_batch_module_count": 4,
            "original_batch_full_endpoint_count": 8,
            "original_accepted_prefix_count": 1,
            "dependency_compilations": 0,
            "dependency_replays": 0,
        }
        require(spec["dependencies"][name] == dependency, "Current admitted prefix dependency differs")
        bindings.append({
            "index": index, "module": name, "source": item["source"], "object": item["object"],
            "audit": item["audit"], "result": pin(body(item["result_file"])),
            "full_endpoint_count": len(row["endpoints"]), "original_context_count": 3 + index,
            "original_source_packet": row["source_origin"]["packet_blob"],
            "original_source_reviews": row["source_origin"]["review_blobs"],
            "original_result_status": result["status"], "original_native_stages": 3,
            "reused_native_stages": 0, "trace": None, "axioms": axioms,
        })
    failed = spec["preserved_failure"]
    failure = value(failed["result_file"])
    compile_record = value(failed["compile_receipt_file"])
    require(failure["status"] == "FAILED" and failure["module"] == rows[1]["module"]
            and failure["source_commit"] == ORIGINAL_HEAD and failure["workflow_run"] == ORIGINAL_RUN
            and failure["native_processes_total"] == 4 and failure["completed_records"] == [],
            "Original second-target failure must remain unchanged")
    require(compile_record["stage"] == "compile" and compile_record["status"] == "FAIL"
            and compile_record["exit_code"] == 1
            and compile_record["source_sha256"] == rows[1]["source_sha256"]
            and compile_record["audit_source_sha256"] == rows[1]["audit_sha256"]
            and compile_record["log_sha256"] == pin(body(failed["compile_log_file"]))["sha256"]
            and "object_sha256" not in compile_record
            and "object_bytes" not in compile_record
            and "input_object_sha256" not in compile_record,
            "Original failed compile/source/raw log/no-object bindings differ")
    require(all(failed[name] == "ABSENT_FROM_ORIGINAL_EXPORT"
                for name in ("object_status", "replay_status", "audit_status")),
            "Original missing second-module object/replay/audit must remain explicit")
    return {
        "schema": "p196-physical4-r2-original-prefix1-validation-v1",
        "status": "EXACT_ROOT_ADMITTED_ORIGINAL_PREFIX1_VALIDATED_NO_NATIVE",
        "original_candidate": ORIGINAL_HEAD, "original_workflow_run": ORIGINAL_RUN,
        "original_workflow_job": ORIGINAL_JOB, "original_attempt": 1,
        "original_module_count": 4, "original_full_endpoint_count": 8,
        "original_control_sha256": ORIGINAL_CONTROL_SHA256,
        "original_aggregate_status": "FAILED", "original_attempted_stages": 4,
        "semantic_prefix_count": 1, "full_endpoint_count": 2,
        "original_successful_stage_count": 3, "root_admission": admission_pin,
        "original_custody": original_custody,
        "semantic_prefix_modules": prefix_names, "bindings": bindings,
        "base_old_context": {"count": 3, "native_processes": 0},
        "failed_module_excluded": rows[1]["module"],
        "dependency_compilations": 0, "dependency_replays": 0, "native_processes": 0,
        "provider_proof_archives_downloaded": 0,
    }


def make_copy_receipt(spec, validation, material_by_module):
    require(validation["status"] == "EXACT_ROOT_ADMITTED_ORIGINAL_PREFIX1_VALIDATED_NO_NATIVE",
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
    require(len(files) == 2, "Exactly two prefix source/object copies required")
    return {
        "schema": "p196-physical4-r2-original-prefix1-copy-receipt-v1",
        "status": "EXACT_ORIGINAL_PREFIX_SOURCE_OBJECT_BYTES_COPIED",
        "root_admission": validation["root_admission"],
        "original_candidate": ORIGINAL_HEAD, "original_workflow_run": ORIGINAL_RUN,
        "semantic_old_module_count": 1, "copied_file_count": 2, "trace_file_count": 0,
        "files": files, "native_processes": 0,
        "dependency_compilations": 0, "dependency_replays": 0,
        "provider_proof_archives_downloaded": 0,
    }
