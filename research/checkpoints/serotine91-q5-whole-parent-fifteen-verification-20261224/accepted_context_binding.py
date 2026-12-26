#!/usr/bin/env python3
"""Validate exact already-accepted original contexts and copied bytes without native work."""
import hashlib
import json
import math
import re


def require(ok, message):
    if ok is not True:
        raise ValueError(message)


def pin(raw):
    require(isinstance(raw, bytes), "Exact byte body required")
    return {
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
    }


def shape(descriptor):
    return {key: descriptor[key] for key in ("bytes", "sha256", "git_blob")}


def digest(raw):
    require(isinstance(raw, bytes), "Exact byte body required")
    return hashlib.sha256(raw).hexdigest()


def at(value, pointer):
    for key in pointer:
        if isinstance(value, dict):
            require(key in value, "Missing exact JSON pointer component: " + str(key))
        elif isinstance(value, list):
            require(isinstance(key, int) and not isinstance(key, bool) and 0 <= key < len(value),
                    "Invalid exact JSON array pointer")
        else:
            raise ValueError("JSON pointer entered a scalar")
        value = value[key]
    return value


def expected_audit(row):
    names = row.get("audit_print_names", row["endpoints"])
    if row.get("audit_layout") == "interleaved":
        return row["audit_header"] + "\n".join(
            example + "\n#print axioms " + name + "\n"
            for example, name in zip(row["type_examples"], names)
        )
    return (row["audit_header"] + "\n".join(row["type_examples"]) + "\n"
            + "".join("#print axioms " + name + "\n" for name in names))


def validate_contexts(spec, raw_by_path, source_by_module, parse_axioms):
    """Read only supplied exact records; the unchanged engine supplies its axiom parser."""
    def raw(path):
        require(path in raw_by_path, "Absent original evidence: " + path)
        value = raw_by_path[path]
        require(isinstance(value, bytes), "Original evidence must retain exact bytes: " + path)
        return value

    def read_json(path):
        return json.loads(raw(path))

    limits = {"memory_bytes": 8589934592, "cpu_seconds": 1200, "wall_seconds": 1200}
    compiler = "/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
    checker = "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
    allowed = {"propext", "Classical.choice", "Quot.sound"}

    def pass_records(records, row, object_pin, label):
        require([record["stage"] for record in records] == ["compile", "replay", "audit"],
                label + ": exact three original stage names required")
        for record in records:
            stage = record["stage"]
            require(record["status"] == "PASS" and record["exit_code"] == 0,
                    label + ": unsuccessful original " + stage)
            require(record["source_sha256"] == row["source_sha256"]
                    and record["object_sha256"] == object_pin["sha256"]
                    and record["object_bytes"] == object_pin["bytes"]
                    and record["audit_source_sha256"] == row["audit_sha256"],
                    label + ": original same-source/object/audit binding differs: " + stage)
            seconds = record["seconds"]
            require(record["limits"] == limits and record["LEAN_NUM_THREADS"] == "1"
                    and isinstance(seconds, (int, float)) and not isinstance(seconds, bool)
                    and math.isfinite(seconds) and seconds >= 0,
                    label + ": original strict native caps or timing differ: " + stage)
            require(isinstance(record["cwd"], str)
                    and record["cwd"] == record["LEAN_PATH"]
                    and record["cwd"].startswith("/home/runner/work/_temp/"),
                    label + ": original working context differs: " + stage)

    require(spec["schema"] == "p196-r91-whole-parent-fifteen-accepted-copy-binding-v1"
            and spec["status"] == "READY_WITH_43_EXACT_ROOT_ACCEPTED_ORIGINAL_IMPORTS",
            "Exact frozen accepted-context schema required")
    require(spec["semantic_count"] == 43 and len(spec["semantic_order"]) == 43
            and len(set(spec["semantic_order"])) == 43
            and set(spec["dependencies"]) == set(spec["semantic_order"])
            and set(spec["materials"]) == set(spec["semantic_order"])
            and set(source_by_module) == set(spec["semantic_order"]),
            "Exact forty-three semantic imports required")
    require(spec["old_native_processes"] == 0, "Old native scope must remain zero")
    require(set(raw_by_path) == set(spec["evidence"]), "Exact original evidence membership differs")
    for path, descriptor in spec["evidence"].items():
        require(pin(raw(path)) == shape(descriptor), "Immutable original text differs: " + path)

    original_control = read_json(spec["original17_control_file"])
    original_approval = read_json(spec["original17_root_approval_file"])
    original_input = read_json(spec["original17_input_file"])
    root_review = read_json(spec["original17_root_review_file"])
    update = original_approval["registry_update"]
    require(original_approval["status"] == "ACCEPTED_FROM_UNCHANGED_ORIGINAL_PROOF_RECORDS"
            and update["prior_original_groups"] == 136
            and update["new_original_groups"] == 17
            and update["total_original_groups"] == 153
            and update["new_full_endpoints"] == 23,
            "Genuine Root original17 acceptance differs")
    require(root_review["status"] == "PASS_ROOT_NARROW_COUNT_CORRECTION_AND_ORIGINAL_BINDING_REVIEW"
            and root_review["check_count"] == 181 and len(root_review["checks"]) == 181
            and all(item["ok"] is True for item in root_review["checks"]),
            "Complete original Root181 binding review required")
    require(original_approval["original_publication_status"] == "PUBLICATION_VALIDATION_FAILED"
            and original_approval["original_publication_accepted_modules"] == [],
            "The original failed publisher manifest must remain distinct")
    require(original_approval["corrected_publisher_executed"] is False
            and original_approval["native_reruns"] == 0
            and original_approval["old_native_reruns"] == 0
            and original_approval["provider_redownloads"] == 0
            and original_approval["source_proof_audit_or_runtime_edits"] == 0
            and original_approval["original_evidence_edits"] == 0,
            "Original proof/runtime/evidence or no-rerun scope differs")
    correction = original_approval["correction"]
    require(correction["changed_literals"] == 1 and correction["removed_bytes"] == 3
            and correction["exact_inverse_verified"] is True
            and correction["old_literal"][1:] == correction["new_literal"],
            "Exact finite publisher count correction differs")
    require(len(original_control["dependencies"]) == 36
            and original_approval["shared_original_context"]["original_dependencies"]
            == original_control["dependencies"]
            and len(original_control["modules"]) == 17
            and sum(len(row["endpoints"]) for row in original_control["modules"]) == 23,
            "Original17 complete 36-old/17-new/full23 context differs")
    require(len(original_input["dependencies"]) == 1 and len(original_input["modules"]) == 17
            and spec["legacy_original17_dependency_count"] == 36
            and spec["legacy_original17_selected_old_count"] == 31,
            "Base Foundation input and expanded original dependency context must be distinguished")
    incoming = original_approval["shared_original_context"]["accepted_incoming_eleventh_original_context"]
    require(incoming["mode"] == "ORIGINAL_BATCH_CONTEXT_WITH_ACCEPTED_PREFIX"
            and incoming["original_module_count"] == 18
            and incoming["original_full_type_count"] == 26
            and incoming["original_dependency_count"] == 35
            and incoming["accepted_original_prefix_count"] == 1
            and incoming["original_batch_index"] == 0
            and incoming["original_root_status"] == "FAILED"
            and incoming["original_publication_status"] == "FAILED"
            and incoming["original_root_native_processes"] == 4
            and incoming["current_restoration_only_native_processes"] == 0
            and len(incoming["raw_sixteen_pins"]) == 16,
            "Genuine original18 IncomingEleventh accepted-prefix context differs")
    for index in range(17):
        row = original_control["modules"][index]
        source_row = original_input["modules"][index]
        require(source_row["module"] == row["module"]
                and source_row["source"]["sha256"] == row["source_sha256"]
                and source_row["source"]["bytes"] == row["source_bytes"]
                and source_row["source"]["original_commit"] == row["original_source_commit"],
                "Original17 source-row projection differs: " + str(index))
        require(source_row["audit"]["sha256"] == row["audit_sha256"]
                and source_row["audit"]["bytes"] == row["audit_bytes"],
                "Original17 audit-row projection differs: " + str(index))
        for key in ("imports", "endpoints", "type_examples", "audit_header", "audit_layout"):
            require(source_row[key] == row[key],
                    "Original17 full intended type projection differs: " + str(index) + " " + key)

    selected = set()
    group_results = []
    for group in spec["groups"]:
        approval = read_json(group["approval_file"])
        control = read_json(group["control_file"])
        root = read_json(group["root_result_file"])
        runtime = read_json(group["runtime_receipt_file"])
        label = group["id"]
        if group["approval_status"] is not None:
            require(approval["status"] == group["approval_status"], label + ": Root approval status differs")
        require(root["source_commit"] == group["original_candidate"]
                and str(root["workflow_run"]) == str(group["original_run"]),
                label + ": original candidate/run differs")
        require([row["module"] for row in control["modules"]] == group["original_module_order"]
                and [len(row["endpoints"]) for row in control["modules"]] == group["original_endpoint_counts"],
                label + ": complete original module order/full endpoint counts differ")
        require(len(control["dependencies"]) == group["original_old_count"]
                and control["dependencies"] == group["original_dependencies"]
                and control["dependency_compilations"] == 0 and control["dependency_replays"] == 0,
                label + ": complete original accepted dependency context differs")
        require(control["toolchain"] == spec["toolchain"]
                and control["checker_commit"] == spec["checker_commit"]
                and control["runtime"] == spec["runtime"],
                label + ": accepted runtime authority differs")
        require(runtime["status"] == "EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"
                and runtime["artifact_id"] == 17786433755
                and runtime["records_verified"] == 5145
                and runtime["regular_files_verified"] == 4672
                and runtime["native_processes_launched"] == 0
                and runtime["runtime_builds"] == 0
                and runtime["p196_compilations"] == 0
                and runtime["p196_replays"] == 0
                and runtime["proof_acceptance_credit"] == 0,
                label + ": original runtime hydration scope differs")
        require(runtime["manifest_sha256"] == spec["runtime"]["manifest_sha256"]
                and runtime["export_receipt_sha256"] == spec["runtime"]["export_receipt_sha256"],
                label + ": original runtime manifest/receipt identity differs")
        outcomes = runtime["source_workflow_outcomes"]
        require(runtime["source_workflow_catalogue_failure_preserved"] is True
                and outcomes["outcomes"]["CATALOG_OUTCOME"] == "failure"
                and outcomes["outcomes"]["TOOLCHAIN_OUTCOME"] == "success"
                and outcomes["outcomes"]["CHECKER_OUTCOME"] == "success"
                and outcomes["p196_compilations"] == 0 and outcomes["p196_replays"] == 0,
                label + ": original runtime catalogue failure/outcomes differ")
        if group["run_control_file"]:
            require(control == read_json(group["run_control_file"]),
                    label + ": prepared and run control JSON values differ")
        require(root["status"] == group["original_root_status"]
                and root["native_processes"] == group["original_native_processes"]
                and len(root["accepted_modules"]) == group["original_accepted_count"],
                label + ": original aggregate status/stage count/accepted prefix differs")
        if label != "ten_seven":
            require(len(root["accepted_modules"]) == len(control["modules"])
                    and root["native_processes"] == 3 * len(control["modules"])
                    and root["dependency_compilations"] == 0 and root["dependency_replays"] == 0,
                    label + ": original sequential acceptance and zero old-native scope differ")
            require(root["endpoints"] == [
                endpoint for row in control["modules"] for endpoint in row["endpoints"]
            ], label + ": complete original endpoint list differs")
        if label == "ordinary_prefix":
            entry = at(approval, group["root_registry_entry"])
            intake = read_json(group["root_intake_file"])
            require(entry["status"] == "ACCEPTED_INDEPENDENT_FULL16_ROOT13_BINDINGS_PASS"
                    and len(entry["root_checks"]) == 13
                    and all(value is True for value in entry["root_checks"].values()),
                    label + ": actual prior Root13 acceptance differs")
            require(entry["ledger"]["sha256"] == digest(raw(group["root_intake_file"]))
                    and intake["original_candidate"] == group["original_candidate"]
                    and intake["reviewer_native_executions"] == 0,
                    label + ": complete original ledger binding differs")
            require(read_json(group["original_publish_manifest_file"])["status"] == "ONE_MODULE_ONE_ENDPOINT_PASS",
                    label + ": original full1 publisher acceptance differs")
        if label == "q5_center":
            require(approval["check_count"] == 426 and len(approval["checks"]) == 426
                    and approval["native_processes_executed_by_review"] == 0,
                    label + ": original Root426 archive validation differs")
            require(approval["original_log_requests"] == 2
                    and approval["original_log_bytes_acquired"] == 0
                    and len(approval["original_log_request_failures"]) == 2
                    and approval["original_archive_acquisitions"] == 1,
                    label + ": unavailable job log and sole acquired original archive must remain distinguished")
        if label in ("scalar_physical", "corrected3"):
            count = 103 if label == "scalar_physical" else 176
            require(approval["root_check_count"] == count and len(approval["checks"]) == count
                    and all(item["passed"] is True for item in approval["checks"])
                    and approval["old_native_processes"] == 0
                    and approval["new_native_processes"] == group["original_native_processes"],
                    label + ": complete Root original receipt validation differs")
        if label == "repeat_zero":
            require(approval["check_count"] == 264 and len(approval["checks"]) == 264
                    and approval["hosted_data_validation_checks"] == 2624
                    and approval["native_processes_executed_by_review"] == 0
                    and approval["proof_reruns"] == 0,
                    label + ": original Root264/hosted2624 data validation differs")
        if label == "ten_seven":
            require(root["status"] == "FAILED" and len(root["accepted_modules"]) == 1
                    and root["failed_module"] == group["preserved_failed_module"]
                    and root["native_processes"] == 4,
                    label + ": genuine mixed outcome and accepted prefix differ")
            require(approval["checks_passed"] == 143 and len(approval["checks"]) == 145
                    and all(item["pass"] is True for item in approval["checks"]),
                    label + ": original declared143/actual145 documentary count must remain distinct")
            failed = read_json(group["failed_compile_file"])
            require(failed["status"] == "FAIL" and failed["exit_code"] != 0
                    and digest(raw(group["failed_log_file"])) == failed["log_sha256"]
                    and "object_sha256" not in failed,
                    label + ": failed second-module original evidence differs")
            require(group["preserved_failed_module"] not in group["selected_current_modules"],
                    label + ": failed module cannot supply a copied object")

        for index, result in enumerate(root["accepted_modules"]):
            row = control["modules"][index]
            label_index = label + " accepted original[" + str(index) + "]"
            require(result["status"] == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
                    and result["module"] == row["module"]
                    and result["source_commit"] == group["original_candidate"]
                    and str(result["workflow_run"]) == str(group["original_run"]),
                    label_index + ": strict original module status differs")
            require(result["source_sha256"] == row["source_sha256"]
                    and result["audit_sha256"] == row["audit_sha256"]
                    and result["endpoints"] == row["endpoints"]
                    and result["explicit_type_examples"] == row["type_examples"]
                    and result["full_type_examples"] == len(row["type_examples"]),
                    label_index + ": exact original source/full type binding differs")
            require(result["native_processes"] == 3
                    and result["dependency_compilations"] == 0 and result["dependency_replays"] == 0,
                    label_index + ": original three-stage/zero-old-native scope differs")
            pass_records(result["records"], row, {
                "sha256": result["object_sha256"], "bytes": result["object_bytes"]
            }, label_index)
            require(set(result["axioms"]) == set(row["endpoints"])
                    and all(isinstance(names, list) and set(names) <= allowed
                            for names in result["axioms"].values()),
                    label_index + ": complete logical axiom audit differs")

        for item in group["modules"]:
            row = control["modules"][item["index"]]
            result = read_json(item["result_file"])
            reuse = read_json(item["reuse_file"])
            root_result = root["accepted_modules"][item["index"]]
            approval_row = at(approval, item["approval_binding"]["pointer"])
            label_item = label + " raw " + item["module"]
            require(read_json(item["row_file"]) == row and row["module"] == item["module"],
                    label_item + ": exact expected original row differs")
            require(pin(raw(item["source_file"])) == shape(item["source"])
                    and pin(raw(item["audit_file"])) == shape(item["audit"])
                    and pin(raw(item["result_file"])) == shape(item["result"]),
                    label_item + ": exact raw source/audit/result identities differ")
            require(row["source_sha256"] == item["source"]["sha256"]
                    and row["source_bytes"] == item["source"]["bytes"]
                    and row["audit_sha256"] == item["audit"]["sha256"]
                    and row["audit_bytes"] == item["audit"]["bytes"]
                    and raw(item["audit_file"]).decode() == expected_audit(row),
                    label_item + ": complete original source/audit row binding differs")
            require({key: value for key, value in root_result.items()
                     if key not in ("result_path", "result_sha256")} == result
                    and root_result["result_sha256"] == digest(raw(item["result_file"])),
                    label_item + ": original root result subrecord differs")
            binding = item["approval_binding"]
            require(at(approval_row, binding["source_sha"]) == item["source"]["sha256"]
                    and at(approval_row, binding["object_sha"]) == item["object"]["sha256"]
                    and at(approval_row, binding["audit_sha"]) == item["audit"]["sha256"],
                    label_item + ": original Root-approved source/object/audit binding differs")
            require(at(approval_row, binding["endpoints"]) == row["endpoints"]
                    and at(approval_row, binding["types"]) == row["type_examples"],
                    label_item + ": original Root-approved full endpoint types differ")
            require(reuse["original_dependencies"] == control["dependencies"]
                    and reuse["dependency_compilations"] == 0 and reuse["dependency_replays"] == 0,
                    label_item + ": original dependency-reuse context differs")
            prior = [{
                "module": previous["module"], "source_sha256": previous["source_sha256"],
                "object_sha256": previous["object_sha256"], "result_sha256": previous["result_sha256"]
            } for previous in root["accepted_modules"][:item["index"]]]
            require(reuse["accepted_prior_targets"] == prior,
                    label_item + ": genuine ordered accepted prefix differs")
            require(result["control_sha256"] == digest(raw(group["control_file"]))
                    and result["driver_sha256"] == item["driver_sha256"]
                    and result["source_sha256"] == item["source"]["sha256"]
                    and result["object_sha256"] == item["object"]["sha256"]
                    and result["object_bytes"] == item["object"]["bytes"],
                    label_item + ": original control/driver/source/object binding differs")
            expected_folder = (group["original_namespace"] + "/modules/"
                               + str(item["index"]).zfill(2) + "-" + item["module"].split(".")[-1])
            require(item["original_work"].endswith("/" + group["original_namespace"] + "/work")
                    and item["original_module_folder"] == expected_folder,
                    label_item + ": actual original native work paths differ")
            for number, stage in enumerate(("compile", "replay", "audit")):
                staged = item["stages"][number]
                record = read_json(staged["receipt_file"])
                source_path = item["original_work"] + "/" + item["module"].replace(".", "/") + ".lean"
                object_path = source_path[:-5] + ".olean"
                audit_path = "/home/runner/work/_temp/" + item["original_module_folder"] + "/ImportedAudit.lean"
                require(staged["stage"] == stage and record == result["records"][number],
                        label_item + ": exact original " + stage + " receipt differs")
                if stage == "compile":
                    command = [compiler, "-DwarningAsError=true", "-j1", "-o", object_path, source_path]
                elif stage == "replay":
                    command = [checker, "-v", item["module"]]
                else:
                    command = [compiler, "-DwarningAsError=true", "-j1", audit_path]
                require(record["command"] == command
                        and record["cwd"] == item["original_work"]
                        and record["LEAN_PATH"] == item["original_work"],
                        label_item + ": exact original " + stage + " command/context differs")
                require(record["log_sha256"] == digest(raw(staged["log_file"]))
                        and record["dependency_reuse_sha256"] == digest(raw(item["reuse_file"])),
                        label_item + ": original " + stage + " log/reuse binding differs")
                if stage == "audit":
                    require(parse_axioms(raw(staged["log_file"]).decode(), row["endpoints"]) == result["axioms"],
                            label_item + ": exact original logical axiom result differs")
            if item["semantic_copy"]:
                require(item["module"] in spec["semantic_order"]
                        and shape(spec["materials"][item["module"]]["material"][".lean"]) == shape(item["source"])
                        and shape(spec["materials"][item["module"]]["material"][".olean"]) == shape(item["object"])
                        and source_by_module[item["module"]] == raw(item["source_file"]),
                        label_item + ": selected current semantic identity differs")
                selected.add(item["module"])

        group_results.append({
            "id": group["id"],
            "original_module_count": len(control["modules"]),
            "original_endpoint_count": sum(group["original_endpoint_counts"]),
            "original_dependency_count": group["original_old_count"],
            "original_accepted_count": group["original_accepted_count"],
            "original_native_processes": group["original_native_processes"],
            "selected_current_modules": group["selected_current_modules"],
            "current_old_native_processes": 0,
        })
    legacy_selected = []
    for name in spec["semantic_order"]:
        item = spec["materials"][name]
        require(item["module"] == name and item["identity"] == spec["dependencies"][name],
                "Exact current accepted identity differs: " + name)
        require(name in source_by_module and isinstance(source_by_module[name], bytes)
                and pin(source_by_module[name]) == shape(item["material"][".lean"]),
                "Current source bytes differ from original accepted pin: " + name)
        for suffix, identity_key in ((".lean", "source_sha256"), (".olean", "object_sha256"),
                                     (".trace", "trace_sha256")):
            material = item["material"].get(suffix)
            if material is None:
                require(suffix == ".trace" and "trace_sha256" not in item["identity"],
                        "Required copied material is absent: " + name + suffix)
                continue
            require(re.fullmatch(r"[a-f0-9]{40}", material["git_blob"]) is not None
                    and re.fullmatch(r"[a-f0-9]{64}", material["sha256"]) is not None
                    and isinstance(material["bytes"], int) and not isinstance(material["bytes"], bool)
                    and 0 < material["bytes"] <= 32 * 1024 * 1024
                    and material["sha256"] == item["identity"][identity_key],
                    "Exact accepted copied material descriptor differs: " + name + suffix)
        if name in original_control["dependencies"]:
            legacy_selected.append(name)
            require(item["identity"] == original_control["dependencies"][name],
                    "Verbatim original36 dependency identity differs: " + name)
            for suffix, material in item["material"].items():
                path = "work/" + name.replace(".", "/") + suffix
                require({"bytes": material["bytes"], "sha256": material["sha256"]}
                        == original_control["files"][path]
                        and material["commit"] == "17b2cf7b36f12dc5536cda75ca7510ac842755c3",
                        "Exact original prepared source/object/trace member differs: " + path)
            selected.add(name)
    require(len(legacy_selected) == 31, "Exactly31 selected original-context modules required")
    require(len(selected) == 43 and selected == set(spec["semantic_order"]),
            "Every current semantic supplier must be fully bound")
    require(len(spec["validation_only_source_modules"]) == 7
            and all(name not in spec["semantic_order"] for name in spec["validation_only_source_modules"]),
            "Seven historical validation-only modules must not become copied imports")
    return {
        "schema": "p196-r91-exact-43-accepted-original-contexts-v1",
        "status": "EXACT_ROOT_ACCEPTED_ORIGINAL_CONTEXTS_VALIDATED_NO_NATIVE",
        "semantic_old_modules": spec["semantic_order"],
        "semantic_old_count": 43,
        "original_context_groups": group_results,
        "validation_only_source_modules": spec["validation_only_source_modules"],
        "dependency_compilations": 0,
        "dependency_replays": 0,
        "provider_proof_archives_downloaded": 0,
        "native_processes": 0,
    }


def make_copy_receipt(spec, context_receipt, materials):
    """Bind actual copied bytes; caller must pass each fetched source/object/trace."""
    require(set(materials) == set(spec["semantic_order"]), "Exact copied module membership differs")
    copied = []
    for name in spec["semantic_order"]:
        expected = spec["materials"][name]["material"]
        require(set(materials[name]) == set(expected), name + ": copied suffix membership differs")
        for suffix in (".lean", ".olean", ".trace"):
            if suffix not in expected:
                continue
            actual = pin(materials[name][suffix])
            require(actual == shape(expected[suffix]), name + suffix + ": actual copied bytes differ")
            copied.append(dict(module=name, suffix=suffix, **actual))
    require(len(copied) == 91, "Exactly43 sources/43 original objects/5 traces required")
    return {
        "schema": "p196-r91-43-accepted-import-copy-receipt-v1",
        "status": "EXACT_43_ROOT_ACCEPTED_GIT_IMPORTS_COPIED_NO_NATIVE",
        "contexts": context_receipt,
        "files": copied,
        "dependency_compilations": 0,
        "dependency_replays": 0,
        "provider_proof_archives_downloaded": 0,
        "native_processes": 0,
    }
