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

    require(spec["schema"] == "p196-r91-physical-four-accepted-copy-binding-v1"
            and spec["status"] == "READY_WITH_3_EXACT_ROOT_ACCEPTED_ORIGINAL_IMPORTS",
            "Exact current accepted-context schema required")
    foundation = "P196.Foundations.LychrelDigitSums"
    qnine = "P196.Direct196Nongrowth.QNineCarryLocalControl"
    inlet = "P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore"
    order = [foundation, qnine, inlet]
    require(spec["semantic_count"] == 3 and spec["semantic_order"] == order
            and set(spec["dependencies"]) == set(order)
            and set(spec["materials"]) == set(order) and set(source_by_module) == set(order),
            "Exactly Foundation, QNine and Inlet may be copied")
    require(spec["old_native_processes"] == 0 and spec["validation_only_source_modules"] == [],
            "No extra module or old native scope is allowed")
    require(set(raw_by_path) == set(spec["evidence"]), "Exact original evidence membership differs")
    for path, descriptor in spec["evidence"].items():
        require(pin(raw(path)) == shape(descriptor), "Immutable original text differs: " + path)
    origin = read_json(spec["foundation_origin_file"])
    require(origin["schema"] == "p196-exact-accepted-foundation-git-origin-v1"
            and origin["carrier"] == "17b2cf7b36f12dc5536cda75ca7510ac842755c3"
            and origin["accepted_identity"] == spec["dependencies"][foundation]
            and origin["material"] == spec["materials"][foundation]["material"],
            "Exact existing Foundation source/object/trace origin differs")
    require(pin(source_by_module[foundation]) == shape(origin["material"][".lean"]),
            "Actual Foundation source differs")
    require([group["id"] for group in spec["groups"]] == ["qnine", "inlet"],
            "Exactly two original one-module contexts are required")
    selected = {foundation}
    group_results = []
    for group in spec["groups"]:
        label, name = group["id"], group["module"]
        control = read_json(group["control_file"])
        root = read_json(group["root_result_file"])
        result = read_json(group["result_file"])
        runtime = read_json(group["runtime_receipt_file"])
        approval = read_json(group["root_approval_file"])
        require(name == (qnine if label == "qnine" else inlet)
                and control["schema"] == group["original_control_schema"]
                and [row["module"] for row in control["modules"]] == [name]
                and group["original_module_order"] == [name]
                and len(control["modules"]) == 1,
                label + ": exact original module/control schema differs")
        row = control["modules"][0]
        count = 3 if label == "qnine" else 2
        require(group["original_endpoint_counts"] == [count]
                and len(row["endpoints"]) == len(row["type_examples"]) == count
                and row["imports"] == [foundation],
                label + ": original full endpoint scope or imports differ")
        require(control["dependencies"] == group["original_dependencies"]
                == {foundation: spec["dependencies"][foundation]}
                and group["original_old_count"] == 1
                and control["dependency_compilations"] == control["dependency_replays"] == 0,
                label + ": original Foundation-only context differs")
        require(control["toolchain"] == spec["toolchain"]
                and control["checker_commit"] == spec["checker_commit"]
                and control["runtime"] == spec["runtime"],
                label + ": original compiler/checker/runtime identity differs")
        if group["run_control_file"] is not None:
            require(read_json(group["run_control_file"]) == control,
                    label + ": original prepared/run JSON values differ")
        for suffix, material in origin["material"].items():
            path = "work/" + foundation.replace(".", "/") + suffix
            require(control["files"][path] == {key: material[key] for key in ("bytes", "sha256")},
                    label + ": original Foundation material pin differs: " + suffix)
        require(runtime["status"] == "EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"
                and runtime["artifact_id"] == 17786433755
                and runtime["records_verified"] == 5145
                and runtime["regular_files_verified"] == 4672
                and runtime["native_processes_launched"] == 0
                and runtime["runtime_builds"] == 0 and runtime["p196_compilations"] == 0
                and runtime["p196_replays"] == 0 and runtime["proof_acceptance_credit"] == 0,
                label + ": original runtime scope differs")
        require(runtime["manifest_sha256"] == spec["runtime"]["manifest_sha256"]
                and runtime["export_receipt_sha256"] == spec["runtime"]["export_receipt_sha256"],
                label + ": original runtime manifest/receipt differs")
        outcomes = runtime["source_workflow_outcomes"]
        require(runtime["source_workflow_catalogue_failure_preserved"] is True
                and outcomes["outcomes"]["CATALOG_OUTCOME"] == "failure"
                and outcomes["outcomes"]["TOOLCHAIN_OUTCOME"] == "success"
                and outcomes["outcomes"]["CHECKER_OUTCOME"] == "success"
                and outcomes["p196_compilations"] == outcomes["p196_replays"] == 0,
                label + ": original runtime catalogue failure must remain explicit")
        require(root["status"] == group["original_root_status"]
                and root["source_commit"] == group["original_candidate"]
                and str(root["workflow_run"]) == str(group["original_run"])
                and root["native_processes"] == 3
                and root["dependency_compilations"] == root["dependency_replays"] == 0
                and len(root["accepted_modules"]) == 1
                and root["endpoints"] == row["endpoints"],
                label + ": original aggregate identity or successful scope differs")
        root_item = root["accepted_modules"][0]
        require(root_item["result_sha256"] == digest(raw(group["result_file"]))
                and root_item["result_path"] == "modules/00-" + name.split(".")[-1] + "/result.json"
                and {key: value for key, value in root_item.items()
                     if key not in ("result_path", "result_sha256")} == result,
                label + ": whole original module result differs from aggregate")
        require(result["status"] == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
                and result["module"] == name and result["source_commit"] == group["original_candidate"]
                and str(result["workflow_run"]) == str(group["original_run"])
                and result["original_source_commit"] == row["original_source_commit"]
                and result["native_processes"] == 3
                and result["dependency_compilations"] == result["dependency_replays"] == 0,
                label + ": strict original three-stage acceptance differs")
        require(result["source_sha256"] == row["source_sha256"] == group["source"]["sha256"]
                and result["audit_sha256"] == row["audit_sha256"] == group["audit"]["sha256"]
                and result["object_sha256"] == group["object"]["sha256"]
                and result["object_bytes"] == group["object"]["bytes"]
                and result["endpoints"] == row["endpoints"]
                and result["explicit_type_examples"] == row["type_examples"]
                and result["full_type_examples"] == count,
                label + ": full original source/object/type binding differs")
        require(pin(raw(group["source_file"])) == group["source"]
                and pin(raw(group["audit_file"])) == group["audit"]
                and raw(group["source_file"]) == source_by_module[name]
                and raw(group["audit_file"]).decode("utf-8") == expected_audit(row)
                and len(raw(group["source_file"])) == row["source_bytes"]
                and len(raw(group["audit_file"])) == row["audit_bytes"],
                label + ": exact original source or literal full audit differs")
        require(read_json(group["module_control_file"]) == row,
                label + ": exact original per-module control differs")
        require(result["control_sha256"] == digest(raw(group["control_file"]))
                and result["driver_sha256"] == group["driver_sha256"]
                == control["files"][group["driver_filename"]]["sha256"],
                label + ": exact original prepared-control/driver binding differs")
        reuse = read_json(group["reuse_file"])
        require(reuse == {"original_dependencies": control["dependencies"],
                          "accepted_prior_targets": [],
                          "dependency_compilations": 0, "dependency_replays": 0},
                label + ": original one-module dependency-reuse receipt differs")
        pass_records(result["records"], row, group["object"], label)
        require(set(result["axioms"]) == set(row["endpoints"])
                and all(set(values) <= allowed for values in result["axioms"].values()),
                label + ": original logical axiom scope differs")
        for number, stage in enumerate(("compile", "replay", "audit")):
            item = group["stages"][number]
            record = read_json(item["receipt_file"])
            source_path = group["original_work"] + "/" + name.replace(".", "/") + ".lean"
            object_path = source_path[:-5] + ".olean"
            audit_path = "/home/runner/work/_temp/" + group["original_module_folder"] + "/ImportedAudit.lean"
            if stage == "compile":
                command = [compiler, "-DwarningAsError=true", "-j1", "-o", object_path, source_path]
            elif stage == "replay":
                command = [checker, "-v", name]
            else:
                command = [compiler, "-DwarningAsError=true", "-j1", audit_path]
            require(item["stage"] == stage and record == result["records"][number]
                    and record["command"] == command
                    and record["cwd"] == record["LEAN_PATH"] == group["original_work"]
                    and record["log_sha256"] == digest(raw(item["log_file"]))
                    and record["dependency_reuse_sha256"] == digest(raw(group["reuse_file"])),
                    label + ": exact original " + stage + " receipt/log/context differs")
            if stage != "compile":
                require(record["input_object_sha256"] == group["object"]["sha256"],
                        label + ": replay/audit must bind the same original object")
            if stage == "audit":
                require(parse_axioms(raw(item["log_file"]).decode("utf-8"), row["endpoints"])
                        == result["axioms"], label + ": actual original axiom output differs")
        if label == "qnine":
            require(approval["status"] == "EXACT_EXISTING_ACCEPTANCE_EXTRACT_NO_REVERIFICATION",
                    "QNine Root approval must remain an exact existing extract")
            entry = approval["record"]
            ledger = read_json(group["original_ledger_file"])
            require(entry["status"] == "ACCEPTED_INDEPENDENT_FULL16_ROOT13_BINDINGS_PASS"
                    and len(entry["root_checks"]) == 13
                    and all(value is True for value in entry["root_checks"].values())
                    and entry["ledger"]["sha256"] == digest(raw(group["original_ledger_file"]))
                    and ledger["status"] == "PASS_FULL16_ORIGINAL_SOURCE_OBJECT_RECEIPTS_FULL_TYPES"
                    and ledger["original_candidate"] == group["original_candidate"]
                    and ledger["original_object_git_blob"] == group["object"]["git_blob"]
                    and ledger["reviewer_native_executions"] == 0,
                    "QNine original independent full16/Root13 authority differs")
            publication = read_json(group["publication_manifest_file"])
            require(publication["status"] == "ONE_MODULE_THREE_ENDPOINTS_PASS"
                    and publication["gate_status"] == "ONE_MODULE_THREE_ENDPOINTS_PASS"
                    and publication["validation_errors"] == []
                    and len(publication["accepted_modules"]) == 1
                    and publication["accepted_modules"][0]["module"] == name
                    and publication["accepted_endpoints"] == row["endpoints"],
                    "QNine original full3 publisher acceptance differs")
            require(group["trace_status"] == "NO_TRACE_IN_ORIGINAL_CONTROL_OR_APPROVED_IDENTITY"
                    and "trace_sha256" not in spec["dependencies"][name],
                    "QNine absent trace must not be invented")
        else:
            entry = approval["entry"]
            binding = approval["root_binding"]
            require(approval["owned_groups_before"] == 153 and approval["owned_groups_after"] == 154
                    and entry["status"] == "ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT"
                    and binding["checks_passed"] == 78 and len(binding["checks"]) == 78
                    and all(isinstance(value, str) and value for value in binding["checks"])
                    and entry["accepted_import"]["result"]["sha256"] == digest(raw(group["result_file"])),
                    "Inlet exact original Root78 acceptance differs")
            require(entry["complete_custody_blob"] == group["complete_custody"]["git_blob"]
                    and group["complete_custody"]["git_blob"] == "76fcc0377875fda937144b1a2abea12960de920b"
                    and group["trace_status"] == "EXPLICIT_ABSENT_IN_76fcc037"
                    and ".trace" not in spec["materials"][name]["material"],
                    "Inlet original custody and explicitly absent trace differ")
            copy = read_json(group["foundation_copy_file"])
            require(copy["dependency_compilations"] == copy["dependency_replays"] == 0,
                    "Original Inlet Foundation copy performed native")
        require(entry["source_sha256"] == row["source_sha256"]
                and entry["audit_sha256"] == row["audit_sha256"]
                and entry["object_sha256"] == group["object"]["sha256"]
                and entry["object_bytes"] == group["object"]["bytes"]
                and entry["records"] == result["records"] and entry["axioms"] == result["axioms"]
                and entry["endpoints"] == row["endpoints"] and entry["full_types"] == row["type_examples"]
                and str(entry["run"]) == str(group["original_run"]),
                label + ": complete existing Root acceptance fields differ")
        require(shape(spec["materials"][name]["material"][".lean"]) == group["source"]
                and shape(spec["materials"][name]["material"][".olean"]) == group["object"],
                label + ": exact copied source/object identities differ")
        selected.add(name)
        group_results.append({"id": label, "module": name, "original_module_count": 1,
                              "original_endpoint_count": count, "original_dependency_count": 1,
                              "original_accepted_count": 1, "original_native_processes": 3,
                              "current_old_native_processes": 0})
    require(selected == set(order), "Every current old supplier must be bound")
    for name in order:
        item = spec["materials"][name]
        require(item["module"] == name and item["identity"] == spec["dependencies"][name]
                and pin(source_by_module[name]) == shape(item["material"][".lean"]),
                "Exact approved copied source differs: " + name)
        for suffix, identity_key in ((".lean", "source_sha256"), (".olean", "object_sha256"),
                                     (".trace", "trace_sha256")):
            material = item["material"].get(suffix)
            if material is None:
                require(suffix == ".trace" and identity_key not in item["identity"],
                        "Required copied material is absent: " + name + suffix)
                continue
            require(re.fullmatch(r"[a-f0-9]{40}", material["git_blob"]) is not None
                    and re.fullmatch(r"[a-f0-9]{64}", material["sha256"]) is not None
                    and isinstance(material["bytes"], int) and not isinstance(material["bytes"], bool)
                    and 0 < material["bytes"] <= 32 * 1024 * 1024
                    and material["sha256"] == item["identity"][identity_key],
                    "Copied material identity differs: " + name + suffix)
    return {
        "schema": "p196-r91-exact-3-accepted-original-contexts-v1",
        "status": "EXACT_ROOT_ACCEPTED_ORIGINAL_CONTEXTS_VALIDATED_NO_NATIVE",
        "semantic_old_modules": order, "semantic_old_count": 3,
        "original_context_groups": group_results, "validation_only_source_modules": [],
        "dependency_compilations": 0, "dependency_replays": 0,
        "provider_proof_archives_downloaded": 0, "native_processes": 0,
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
    require(len(copied) == 7, "Exactly3 sources/3 original objects/1 Foundation trace required")
    return {
        "schema": "p196-r91-3-accepted-import-copy-receipt-v1",
        "status": "EXACT_3_ROOT_ACCEPTED_GIT_IMPORTS_COPIED_NO_NATIVE",
        "contexts": context_receipt,
        "files": copied,
        "dependency_compilations": 0,
        "dependency_replays": 0,
        "provider_proof_archives_downloaded": 0,
        "native_processes": 0,
    }
