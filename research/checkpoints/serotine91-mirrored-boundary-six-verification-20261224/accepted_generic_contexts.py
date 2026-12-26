"""Validate five accepted imports and their unchanged original contexts; no I/O or native execution."""
import hashlib
import json

FOUNDATION = "P196.Foundations.LychrelDigitSums"
QNINE = "P196.Direct196Nongrowth.QNineCarryLocalControl"
INLET = "P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore"
NEXT = "P196.Direct196Nongrowth.ElevenFiveFourMirroredNext"
EIGHT = "P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming"
FOUR = "P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineInlet"
SEVEN = "P196.Direct196Nongrowth.ElevenFiveFourMirroredSevenFiveReturn"
E17 = "P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming"
OLD = [FOUNDATION, INLET, FOUR, SEVEN, E17]
SUFFIX_ORDER = [EIGHT, FOUR, SEVEN]
SUFFIX_CONTEXT = {"bytes":1413685,"sha256":"efe76af0ff367018cb5d1e5352faeb03a6886069b3285343555f03df861855f3","git_blob":"cc88873862ba6e59490e003c576f7a4137a0930e"}
ROOT_ADMISSION = {"bytes":54393,"sha256":"578b84976f1f0c772a51b5429f154544a6b77bc756aeff46c94894e31055508b","git_blob":"b58865f218d7e5deb7ec35bba1cdca2bccdb82bb"}
PRIOR_NEXT_ROOT = {"bytes":20741,"sha256":"cd327a4891bb6a750157f51413c0605be3398e898dc53fa186a3b2b44a380ce3","git_blob":"7a7546a5cc439f909b9339d7135aebafef64ac1f"}
CUSTODY_PREFIX = "reports/research/Direct196Nongrowth/MirroredPhysicalSuffixThree/51974244433_1"
CUSTODY_COMMIT = "de36ea6f615353891013d9cd697b4532aeda3718"
ORIGINAL_CANDIDATE = "85449a52e891f9664f5fc2bce7fbe96926f0a59f"
ORIGINAL_RUN = "51974244433"
ORIGINAL_JOB = 160695872530
ORIGINAL_ROOT = "r91-mirrored-physical-four-"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def require(ok, message):
    if not ok:
        raise ValueError(message)

def pin(raw):
    require(isinstance(raw, bytes), "Exact bytes required")
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def shape(item):
    return {key: item[key] for key in ("bytes", "sha256", "git_blob")}

def required_files(spec):
    return set(spec["evidence"])

def expected_audit(row):
    require(row["audit_query_order"] == "examples_then_queries"
            and row["audit_layout"] == "batched", "Original full audit layout differs")
    return row["audit_header"] + "\n".join(row["type_examples"]) + "\n" + \
        "".join("#print axioms " + name + "\n" for name in row["endpoints"])

def validate_suffix(raw, base_spec, base_validation, parse_axioms):
    require(pin(raw) == SUFFIX_CONTEXT, "Exact genuine suffix context required")
    context = json.loads(raw)
    require(context["schema"] == "p196-generic-three-suffix-original-copy-only-context-v1"
            and context["current_reuse_indices"] == [1, 2]
            and context["validation_only_indices"] == [0]
            and context["current_binary_reads"] == context["current_native_processes"]
            == context["provider_original_requests"] == 0,
            "Suffix reuse selection and zero execution required")
    files = {}
    require(len(context["files"]) == 63, "All original texts and authority files required")
    for name, entry in context["files"].items():
        body = entry["content"].encode("utf-8")
        require(pin(body) == shape(entry), "Suffix context bytes differ: " + name)
        files[name] = body
    root = json.loads(files["ROOT_ADMISSION.json"])
    manifest = json.loads(files["CONSOLE_MEMBER_MANIFEST.json"])
    peer = json.loads(files["ORIGINAL_COMPLETION_REVIEW.json"])
    prior = json.loads(files["PRIOR_MIRRORED_NEXT_ROOT_ADMISSION.json"])
    require(pin(files["ROOT_ADMISSION.json"]) == ROOT_ADMISSION
            and pin(files["PRIOR_MIRRORED_NEXT_ROOT_ADMISSION.json"]) == PRIOR_NEXT_ROOT,
            "Genuine Root admissions required")
    require(root["status"] == "ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT"
            and root["accepted_module_count"] == 3
            and root["accepted_full_endpoint_count"] == 6
            and root["accepted_original_stage_count"] == 9,
            "Completed original three/full6 admission required")
    require(root["scope"] == {"new_module_count": 3, "new_endpoint_count": 6, "new_native_processes": 9,
                             "old_module_count": 4, "old_native_processes": 0, "project_import_closure_count": 7},
            "Original suffix scope must not be rewritten")
    identity = root["original_identity"]
    require(identity["candidate"] == ORIGINAL_CANDIDATE and str(identity["run"]) == ORIGINAL_RUN
            and identity["job"] == ORIGINAL_JOB and identity["attempt"] == 1
            and identity["custody_commit"] == CUSTODY_COMMIT
            and identity["custody_prefix"] == CUSTODY_PREFIX
            and context["original_identity"] == identity,
            "Original committed run context differs")
    require(manifest["candidate"] == ORIGINAL_CANDIDATE and str(manifest["run"]) == ORIGINAL_RUN
            and manifest["job"] == ORIGINAL_JOB and manifest["attempt"] == 1,
            "Original manifest identity differs")
    require(pin(files["CONSOLE_MEMBER_MANIFEST.json"]) == root["custody"]["manifest"]
            and root["custody"]["decoded_files"] == 62 and root["custody"]["absent_traces"] == 3
            and root["custody"]["original_log_attempts"] == 1
            and root["custody"]["original_archive_attempts"] == 0
            and root["custody"]["original_status"] == "SPENT_CLOSED",
            "Complete closed original custody required")
    require(pin(files["ORIGINAL_COMPLETION_REVIEW.json"]) == root["independent_validation"]["report"]
            and peer["total_executed_checks"] == root["independent_validation"]["checks"] == 3336
            and peer["failure_count"] == 0 and peer["finding_count"] == 21
            and root["independent_validation"]["root_exact_report_reproduced"] is True
            and root["root_actual_replay"]["status"] == "PASS_ACTUAL_EXECUTION_EXACT_REPORT_REPRODUCED",
            "Actual independent original review and Root replay required")
    original = {name[len("original/"):]: body for name, body in files.items() if name.startswith("original/")}
    manifest_files = {item["path"]: item for item in manifest["files"]}
    binary = {item["path"]: item for item in context["binary_refs"]}
    require(len(original) == 59 and len(binary) == 3
            and set(original) | set(binary) == set(manifest_files)
            and not set(original) & set(binary), "Exact 59 text plus three binary context partition required")
    for name, body in original.items():
        require(pin(body) == shape(manifest_files[name]), "Original member differs: " + name)
    for name, descriptor in binary.items():
        require(shape(descriptor) == shape(manifest_files[name]) and name.endswith(".olean"),
                "Existing original binary identity differs")
    def value(name):
        return json.loads(original[ORIGINAL_ROOT + name])
    prepared_raw = original[ORIGINAL_ROOT + "prepare/packet/control.json"]
    run_raw = original[ORIGINAL_ROOT + "run/control.json"]
    prepared, run = json.loads(prepared_raw), json.loads(run_raw)
    require(pin(prepared_raw) == root["original_control"]["prepared"]
            and pin(run_raw) == shape(root["original_control"]["run"])
            and prepared == run and prepared_raw != run_raw,
            "Prepared and installed original control encodings must remain distinct and semantically equal")
    require(json.loads(original[ORIGINAL_ROOT + "preflight/control.json"]) == prepared
            and value("preflight/result.json")["status"] == "PREPARED_ONLY",
            "Original preparation-only preflight required")
    require([row["module"] for row in prepared["modules"]] == SUFFIX_ORDER
            and [len(row["endpoints"]) for row in prepared["modules"]] == [2, 2, 2]
            and prepared["toolchain"] == base_spec["toolchain"]
            and prepared["checker_commit"] == base_spec["checker_commit"]
            and prepared["runtime"] == base_spec["runtime"],
            "Original modules, full endpoints and accepted runtime differ")
    require(prepared["dependency_compilations"] == prepared["dependency_replays"] == 0
            and list(prepared["dependencies"]) == [FOUNDATION, QNINE, INLET, NEXT]
            and {name: prepared["dependencies"][name] for name in (FOUNDATION, QNINE, INLET)}
            == base_spec["dependencies"], "Original exact old4 context required")
    require(prior["status"] == "ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT"
            and prior["module"] == NEXT and prior["scope"]["original_plan_modules"] == 4
            and prior["scope"]["original_plan_full_endpoints"] == 8
            and prior["scope"]["accepted_new_modules"] == 1
            and prior["scope"]["old_native_stages"] == 0,
            "Prior four-module/full8 mixed outcome remains validation-only")
    next_dependency = prepared["dependencies"][NEXT]
    require(next_dependency["source_sha256"] == prior["source"]["sha256"]
            and next_dependency["object_sha256"] == prior["object"]["sha256"]
            and next_dependency["root_acceptance_sha256"] == PRIOR_NEXT_ROOT["sha256"]
            and next_dependency["original_batch_index"] == 0
            and next_dependency["original_batch_module_count"] == 4
            and next_dependency["original_batch_full_endpoint_count"] == 8,
            "Original admitted MirroredNext identity differs")
    require(value("prepare/packet/provenance/ACCEPTED_CONTEXT_VALIDATION.json") == base_validation,
            "Actual old3 context validation receipt differs")
    old_copy = value("prepare/packet/provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json")
    expected_base_files = [{"module": name, "suffix": suffix, **shape(descriptor)}
                           for name in base_spec["semantic_order"]
                           for suffix, descriptor in base_spec["materials"][name]["material"].items()]
    require(old_copy["files"] == expected_base_files and old_copy["contexts"] == base_validation
            and old_copy["native_processes"] == old_copy["dependency_compilations"]
            == old_copy["dependency_replays"] == 0, "Original actual old3 copy receipt differs")
    prefix_validation = value("prepare/packet/provenance/PHYSICAL4_PREFIX_VALIDATION.json")
    prefix_copy = value("prepare/packet/provenance/PHYSICAL4_PREFIX_COPY_RECEIPT.json")
    require(prefix_validation["root_admission"] == prefix_copy["root_admission"] == PRIOR_NEXT_ROOT
            and prefix_validation["original_module_count"] == 4
            and prefix_validation["original_full_endpoint_count"] == 8
            and prefix_validation["original_aggregate_status"] == "FAILED"
            and prefix_validation["semantic_prefix_modules"] == [NEXT]
            and prefix_validation["failed_module_excluded"] == EIGHT
            and prefix_copy["semantic_old_module_count"] == 1 and prefix_copy["copied_file_count"] == 2
            and prefix_validation["native_processes"] == prefix_copy["native_processes"] == 0,
            "Original prefix restoration and failed-target exclusion must remain explicit")
    for suffix, key in ((".lean", "source"), (".olean", "object")):
        record = prefix_copy["files"]["work/" + NEXT.replace(".", "/") + suffix]
        require(shape(record) == shape(prior[key]), "Original MirroredNext actual copied bytes differ")
    aggregate, progress = value("run/result.json"), value("run/progress.json")
    require(aggregate["status"] == "THREE_MODULES_SIX_ENDPOINTS_PASS"
            and progress["status"] == "ALL_MODULES_ACCEPTED" and progress["next_module"] is None
            and aggregate["source_commit"] == ORIGINAL_CANDIDATE
            and str(aggregate["workflow_run"]) == ORIGINAL_RUN
            and aggregate["native_processes"] == progress["native_processes"] == 9
            and aggregate["dependency_compilations"] == aggregate["dependency_replays"] == 0,
            "Actual completed original aggregate required")
    require(len(root["accepted_modules"]) == len(aggregate["accepted_modules"])
            == len(progress["accepted_modules"]) == 3, "Complete original prefix order required")
    prior_targets, bindings = [], []
    for index, (row, accepted) in enumerate(zip(prepared["modules"], root["accepted_modules"])):
        name = row["module"]
        folder = "run/modules/%02d-" % index + name.rsplit(".", 1)[-1] + "/"
        result_raw = original[ORIGINAL_ROOT + folder + "result.json"]
        result = json.loads(result_raw)
        source = original[ORIGINAL_ROOT + "run/work/" + name.replace(".", "/") + ".lean"]
        audit = original[ORIGINAL_ROOT + folder + "ImportedAudit.lean"]
        dependency = value(folder + "evidence/dependency-reuse.json")
        object_path = ORIGINAL_ROOT + "run/work/" + name.replace(".", "/") + ".olean"
        object_pin = shape(binary[object_path])
        require(accepted["index"] == index and accepted["module"] == name
                and accepted["status"] == root["status"]
                and shape(accepted["source"]) == pin(source)
                and shape(accepted["audit"]) == pin(audit)
                and shape(accepted["object"]) == object_pin
                and shape(accepted["original_result"]) == pin(result_raw),
                "Actual admitted original module bytes differ")
        for key in ("source", "audit", "object", "original_result"):
            descriptor = accepted[key]
            require(descriptor["commit"] == CUSTODY_COMMIT
                    and descriptor["path"].startswith(CUSTODY_PREFIX + "/original/"),
                    "Exact committed original material location required")
        require(accepted["trace"] == manifest["absent"][object_path[:-6] + ".trace"]
                and accepted["trace"]["status"] == "ABSENT", "Original trace absence must remain explicit")
        require(pin(source)["sha256"] == row["source_sha256"] == result["source_sha256"]
                and len(source) == row["source_bytes"]
                and pin(audit)["sha256"] == row["audit_sha256"] == result["audit_sha256"]
                and len(audit) == row["audit_bytes"]
                and audit.decode() == expected_audit(row)
                and result["endpoints"] == accepted["endpoints"] == row["endpoints"]
                and result["explicit_type_examples"] == accepted["full_types"] == row["type_examples"]
                and result["full_type_examples"] == accepted["full_endpoint_count"] == 2,
                "Complete original public types and audits required")
        require(value(folder + "evidence/control.json") == row
                and result["status"] == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
                and result["source_commit"] == ORIGINAL_CANDIDATE
                and str(result["workflow_run"]) == ORIGINAL_RUN
                and result["control_sha256"] == pin(prepared_raw)["sha256"]
                and result["driver_sha256"] == prepared["files"]["physical_four_gate.py"]["sha256"]
                and result["object_sha256"] == object_pin["sha256"]
                and result["object_bytes"] == object_pin["bytes"]
                and result["original_source_packet_blob"] == accepted["source_packet"]
                and result["independent_source_review_blobs"] == accepted["independent_source_reviews"],
                "Original source, review and control provenance differs")
        expected_dependency = {"original_dependencies": prepared["dependencies"],
                               "accepted_prior_targets": list(prior_targets),
                               "dependency_compilations": 0, "dependency_replays": 0}
        dependency_raw = original[ORIGINAL_ROOT + folder + "evidence/dependency-reuse.json"]
        require(dependency == expected_dependency == accepted["dependency_snapshot"]["value"]
                and pin(dependency_raw) == shape(accepted["dependency_snapshot"]),
                "Whole original old4 and exact earlier-target prefix required")
        require(result["native_processes"] == 3
                and result["dependency_compilations"] == result["dependency_replays"] == 0
                and accepted["dependency_compilations"] == accepted["dependency_replays"] == 0,
                "Only three original stages and zero old native required")
        require(len(result["records"]) == 3 and result["records"] == accepted["records"],
                "All original native receipts required")
        for stage, receipt in zip(("compile", "replay", "audit"), result["records"]):
            actual = value(folder + "evidence/" + stage + ".json")
            log = original[ORIGINAL_ROOT + folder + "evidence/" + stage + ".log"]
            require(actual == receipt and receipt["stage"] == stage and receipt["status"] == "PASS"
                    and receipt["exit_code"] == 0 and receipt["log_sha256"] == pin(log)["sha256"]
                    and receipt["source_sha256"] == row["source_sha256"]
                    and receipt["audit_source_sha256"] == row["audit_sha256"]
                    and receipt["object_sha256"] == object_pin["sha256"]
                    and receipt["object_bytes"] == object_pin["bytes"]
                    and receipt["dependency_reuse_sha256"] == pin(dependency_raw)["sha256"],
                    "Original stage, log and SAME-object receipt differs")
            require(receipt["limits"] == {"memory_bytes": 8589934592, "cpu_seconds": 1200, "wall_seconds": 1200}
                    and receipt["LEAN_NUM_THREADS"] == "1" and receipt["LEAN_PATH"] == receipt["cwd"],
                    "Original strict resource gates differ")
            command = receipt["command"]
            if stage in ("compile", "audit"):
                require(command[1:3] == ["-DwarningAsError=true", "-j1"]
                        and command[-1].endswith(name.replace(".", "/") + ".lean" if stage == "compile"
                                                else "/ImportedAudit.lean"),
                        "Actual original strict compiler/audit command required")
                if stage == "compile":
                    require(command[3] == "-o" and command[4].endswith(name.replace(".", "/") + ".olean"),
                            "Actual original output-object command required")
            else:
                require(command[1:] == ["-v", name], "Actual original SAME-module replay command required")
            if stage != "compile":
                require(receipt["input_object_sha256"] == object_pin["sha256"], "Original SAME object input required")
        axioms = parse_axioms(original[ORIGINAL_ROOT + folder + "evidence/audit.log"].decode(), row["endpoints"])
        require(axioms == result["axioms"] == accepted["axioms"]
                and all(set(items) <= ALLOWED_AXIOMS for items in axioms.values()), "Original standard axioms required")
        full_item = dict(result, result_path=folder[len("run/"):] + "result.json",
                         result_sha256=pin(result_raw)["sha256"])
        require(aggregate["accepted_modules"][index] == progress["accepted_modules"][index] == full_item,
                "Actual aggregate ordered module entries differ")
        prior_targets.append({"module": name, "source_sha256": result["source_sha256"],
                              "object_sha256": result["object_sha256"], "result_sha256": pin(result_raw)["sha256"]})
        readback = root["root_object_readbacks"][index]
        require(shape(readback) == object_pin and readback["whole_actual_git_binary_readback"] is True
                and readback["commit"] == CUSTODY_COMMIT
                and readback["path"] == accepted["object"]["path"],
                "Genuine Root whole original object custody readback required")
        bindings.append({"index": index, "module": name, "source": pin(source), "audit": pin(audit),
                         "object": object_pin, "result": pin(result_raw), "endpoints": row["endpoints"],
                         "full_type_examples": row["type_examples"], "trace": accepted["trace"],
                         "original_prior_targets": list(expected_dependency["accepted_prior_targets"]),
                         "current_copy": index in (1, 2)})
    require(aggregate["endpoints"] == [endpoint for row in prepared["modules"] for endpoint in row["endpoints"]]
            and len(manifest["absent"]) == 3, "All six original endpoints and all trace absences required")
    runtime = value("runtime-receipt.json")
    require(runtime == root["runtime"] and runtime["records_verified"] == 5145
            and runtime["regular_files_verified"] == 4672 and runtime["source_workflow_catalogue_failure_preserved"] is True
            and runtime["native_processes_launched"] == runtime["runtime_builds"]
            == runtime["p196_compilations"] == runtime["p196_replays"] == 0
            and runtime["manifest_sha256"] == base_spec["runtime"]["manifest_sha256"]
            and runtime["export_receipt_sha256"] == base_spec["runtime"]["export_receipt_sha256"],
            "Original runtime provenance and catalogue qualification required")
    return {"schema": "p196-generic-three-original-suffix-context-validation-v1",
            "status": "EXACT_ROOT_ADMITTED_SUFFIX_ORIGINAL_CONTEXT_VALIDATED",
            "root_admission": ROOT_ADMISSION, "original_identity": identity, "original_module_count": 3,
            "original_endpoint_count": 6, "original_native_processes": 9, "original_old_count": 4,
            "current_copy_modules": [FOUR, SEVEN], "validation_only_current_target": EIGHT,
            "bindings": bindings, "prepared_control": pin(prepared_raw), "run_control": pin(run_raw),
            "current_native_processes": 0, "current_binary_body_reads": 0,
            "dependency_compilations": 0, "dependency_replays": 0, "provider_original_requests": 0}

def validate_contexts(spec, payload, engine, base_adapter, e17_adapter):
    require(engine.NATIVE_PROCESSES == 0, "Accepted validation cannot execute native")
    require(spec["schema"] == "p196-generic-three-five-accepted-imports-v1"
            and spec["status"] == "FIVE_GENUINE_ROOT_ACCEPTED_IMPORTS_COPY_ONLY"
            and spec["semantic_order"] == OLD
            and spec["validation_only_modules"] == [QNINE, NEXT, EIGHT]
            and list(spec["materials"]) == list(spec["dependencies"]) == OLD,
            "Exact current semantic old5 and validation-only context required")
    require(set(payload) == required_files(spec), "Exact context evidence membership required")
    for name, descriptor in spec["evidence"].items():
        require(pin(payload[name]) == shape(descriptor), "Pinned accepted context differs: " + name)
    base_spec = json.loads(payload[spec["base_context_file"]])
    require(spec["toolchain"] == base_spec["toolchain"] and spec["checker_commit"] == base_spec["checker_commit"]
            and spec["runtime"] == base_spec["runtime"], "One accepted runtime identity required")
    base_sources = {name: payload[item["path"]] for name, item in spec["base_validation_sources"].items()}
    base = base_adapter.validate_contexts(base_spec, {name: payload[name] for name in base_spec["evidence"]},
                                         base_sources, engine.parse_axioms)
    suffix = validate_suffix(payload[spec["suffix_context_file"]], base_spec, base, engine.parse_axioms)
    e17 = e17_adapter.validate_context(payload[spec["e17_context_file"]], base_spec["dependencies"][FOUNDATION],
                                      spec["toolchain"], spec["checker_commit"], spec["runtime"],
                                      engine.parse_axioms, engine.NATIVE_PROCESSES)
    context = json.loads(payload[spec["suffix_context_file"]])
    root = json.loads(context["files"]["ROOT_ADMISSION.json"]["content"])
    for name in (FOUNDATION, INLET):
        require(spec["materials"][name] == base_spec["materials"][name]
                and spec["dependencies"][name] == base_spec["dependencies"][name],
                "Existing Foundation/Inlet identity projection differs")
    for item in root["accepted_modules"][1:]:
        name = item["module"]
        identity = {"status": "ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT",
                    "source_sha256": item["source"]["sha256"], "object_sha256": item["object"]["sha256"],
                    "acceptance_source_commit": ORIGINAL_CANDIDATE, "acceptance_workflow_run": ORIGINAL_RUN,
                    "acceptance_result_sha256": item["original_result"]["sha256"],
                    "acceptance_audit_sha256": item["audit"]["sha256"],
                    "root_acceptance_sha256": ROOT_ADMISSION["sha256"], "original_batch_index": item["index"],
                    "original_batch_module_count": 3, "original_batch_full_endpoint_count": 6,
                    "original_accepted_prefix_count": item["index"],
                    "dependency_compilations": 0, "dependency_replays": 0}
        material = {".lean": dict(item["source"], encoding="raw"), ".olean": dict(item["object"], encoding="raw")}
        require(spec["dependencies"][name] == identity
                and spec["materials"][name] == {"module": name, "identity": identity, "material": material},
                "Exact two admitted suffix material projections required")
    descriptor = e17["accepted_import"]
    identity = {"status": "ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT",
                "source_sha256": descriptor["source"]["sha256"], "object_sha256": descriptor["object"]["sha256"],
                "accepted_key": descriptor["accepted_key"],
                "acceptance_source_commit": descriptor["original_context"]["candidate"],
                "acceptance_workflow_run": str(descriptor["original_context"]["run"]),
                "root_acceptance_sha256": descriptor["root_admission"]["sha256"],
                "later_custody_binding_sha256": descriptor["later_root_custody_binding"]["sha256"],
                "original_batch_index": 0, "original_batch_module_count": 1,
                "original_batch_full_endpoint_count": 1, "original_accepted_prefix_count": 0,
                "dependency_compilations": 0, "dependency_replays": 0}
    material = {".lean": dict(descriptor["source_material"], encoding="raw"),
                ".olean": dict(descriptor["object_material"], encoding="raw")}
    require(spec["dependencies"][E17] == identity
            and spec["materials"][E17] == {"module": E17, "identity": identity, "material": material},
            "Exact existing E17 source/object material projection required")
    require(sum(len(item["material"]) for item in spec["materials"].values()) == 11
            and spec["scope"] == {"semantic_old_count": 5, "copied_file_count": 11,
                                  "current_native_processes": 0, "dependency_compilations": 0,
                                  "dependency_replays": 0}, "Five sources/objects and Foundation trace only")
    return {"schema": "p196-generic-three-five-accepted-context-validation-v1",
            "status": "EXACT_FIVE_ACCEPTED_IMPORT_CONTEXTS_VALIDATED_NO_NATIVE",
            "semantic_old_modules": OLD, "validation_only_modules": [QNINE, NEXT, EIGHT],
            "base_context": base, "suffix_context": suffix, "e17_context": e17,
            "dependencies": spec["dependencies"], "material": spec["materials"],
            "native_processes": 0, "dependency_compilations": 0, "dependency_replays": 0,
            "provider_original_requests": 0}

def make_copy_receipt(spec, validation, materials):
    require(validation["status"] == "EXACT_FIVE_ACCEPTED_IMPORT_CONTEXTS_VALIDATED_NO_NATIVE"
            and list(materials) == OLD and validation["dependencies"] == spec["dependencies"],
            "Complete validated semantic old5 required before copying")
    entries = []
    for name in OLD:
        expected = spec["materials"][name]["material"]
        require(set(materials[name]) == set(expected), "Exact actual copied material suffixes required")
        for suffix, descriptor in expected.items():
            actual = pin(materials[name][suffix])
            require(actual == shape(descriptor), "Actual old copied bytes differ: " + name + suffix)
            entries.append({"module": name, "suffix": suffix, **actual})
    require(len(entries) == 11, "Exactly eleven old material files required")
    return {"schema": "p196-generic-three-five-accepted-copy-receipt-v1",
            "status": "EXACT_FIVE_ACCEPTED_SOURCE_OBJECT_IMPORTS_COPIED_NO_NATIVE",
            "semantic_old_modules": OLD, "copied_file_count": 11, "files": entries,
            "suffix_root_admission": ROOT_ADMISSION,
            "e17_root_admission": validation["e17_context"]["accepted_import"]["root_admission"],
            "e17_later_custody_binding": validation["e17_context"]["accepted_import"]["later_root_custody_binding"],
            "native_processes": 0, "dependency_compilations": 0, "dependency_replays": 0,
            "provider_original_requests": 0}
