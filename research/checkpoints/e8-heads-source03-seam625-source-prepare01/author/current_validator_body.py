def validate_primitive_plan(c, bundle, new):
    need(accepted_metadata(c) == ACCEPTED, "Actual Seam625 metadata changed")
    old_path = regular(c["source_repo"], SOURCE_PLAN_PATH)
    need(sha(old_path) == SOURCE_PLAN_SHA and old_path.stat().st_size == SOURCE_PLAN_BYTES,
         "Original LocalColumns source plan changed")
    old = read_json(old_path)
    need(old["native_input"] == PARENT and old["target_order"] == [STAGING["accepted_parent_module"]],
         "Original LocalColumns parent or target changed")
    allowed = {"status", "branch", "proposal_parent_commit", "target_order", "modules", "target_counts",
               "scope", "native_input", "intake_path", "intake_sha256", "actual_intake_control",
               "source_restoration_policy", "evidence", "support_files", "required_result_intake",
               "historical_required_result_intake", "historical_Crop_native_required_result_intake",
               "heads_source03_seam625_staging"}
    need(all(old.get(key) == new.get(key) for key in set(old) | set(new) if key not in allowed),
         "Unsupported original proof-plan change")
    need(new["status"] == "SOURCE_READY_NOT_RUN" and new["native_input"] == ACCEPTED and
         new["branch"] == LOCAL_BRANCH and new["proposal_parent_commit"] == SOURCE and
         new["target_order"] == TARGET_ORDER and new["modules"] == TARGET_BINDINGS and
         new["target_counts"] == EXPECTED_COUNTS and new["scope"] == EXPECTED_SCOPE,
         "Only the fixed repaired Heads source plan is allowed")
    need(new["runner_sha256"] == old["runner_sha256"] == NEW_GATE and
         new["runner_path"] == old["runner_path"] == NEW_GATE_PATH and
         old["intake_sha256"] == B00 and new["intake_sha256"] == INPUT_VALIDATOR_SHA and
         new["intake_path"] == INPUT_VALIDATOR_PATH and new["utility_sha256"] == UTILITY and
         new["historical_required_result_intake"] == old["required_result_intake"] ==
         {"path": RESULT_INTAKE_PATH, "sha256": RESULT_INTAKE, "bytes": 55258} and
         new["required_result_intake"] == NATIVE_RESULT_INTAKE,
         "Original gate or current Seam625 validator differs")
    need(new["historical_Crop_native_required_result_intake"] ==
         {"path": INPUT_VALIDATOR_PATH,
          "sha256": "ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2",
          "bytes": 73969}, "Historical Crop native controller changed")
    actual_control = {"status": INTAKE_STATUS, "pairs": 625, "intake_source_sha256": INPUT_VALIDATOR_SHA,
        "source_plan_sha256": ACCEPTED["source_plan_sha256"],
        "intake_receipt_sha256": ACCEPTED["intake_receipt_sha256"],
        "modules_sha256": ACCEPTED["modules_sha256"],
        "compiler_calls": 0, "checker_calls": 0, "graph_queries": 0}
    need(new["actual_intake_control"] == actual_control, "Actual Seam625 validation authority differs")
    extra = [{key: item[key] for key in ("path", "sha256", "bytes")}
             for item in STAGING["evidence_copies"] + STAGING["actual_metadata"]]
    controls = [{key: item[key] for key in ("path", "sha256", "bytes")}
                for item in SOURCE_CONTROL_BINDINGS]
    need(len(old["evidence"]) == 465 and new["evidence"] == old["evidence"] + extra and
         len(old["support_files"]) == 21 and new["support_files"] == old["support_files"] + controls,
         "Original465 evidence or original21 support dictionaries changed")
    stage = new["heads_source03_seam625_staging"]
    need(stage["status"] == "SOURCE_ONLY_REVIEWED_UNCOMPILED_ACTUAL_SEAM625_BOUND" and
         stage["original_source_commit"] == SOURCE and stage["original_source_tree"] == SOURCE_TREE and
         stage["original_source_plan_sha256"] == SOURCE_PLAN_SHA and
         stage["accepted_dependency_modules_sha256"] == ACCEPTED["modules_sha256"] and
         stage["accepted_dependency_count"] == STAGING["required_project_dependency_count"] == 102 and
         stage["accepted_dependency_names"] == STAGING["required_project_dependency_names"] and
         stage["original_dependency_count"] == 100 and stage["accepted_crop_count"] == 0 and
         stage["accepted_LEFT_count"] == stage["accepted_Seam_count"] == 1 and
         stage["actual_metadata"] == STAGING["actual_metadata"] and
         stage["pending_external_source_dependencies"] == [] and
         stage["same_cohort_imports"] == STAGING["same_cohort_imports"] == [] and
         stage["endpoint_counts"] == [3] and stage["source_control_installations"] == SOURCE_CONTROL_BINDINGS and
         stage["all102_required_imports_must_equal_actual_restored_map"] is True and
         stage["no_accepted_proof_repetition"] is True and stage["all_public_types_preserved"] is True and
         stage["current_source_review"] == STAGING["source_review"] and
         stage["current_source_API"] == STAGING["source_api"] and
         stage["actual_input_admission"] == STAGING["root_admission"],
         "Exact accepted102 and single pending target binding differs")
    def bound(key):
        return read_json(pinned(bundle, {field: STAGING[key][field]
                                        for field in ("path", "sha256", "bytes")}))
    def text_pin(key):
        return {field: STAGING[key][field] for field in ("git_blob", "sha256", "bytes")}
    specification, packet, peer, api, deps, history = (bound(key) for key in
        ("closed_source_descriptor", "source_packet", "source_review", "source_api",
         "source_dependencies", "historical_source_descriptor"))
    need(specification["schema"] == "p196.e8.heads-source03-seam625-runtime-source-descriptor.v1" and
         specification["status"] == "EXACT_SOURCE_GENUINE_REUSED_ACTUAL_SEAM625_BOUND_UNCOMPILED" and
         specification["target_order"] == TARGET_ORDER and len(specification["targets"]) == 1 and
         specification["scope"]["target_count"] == 1 and
         specification["scope"]["endpoint_count"] == 3 and
         specification["scope"]["endpoint_counts"] == [3] and
         specification["scope"]["union_dependency_count"] == 102 and
         specification["scope"]["original_dependency_count"] == 100 and
         specification["scope"]["accepted_Crop_required_count"] == 0 and
         specification["scope"]["preserved_Crop_count"] == 1 and
         specification["scope"]["accepted_LEFT_count"] == specification["scope"]["accepted_Seam_count"] == 1 and
         specification["scope"]["pending_external_source_dependencies"] ==
         specification["scope"]["same_cohort_imports"] == [] and
         all(specification["scope"][key] is False for key in
             ("LEFT_recompile", "LEFT_replay", "Seam_recompile", "Seam_replay")) and
         specification["historical_source_descriptor"] == text_pin("historical_source_descriptor") and
         specification["historical_pending_fields_preserved"] is True and
         specification["source_change_count"] == 2 and
         specification["actual_source_freeze"] is None and specification["native_result"] is None,
         "Closed single-source descriptor or exact102 scope differs")
    need(peer["schema"] == "p196.e8.heads-source03-two-region-genuine-source-review.v1" and
         peer["status"] == "PASS_GENUINE_SOURCE_REVIEW_UNCOMPILED" and
         peer["current_complete_interface"] == specification["source_api"] == text_pin("source_api") and
         peer["historical_dependencies"] == specification["source_dependencies"] == text_pin("source_dependencies") and
         peer["exact_delta"] == specification["source_inverse"] == text_pin("source_inverse") and
         peer["source"] == text_pin("heads_source") and peer["passed"] == 391 and peer["failed"] == 0 and
         peer["blockers"] == peer["source_changes_requested"] == peer["interface_changes_requested"] == [] and
         peer["native_acceptance"] is None and
         peer["actual_source03_plan"] is peer["actual_source03_bundle"] is peer["actual_source03_object"] is None and
         peer["new_accepted_modules"] == peer["new_accepted_endpoints"] == 0 and
         all(peer["actions"][key] == 0 for key in ("compiler", "checker", "original", "ownlog",
                                                  "opaque_body", "LOCAL_source_GET", "ref")) and
         peer["checks"] == specification["current_source_checks"] == text_pin("source_review_checks") and
         specification["current_source_review"] == text_pin("source_review"),
         "Exact genuine SOURCE03 repair authority differs")
    peer_checks = bound("source_review_checks")
    need(peer_checks["schema"] == "p196.e8.heads-source03-independent-source-checks.v1" and
         peer_checks["status"] == "PASS_EXACT_SOURCE03_REPAIR_UNCOMPILED" and
         peer_checks["passed"] == len(peer_checks["checks"]) == 391 and peer_checks["failed"] == 0 and
         peer_checks["failures"] == [] and peer_checks["headers_unchanged"] == 7 and
         peer_checks["public_types_unchanged"] == 3 and peer_checks["whole_bodies_unchanged"] == 5 and
         peer_checks["supplier_bodies_reused"] == 48 and peer_checks["private_aliases_unchanged"] == 7 and
         peer_checks["accepted_required_records"] == 102 and
         all(len(item) == 2 and item[1] is True for item in peer_checks["checks"]),
         "Closed SOURCE03 complete source-interface checks differ")
    author_custody = bound("source_author_custody")
    need(author_custody["schema"] == "p196.e8.heads-source03-genuine-custody.v1" and
         author_custody["status"] == "CLOSED_GENUINE_SOURCE_REVIEW_UNCOMPILED" and
         author_custody["manifest"] == specification["source_manifest"] == text_pin("source_author_manifest") and
         author_custody["source"] == peer["source"] and
         author_custody["report"] == text_pin("source_review") and
         author_custody["checks"] == text_pin("source_review_checks") and
         author_custody["current_complete_interface"] == text_pin("source_api") and
         specification["source_custody"] == text_pin("source_author_custody") and
         author_custody["source_changes_requested"] == [] and author_custody["new_kernel_credit"] == 0,
         "Complete current genuine source custody differs")
    need(packet["schema"] == "p196.e8.heads-source03-genuine-complete-handoff.v1" and
         packet["status"] == "FULL_CLOSED_PASS_SOURCE03_UNCOMPILED" and
         packet["source"] == text_pin("heads_source") and
         packet["report"] == text_pin("source_review") and
         packet["checks"] == text_pin("source_review_checks") and
         packet["interface"] == text_pin("source_api") and
         packet["manifest"] == text_pin("source_author_manifest") and
         packet["custody"] == text_pin("source_author_custody") and
         specification["source_packet"] == text_pin("source_packet") and
         packet["passed"] == 391 and packet["unchanged_headers"] == 7 and
         packet["unchanged_public_types"] == 3 and packet["unchanged_complete_bodies"] == 5 and
         packet["changed_proof_bodies"] == 2 and packet["unchanged_private_aliases"] == 7 and
         packet["unchanged_complete_supplier_bodies"] == 48 and packet["accepted_required_records"] == 102 and
         packet["source_changes_requested"] == [] and
         packet["actual_source03_freeze"] is packet["native_acceptance"] is None,
         "Complete current source genuine handoff differs")
    adoption = bound("source_root_adoption")
    need(adoption["schema"] == "p196.e8.heads-source03-root-source-adoption.v1" and
         adoption["status"] == "SOURCE03_GENUINE_REVIEW_ADOPTED_UNCOMPILED" and
         adoption["source"] == text_pin("heads_source") and
         adoption["current_API"] == text_pin("source_api") and
         adoption["report"] == text_pin("source_review") and
         adoption["peer"] == text_pin("source_packet") and
         adoption["manifest"] == text_pin("source_author_manifest") and
         adoption["custody"] == text_pin("source_author_custody") and
         adoption["repair_contract"] == text_pin("source_inverse") and
         adoption["actual_failed_source"] == peer["historical_source02"] and
         adoption["actual_failed_strict_log"] == peer["actual_strict_log"] and
         adoption["independent_passed"] == 391 and adoption["accepted_required_records"] == 102 and
         adoption["unchanged_public_types"] == 3 and adoption["new_kernel_credit"] == 0 and
         adoption["source_changes_requested"] == [] and
         adoption["actual_source03_freeze"] is adoption["native_acceptance"] is None and
         specification["source_root_adoption"] == text_pin("source_root_adoption"),
         "Exact root adoption of current SOURCE03 differs")
    need(api["schema"] == "p196.e8.heads-source03-independent-complete-interface.v1" and
         api["status"] == "SOURCE03_REVIEW_INTERFACE_UNCOMPILED" and
         api["module"] == TARGET_ORDER[0] and api["source"] == text_pin("heads_source") and
         api["public_endpoint_count"] == 3 and api["declaration_count"] == 7 and
         api["historical_API"] == peer["historical_API"] and
         api["historical_dependency_document"] == text_pin("source_dependencies") and
         api["source_delta"] == text_pin("source_inverse") and api["unchanged_public_types"] is True and
         api["native_acceptance"] is api["source03_actual_freeze"] is None and
         api["current_input"]["actualSeam625"] == text_pin("root_admission") and
         api["current_input"]["required102"] == text_pin("complete102_binding") and
         api["current_input"]["logical_dependencies_unchanged"] is True and
         deps["schema"] == "p196.e8.seam-heads-source02.complete-dependencies.v1" and
         deps["target"]["source"] == peer["historical_source02"] and
         deps["accepted_record_count"] == len(deps["complete_accepted_records"]) == 101 and
         len(deps["original100_records"]) == 100 and deps["logical_count"] == 103 and
         deps["required_external_logical_count"] == 102 and
         deps["required_external_accepted_count"] == 101 and deps["required_external_pending_count"] == 1 and
         deps["accepted_object_union_created"] is False,
         "Complete current interface or preserved historical logical inventory differs")
    admission, seam_root, bindings, complete, parent624 = (bound(key) for key in
        ("root_admission", "seam_root", "input_bindings", "complete102_binding", "parent624_authority"))
    seam = STAGING["accepted_Seam_module"]
    need(admission["schema"] == "e8-seam-on-left-actual625-admission-v1" and
         admission["status"] == "ACCEPTED_ACTUAL625_EXACT_LEFT624_PLUS_PREVIOUSLY_ACCEPTED_SEAM" and
         admission["actual"]["pairs"] == 625 and admission["parent"]["pairs"] == 624 and
         admission["actual"]["complete_parent_records_unchanged"] == 624 and
         admission["actual"]["added_module"] == seam and
         admission["actual"]["map"]["sha256"] == ACCEPTED["modules_sha256"] and
         admission["actual"]["receipt"]["sha256"] == ACCEPTED["intake_receipt_sha256"] and
         admission["actual"]["plan"]["sha256"] == ACCEPTED["source_plan_sha256"] and
         admission["actual"]["required102"] == text_pin("complete102_binding") and
         admission["actual"]["accepted_theorem_root"] == text_pin("seam_root") and
         admission["verification"]["semantic_failed"] == 0 and
         admission["verification"]["all_parent_records_exact"] is True and
         admission["verification"]["full_new_native_provenance_preserved"] is True and
         admission["verification"]["failed_siblings_excluded"] is True and
         admission["mathematical_credit"]["new_kernel_modules"] ==
         admission["mathematical_credit"]["new_endpoints"] == 0 and
         bindings["input"] == ACCEPTED and bindings["actual_admission"] ==
         specification["root_admission"] == text_pin("root_admission") and
         bindings["required102"] == specification["required102"] == text_pin("complete102_binding") and
         bindings["parent_map"] == admission["parent"]["map"] == text_pin("parent624_authority") and
         bindings["no_input_union"] is True and bindings["no_accepted_proof_repetition"] is True and
         bindings["target_order"] == TARGET_ORDER and bindings["endpoint_counts"] == [3] and
         bindings["required_accepted_count"] == 102 and bindings["current_required_Crop_count"] == 0 and
         bindings["current_required_LEFT_count"] == bindings["current_required_Seam_count"] == 1 and
         bindings["actual_new_source_freeze"] is None and
         specification["input_contract"] == text_pin("input_bindings"),
         "Exact actual Seam625 input admission differs")
    need(seam_root["schema"] == "p196.e8.seam-native01-root-semantic-acceptance.v1" and
         seam_root["status"] == "ACCEPTED_STRICT_SAME_OBJECT_REPLAY_AND_IMPORTED_ENDPOINT_AUDIT_SEAM_ONLY" and
         seam_root["module"] == seam and seam_root["accepted_module_count"] == 1 and
         seam_root["accepted_endpoint_count"] == len(seam_root["endpoints"]) == 3 and
         seam_root["source"] == deps["pending_Seam"]["source"] and
         seam_root["source"] == bindings["accepted_Seam_source"] and
         seam_root["object"] == bindings["accepted_Seam_object"] and
         specification["current_Seam_acceptance"] == bindings["accepted_Seam_native_root"] == text_pin("seam_root") and
         peer["accepted_input"]["root"] == text_pin("root_admission") and
         peer["accepted_input"]["required102"] == text_pin("complete102_binding") and
         peer["accepted_input"]["map"] == api["current_input"]["map"] == admission["actual"]["map"] and
         peer["accepted_input"]["pairs"] == 625 and peer["accepted_input"]["required_records"] == 102 and
         peer["accepted_input"]["all_record_equality"] is True and
         peer["accepted_input"]["no_provider_recompile"] is peer["accepted_input"]["no_provider_replay"] is True and
         seam not in TARGET_BINDINGS and STAGING["accepted_Seam_input_only"] is True,
         "Accepted Seam proof authority or historical input-only boundary differs")
    accepted_root = c["root"] / "accepted_seam625/intake"
    accepted = read_json(regular(accepted_root, "modules.json"))
    need(len(accepted) == 625 and len(parent624) == 624 and
         set(accepted) - set(parent624) == {seam} and
         all(accepted.get(name) == record for name, record in parent624.items()) and
         not set(TARGET_ORDER) & set(accepted),
         "Original624 preservation, Seam sole addition or target exclusion differs")
    need(complete["schema"] == "e8-seam-on-left-current-required102-v1" and
         complete["record_count"] == len(complete["records"]) == 102 and
         complete["actual_map"] == admission["actual"]["map"] and
         complete["added_accepted_module"] == seam and complete["accepted_native_root"] == text_pin("seam_root") and
         complete["original_required101"] == deps["exact_required101_authority"] and
         complete["future_target_order"] == [] and complete["future_targets_compiled"] is False and
         complete["new_input_union_inferred"] is False and
         set(complete["records"]) == set(deps["complete_accepted_records"]) | {seam} and
         all(complete["records"][name] == record for name, record in deps["complete_accepted_records"].items()) and
         all(complete["records"][name] == record for name, record in deps["original100_records"].items()),
         "Complete102 records do not extend the exact original101")
    for name, record in complete["records"].items():
        need(accepted.get(name) == record, "Complete accepted record changed: " + name)
    record = accepted[seam]
    need(record == admission["actual"]["added_complete_record"] == bindings["accepted_Seam_complete_record"] and
         record["source_sha256"] == seam_root["source"]["sha256"] and
         record["object_sha256"] == seam_root["object"]["sha256"] and
         record["imports"] == deps["pending_Seam"]["imports"] and
         record["endpoints"] == deps["pending_Seam"]["endpoints"] ==
         [item["name"] for item in seam_root["endpoints"]],
         "Accepted Seam complete source/object/provenance identity differs")
    for kind in ("source", "object"):
        pinned(accepted_root / "payload",
            {"path": record[kind], "sha256": record[kind + "_sha256"], "bytes": seam_root[kind]["bytes"]})
    texts = {}
    for position, original in enumerate(specification["targets"]):
        name, target = TARGET_ORDER[position], TARGET_BINDINGS[TARGET_ORDER[position]]
        source_api = api
        source_pin = {key: original[key] for key in ("git_blob", "sha256", "bytes")}
        old_target = history["targets"][position]
        need(original["module"] == source_api["module"] == deps["target"]["module"] == name and
             source_pin == source_api["source"] == peer["source"] == packet["source"] and
             deps["target"]["source"] == peer["historical_source02"] and
             all(original[key] == target[key] for key in ("module", "path", "sha256", "bytes",
                 "imports", "endpoints", "options", "classification", "definition_only")) and
             all(original[key] == old_target[key] for key in
                 ("module", "path", "imports", "endpoints", "options", "classification", "definition_only")) and
             {key: old_target[key] for key in ("git_blob", "sha256", "bytes")} == peer["historical_source02"] and
             original["actual_acceptance"] is False and target["new_mathematical_credit"] is True and
             source_api["imports"] == target["imports"] == deps["target"]["imports"] and
             original["pending_same_cohort"] == [] and
             history["target_count"] == 1 and history["endpoint_count"] == 3 and
             history["source_API"] == source_api["historical_API"] == peer["historical_API"] and
             history["dependencies"] == text_pin("source_dependencies") and
             history["accepted_prerequisite_record_count"] == 101 and
             history["pending_prerequisite_modules"] == [seam] and
             history["recompile_accepted_or_first_Seam_prefix"] is False and
             history["replay_accepted_or_first_Seam_prefix"] is False,
             "Fixed repaired-source descriptor or historical ancestor differs")
        source_path = regular(bundle, "source/" + name.replace(".", "/") + ".lean")
        need(sha(source_path) == target["sha256"] and source_path.stat().st_size == target["bytes"],
             "Mathematical source bytes differ")
        text = source_path.read_text(encoding="utf-8")
        texts[name] = text
        need(all(ord(char) <= 65535 for char in text), "Unexpected UTF16 coordinate width")
        need(re.findall(r"^import (\S+)$", text, re.M) == target["imports"] and
             re.findall(r"^set_option .+$", text, re.M) == target["options"] and
             re.findall(r"^namespace (\S+)$", text, re.M) == [original["namespace"]],
             "Source imports, options or namespace differ")
        scoped_endpoints(text, target["endpoints"], False)
        need(not re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by)\b", text),
             "Unacceptable source token")
        need(len(source_api["declarations"]) == 7 and
             len(source_api["public_types"]) == 3 and
             [item["name"] for item in source_api["public_types"]] ==
             source_api["printed_endpoints"] == target["endpoints"] and
             [item["type"] for item in source_api["public_types"]] ==
             [item["source_header"] for item in original["intended_types"]] and
             [item["type_pin"] for item in source_api["public_types"]] ==
             [item["statement_pin"] for item in original["intended_types"]],
             "Exact declaration inventory or complete public statement differs")
        for item in source_api["declarations"]:
            need(0 <= item["start_utf16"] <= item["type_end_utf16"] <= item["end_utf16"] <= len(text) and
                 text[item["start_utf16"]:item["end_utf16"]] == item["definition"] and
                 text[item["start_utf16"]:item["type_end_utf16"]] == item["header"] and
                 item["definition"].startswith(item["header"]) and text.count(item["definition"]) == 1,
                 "Complete source declaration header/body differs")
        for item in source_api["public_types"]:
            need(text[item["start_utf16"]:item["type_end_utf16"]] == item["type"] and
                 item["type_end_utf16"] <= item["end_utf16"] <= len(text),
                 "Complete public type coordinates differ")
        suppliers = {}
        for item in source_api["supplier_source_files"]:
            source_pin = {key: item[key] for key in ("git_blob", "sha256", "bytes")}
            candidates = [module for module, row in accepted.items() if row["source_sha256"] == source_pin["sha256"]]
            need(len(candidates) == 1 and item["role"] not in suppliers, "Supplier source identity is not unique")
            module = candidates[0]
            row = accepted[module]
            source_path = pinned(accepted_root / "payload",
                {"path": row["source"], "sha256": row["source_sha256"], "bytes": source_pin["bytes"]})
            source_text = source_path.read_text(encoding="utf-8")
            suppliers[item["role"]] = (module, source_pin, source_text)
        need(len(suppliers) == 10 and len(source_api["complete_supplier_declarations"]) == 48,
             "Complete supplier inventory differs")
        for item in source_api["complete_supplier_declarations"]:
            module, source_pin, provider = suppliers[item["role"]]
            need(item["source"] == source_pin and provider.count(item["definition"]) == 1 and
                 item["definition"].startswith(item["header"]) and
                 0 <= item["start_utf16"] <= item["type_end_utf16"] <= item["end_utf16"] <= len(provider) and
                 provider[item["start_utf16"]:item["end_utf16"]] == item["definition"] and
                 provider[item["start_utf16"]:item["type_end_utf16"]] == item["header"],
                 "Complete exact supplier declaration differs")
        need(len(source_api["private_aliases"]) == 7, "Private alias inventory differs")
        for item in source_api["private_aliases"]:
            candidates = [value for value in suppliers.values() if value[1] == item["source"]]
            need(len(candidates) == 1, "Private alias supplier source is not unique")
            module, source_pin, provider = candidates[0]
            owners = [row for row in source_api["complete_supplier_declarations"]
                      if row["source"] == source_pin and row["qualified_name"] == item["target"]]
            need(len(owners) == 1 and owners[0]["private"] is True and
                 owners[0]["header"] == item["supplier_header"] and
                 owners[0]["definition"] == item["supplier_definition"] and
                 owners[0]["header_pin"] == item["supplier_header_pin"] and
                 owners[0]["definition_pin"] == item["supplier_definition_pin"] and
                 text[item["start_utf16"]:item["end_utf16"]] == item["definition"] and
                 text.count(item["definition"]) == 1 and item["source"] == source_pin and item["module"] == module and
                 re.search(r'macro "' + re.escape(item["token"]) + r'" : term =>\s+pure \(Lean.mkIdent \(Lean.mkPrivateNameCore\s+' +
                           re.escape(chr(96) + module) + r'\s+' + re.escape(chr(96) + item["target"]) + r'\)\)', item["definition"]),
                 "Exact bound private alias differs")
    seen, per_source = set(), {}
    positions = {name: index for index, name in enumerate(TARGET_ORDER)}
    observed_edges = []
    for name in TARGET_ORDER:
        local_seen, local_pending = set(), set()
        def local_visit(child):
            if child in TARGET_BINDINGS:
                need(positions[child] < positions[name], "Same-cohort imports require an earlier pending target")
                if child in local_pending:
                    return
                local_pending.add(child)
                for dependency in TARGET_BINDINGS[child]["imports"]:
                    need(dependency.startswith("P196."), "Unexpected standard same-cohort dependency")
                    local_visit(dependency)
                return
            need(child in accepted, "External dependency must be an original accepted project module")
            if child in local_seen:
                return
            local_seen.add(child)
            for dependency in accepted[child]["imports"]:
                if dependency.startswith("P196."):
                    local_visit(dependency)
        direct_internal = []
        for child in TARGET_BINDINGS[name]["imports"]:
            need(child.startswith("P196."), "No standard direct import is allowed")
            if child in TARGET_BINDINGS:
                direct_internal.append(child)
            local_visit(child)
        if direct_internal:
            observed_edges.append({"module": name, "imports": direct_internal})
        descriptor = next(item for item in specification["targets"] if item["module"] == name)
        need(local_pending == set(descriptor["pending_same_cohort"]) == set() and
             sorted(local_seen) == descriptor["required_project_dependency_names"] and
             len(local_seen) == descriptor["required_project_dependency_count"] == 102,
             "Per-source exact accepted ancestor closure differs")
        seen.update(local_seen)
        per_source[name] = len(local_seen)
    need(observed_edges == STAGING["same_cohort_imports"] == [] and
         STAGING["same_batch_predecessors_require_successful_strict_gates"] is True and
         per_source == STAGING["per_source_project_dependency_counts"] and
         sorted(seen) == STAGING["required_project_dependency_names"] and
         set(complete["records"]) == seen and len(seen) == 102,
         "Exact accepted102 closure and no pending edge differ")
    need(STAGING["accepted_LEFT_module"] in seen and STAGING["accepted_Seam_module"] in seen and
         STAGING["context_only_Crop_module"] not in seen and
         STAGING["context_only_Crop_module"] in accepted,
         "Required102 must be original100 plus LEFT and Seam, with Crop preserved context-only")
    old_parent = old["modules"][STAGING["accepted_parent_module"]]
    need(old_parent["sha256"] == accepted[STAGING["accepted_parent_module"]]["source_sha256"] ==
         STAGING["accepted_parent_source_sha256"], "Accepted LocalColumns source differs")
    for item in list(old["modules"].values()) + old["evidence"] + old["support_files"]:
        pinned(c["source_repo"], {key: item[key] for key in ("path", "sha256", "bytes")})
    for path, key in ((new["runner_path"], "runner_sha256"), (new["intake_path"], "intake_sha256"),
                      (new["utility_path"], "utility_sha256")):
        need(sha(regular(c["source_repo"], path)) == new[key], "Exact control bytes changed")
    for item in SOURCE_CONTROL_BINDINGS:
        pinned(c["source_repo"], {key: item[key] for key in ("path", "sha256", "bytes")})
    pinned(c["source_repo"], NATIVE_RESULT_INTAKE)
    return {name: accepted[name] for name in sorted(seen)}

