def validate_primitive_plan(c, bundle, new):
    need(accepted_metadata(c) == ACCEPTED, "Actual Sixth-on-Carry625 metadata changed")
    old_path = regular(c["source_repo"], SOURCE_PLAN_PATH)
    need(sha(old_path) == SOURCE_PLAN_SHA and old_path.stat().st_size == SOURCE_PLAN_BYTES,
         "Original LocalColumns source plan changed")
    old = read_json(old_path)
    need(old["native_input"] == PARENT and old["target_order"] == [STAGING["accepted_parent_module"]],
         "Original LocalColumns parent or target changed")
    allowed = {"status", "branch", "proposal_parent_commit", "target_order", "modules", "target_counts",
               "scope", "native_input", "intake_path", "intake_sha256", "actual_intake_control",
               "source_restoration_policy", "evidence", "support_files", "required_result_intake",
               "historical_required_result_intake", "historical_Tail_native_required_result_intake",
               "late_terminal_three_sixth625_staging"}
    need(all(old.get(key) == new.get(key) for key in set(old) | set(new) if key not in allowed),
         "Unsupported original proof-plan change")
    need(new["status"] == "SOURCE_READY_NOT_RUN" and new["native_input"] == ACCEPTED and
         new["branch"] == LOCAL_BRANCH and new["proposal_parent_commit"] == SOURCE and
         new["target_order"] == TARGET_ORDER and new["modules"] == TARGET_BINDINGS and
         new["target_counts"] == EXPECTED_COUNTS and new["scope"] == EXPECTED_SCOPE,
         "Only the fixed three-target late-terminal source plan is allowed")
    need(new["runner_sha256"] == old["runner_sha256"] == NEW_GATE and
         new["runner_path"] == old["runner_path"] == NEW_GATE_PATH and
         old["intake_sha256"] == B00 and new["intake_sha256"] == INPUT_VALIDATOR_SHA and
         new["intake_path"] == INPUT_VALIDATOR_PATH and new["utility_sha256"] == UTILITY and
         new["historical_required_result_intake"] == old["required_result_intake"] ==
         {"path": RESULT_INTAKE_PATH, "sha256": RESULT_INTAKE, "bytes": 55258} and
         new["required_result_intake"] == NATIVE_RESULT_INTAKE,
         "Original gate or current Sixth-on-Carry625 validator differs")
    need(new["historical_Tail_native_required_result_intake"] ==
         {"path": INPUT_VALIDATOR_PATH,
          "sha256": "ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2",
          "bytes": 73969}, "Historical Tail native controller changed")
    actual_control = {"status": INTAKE_STATUS, "pairs": 625, "intake_source_sha256": INPUT_VALIDATOR_SHA,
        "source_plan_sha256": ACCEPTED["source_plan_sha256"],
        "intake_receipt_sha256": ACCEPTED["intake_receipt_sha256"],
        "modules_sha256": ACCEPTED["modules_sha256"],
        "compiler_calls": 0, "checker_calls": 0, "graph_queries": 0}
    need(new["actual_intake_control"] == actual_control, "Actual Sixth-on-Carry625 validation authority differs")
    extra = [{key: item[key] for key in ("path", "sha256", "bytes")}
             for item in STAGING["evidence_copies"] + STAGING["actual_metadata"]]
    controls = [{key: item[key] for key in ("path", "sha256", "bytes")}
                for item in SOURCE_CONTROL_BINDINGS]
    need(len(old["evidence"]) == 465 and new["evidence"] == old["evidence"] + extra and
         len(old["support_files"]) == 21 and new["support_files"] == old["support_files"] + controls,
         "Original465 evidence or original21 support dictionaries changed")
    stage = new["late_terminal_three_sixth625_staging"]
    need(stage["status"] == "SOURCE_ONLY_REVIEWED_UNCOMPILED_ACTUAL_SIXTH_CARRY625_BOUND" and
         stage["original_source_commit"] == SOURCE and stage["original_source_tree"] == SOURCE_TREE and
         stage["original_source_plan_sha256"] == SOURCE_PLAN_SHA and
         stage["accepted_dependency_modules_sha256"] == ACCEPTED["modules_sha256"] and
         stage["accepted_dependency_count"] == STAGING["required_project_dependency_count"] == 104 and
         stage["accepted_dependency_names"] == STAGING["required_project_dependency_names"] and
         stage["original_dependency_count"] == 102 and
         stage["accepted_tail_count"] == stage["accepted_carry_count"] == 1 and
         stage["accepted_sixth_logical_count"] == 0 and stage["actual_input_pairs"] == 625 and
         stage["actual_metadata"] == STAGING["actual_metadata"] and
         stage["pending_external_source_dependencies"] == [] and
         stage["same_cohort_imports"] == STAGING["same_cohort_imports"] and
         stage["endpoint_counts"] == [10, 2, 1] and stage["source_control_installations"] == SOURCE_CONTROL_BINDINGS and
         stage["all104_required_imports_must_equal_actual_restored_map"] is True and
         stage["all105_historical_records_preserved"] is True and
         stage["no_accepted_proof_repetition"] is True and stage["all_public_types_preserved"] is True,
         "Exact accepted104 and three-target source scope differs")
    def bound(key):
        return read_json(pinned(bundle, {field: STAGING[key][field]
                                        for field in ("path", "sha256", "bytes")}))
    def text_pin(key):
        return {field: STAGING[key][field] for field in ("git_blob", "sha256", "bytes")}
    specification, packet, peer, checks = (bound(key) for key in
        ("closed_source_descriptor", "source_packet", "source_review", "source_checks"))
    source_api, source_dependencies = bound("source_api"), bound("source_dependencies")
    source_custody = bound("source_review_custody")
    base_author, base_checks, base_custody = (bound(key) for key in
        ("base_source_author", "base_source_checks", "base_source_custody"))
    interface_inverse, root_source_adoption = (bound(key) for key in
        ("source_interface_inverse", "source_root_adoption"))
    need(specification["schema"] == "p196.late-terminal-three-sixth625-closed-source-descriptor.v1" and
         specification["status"] == "EXACT_THREE_TARGET_SOURCE_COHORT_ROOT_ADOPTED_UNCOMPILED" and
         specification["target_order"] == TARGET_ORDER and len(specification["targets"]) == 3 and
         specification["scope"] == STAGING["source_scope"] and
         specification["source_revision"] == "SOURCE01" and specification["preparation_sequence"] == 1 and
         specification["actual_source_freeze"] is None and specification["native_result"] is None and
         specification["root_source_adoption"] == text_pin("source_root_adoption"),
         "Closed three-target ordinary-source descriptor differs")
    need(packet["schema"] == "p196.late-terminal-three-source01.source-packet.v1" and
         packet["status"] == "THREE_TARGET_SOURCE_ONLY_UNCOMPILED_READY_FOR_ROOT_SOURCE_REVIEW" and
         packet["source_order"] == TARGET_ORDER and
         packet["source_API"] == text_pin("source_api") and
         packet["dependencies"] == text_pin("source_dependencies") and
         packet["accepted_external_count"] == 104 and
         packet["same_cohort_edges"] == STAGING["same_cohort_imports"] and
         packet["no_Q13_Q18_prerequisite"] is True and packet["no_accepted_source_rebuild"] is True and
         packet["new_kernel_credit"] == 0 and
         all(packet[key] is None for key in ("actual_source_freeze", "actual_object", "native_result")) and
         source_api["schema"] == "p196.late-terminal-three-source01.complete-source-api.v1" and
         source_api["status"] == "FULL_SOURCE_IMPLEMENTATION_BINDINGS_UNCOMPILED" and
         source_api["source_compiled"] is False and
         source_api["actual_source_freeze"] is None and source_api["actual_native"] is None and
         [item["module"] for item in source_api["source_modules"]] == TARGET_ORDER and
         [len(item["declarations"]) for item in source_api["source_modules"]] == [30, 21, 8] and
         [len(item["endpoints"]) for item in source_api["source_modules"]] == [10, 2, 1] and
         len(source_api["accepted_provider_files"]) == 14 and
         len(source_api["macro_targets"]) == len(source_api["inherited_macro_bindings"]) == 19,
         "Complete cohort packet, interface or uncompiled source scope differs")
    need(packet["Boundary_DoubleNine"]["author"] == text_pin("base_source_author") and
         packet["Boundary_DoubleNine"]["checks"] == text_pin("base_source_checks") and
         packet["Boundary_DoubleNine"]["custody"] == text_pin("base_source_custody") and
         base_author["schema"] == "p196.e8-late-terminal-double-nine-full-author-report.v1" and
         base_author["status"] == "FULL_AUTHOR_CLOSED_SOURCE_ONLY_UNCOMPILED" and
         base_author["API"] == packet["Boundary_DoubleNine"]["API"] and
         base_author["dependencies"] == packet["Boundary_DoubleNine"]["dependencies"] and
         base_author["source_corrections"] == 0 and base_author["compiled"] is False and
         base_author["kernel_credit"] == 0 and base_author["actual_source_freeze"] is None and
         base_checks["schema"] == "p196.e8-late-terminal-double-nine-author-checks.v1" and
         base_checks["status"] == "PASS_STATIC_SOURCE_ONLY_UNCOMPILED" and
         base_checks["check_count"] == len(base_checks["checks"]) == 1124 and
         base_checks["failed"] == [] and all(item["pass"] is True for item in base_checks["checks"]) and
         base_checks["kernel_execution"] is False and base_checks["python_execution"] is False and
         base_checks["old_census_reexecution"] is False and
         base_custody["schema"] == "p196.e8-late-terminal-double-nine-author-custody.v1" and
         base_custody["status"] == "FULL_CLOSED_SOURCE_ONLY_UNCOMPILED" and
         base_custody["candidate"] == base_author["candidate"] and
         base_custody["tree"] == base_author["tree"] and
         base_custody["primary_file_count"] == 53 and base_custody["primary_total_bytes"] == 4318447 and
         base_custody["identity_checks"] == 159 and base_custody["static_checks"] == 1124 and
         base_custody["canonical_checks"] == 956 and base_custody["corrections_requested"] == 0 and
         base_custody["native_admission"] is None and base_custody["kernel_credit"] == 0,
         "Boundary and DoubleNine original full author scope or custody differs")
    c12 = source_api["source_modules"][2]
    need(peer["schema"] == "p196.late-terminal-preparation01.c12-genuine-source-review.v1" and
         peer["status"] == "PASS_INDEPENDENT_SOURCE_AND_IMPLEMENTATION_REVIEW_UNCOMPILED" and
         peer["author"] == "Root" and peer["reviewer"] == "spatial_cap_search" and
         peer["source"] == c12["source"] == packet["C12"]["current"] == checks["source"] == source_custody["source"] and
         peer["API"] == packet["C12"]["API"] and
         peer["whole_interface_inverse"] == packet["C12"]["exact_interface_inverse"] ==
         text_pin("source_interface_inverse") and
         peer["checks"] == packet["C12"]["checks"] == text_pin("source_checks") and
         packet["C12"]["report"] == text_pin("source_review") and
         packet["C12"]["custody"] == text_pin("source_review_custody") and
         peer["counts"] == {
             "independent_checks": 378, "trace_steps": 91, "scalar_assignments": 52,
             "full_own_declarations": 8, "private_helpers": 6,
             "unchanged_headers": 8, "unchanged_whole_mathematical_declarations": 8,
             "public_endpoints": 1} and
         peer["finding_count"] == len(peer["findings"]) == 9 and peer["corrections_requested"] == 0 and
         peer["source_compiled"] is False and peer["new_kernel_credit"] == 0 and
         peer["old_census_replayed"] is False and peer["accepted_proof_repetition"] is False and
         checks["schema"] == "p196.late-terminal-preparation01.c12-independent-source-checks.v1" and
         checks["status"] == "PASS_SOURCE_AND_TRACE_REVIEW_UNCOMPILED" and
         checks["check_count"] == checks["passed"] == len(checks["checks"]) == 378 and
         checks["failed"] == 0 and all(item["pass"] is True for item in checks["checks"]) and
         len(checks["trace_steps"]) == 91 and checks["scalar_assignment_count"] ==
         len(checks["scalar_assignments"]) == 52 and
         all(item["pass"] is True for item in checks["scalar_assignments"]) and
         source_custody["schema"] == "p196.late-terminal-preparation01.c12-genuine-custody.v1" and
         source_custody["status"] == "FULL_CLOSED_ORDINARY_SOURCE_REVIEW_UNCOMPILED" and
         source_custody["report"] == text_pin("source_review") and
         source_custody["inverse"] == text_pin("source_interface_inverse") and
         source_custody["payload_count"] == 19 and source_custody["payload_bytes"] == 2300546 and
         source_custody["identity_checks"] == 57 and source_custody["independent_checks"] == 378 and
         source_custody["all_full_readbacks_verified"] is True and
         source_custody["corrections_requested"] == 0 and source_custody["new_kernel_credit"] == 0,
         "C12 independent full source review, arithmetic or custody differs")
    need(interface_inverse["schema"] == "p196.late-terminal-preparation01.c12-exact-interface-lineage.v1" and
         interface_inverse["status"] == "EXACT_AUDIT_INSERTION_AND_REDUNDANT_IMPORT_REMOVAL_NO_MATHEMATICAL_EDITS" and
         interface_inverse["original"]["pin"] == packet["C12"]["original_source"] and
         interface_inverse["audit_only"]["pin"] == packet["C12"]["audit_only"] and
         interface_inverse["current"]["pin"] == c12["source"] and
         interface_inverse["mathematical_declarations_unchanged"] is True and
         interface_inverse["options_unchanged"] is True and interface_inverse["gate_unchanged"] is True and
         len(interface_inverse["stages"]) == 2,
         "C12 audit/import-only lineage differs")
    need(root_source_adoption == STAGING["source_root_adoption_snapshot"] and
         specification["source_packet"] == text_pin("source_packet") and
         specification["source_api"] == text_pin("source_api") and
         specification["source_dependencies"] == text_pin("source_dependencies") and
         specification["current_source_review"] == text_pin("source_review") and
         specification["current_source_checks"] == text_pin("source_checks") and
         specification["source_review_custody"] == text_pin("source_review_custody") and
         stage["current_source_review"] == STAGING["source_review"] and
         stage["current_source_checks"] == STAGING["source_checks"] and
         stage["current_source_root_adoption"] == STAGING["source_root_adoption"],
         "Exact Root cohort source adoption or current evidence bindings differ")
    admission, parent_admission, sixth_proof, carry_proof, tail_proof, bindings = (bound(key) for key in
        ("root_admission", "parent_admission", "Sixth_root_proof",
         "Carry_root_proof", "Tail_root_proof", "input_bindings"))
    sixth_module = "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"
    carry_module = "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"
    tail_module = "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction"
    need(admission["schema"] == "p196.e8.sixth-on-carry625-actual-input-root-admission.v1" and
         admission["status"] ==
         "ACCEPTED_EXACT_ACTUAL625_INPUT_EXTENDING_ACTUAL_CARRY624_WITH_PREVIOUSLY_ACCEPTED_SIXTH03" and
         admission["actual_input"]["kind"] == "ACTUAL_SIXTH_ON_CARRY625" and
         admission["actual_input"]["pairs"] == 625 and
         admission["actual_input"]["map"]["sha256"] == ACCEPTED["modules_sha256"] and
         admission["actual_input"]["receipt"]["sha256"] == ACCEPTED["intake_receipt_sha256"] and
         admission["actual_input"]["plan"]["sha256"] == ACCEPTED["source_plan_sha256"] and
         admission["parent"]["all624_complete_records_unchanged"] is True and
         admission["parent"]["admission"] == text_pin("parent_admission") and
         admission["added"]["module"] == sixth_module and
         admission["added"]["prior_lean_admission"] == text_pin("Sixth_root_proof") and
         admission["added"]["proof_reused_without_recompilation"] is True and
         admission["added"]["new_mathematical_credit"] == 0 and
         bindings["input"] == ACCEPTED and bindings["root_admission"] == text_pin("root_admission") and
         bindings["no_input_union"] is True and bindings["accepted_Sixth"] == admission["added"] and
         bindings["current_controller"] ==
         {"git_blob": "279f66538bac846a5d49278ae81989fc8f0a1c80",
          "sha256": INPUT_VALIDATOR_SHA, "bytes": NATIVE_RESULT_INTAKE["bytes"]} and
         specification["root_admission"] == specification["historical_runtime_obligation_resolved_by"] ==
         text_pin("root_admission"),
         "Exact actual625 source/object admission differs")
    need(parent_admission["schema"] == "p196.e8-actual-carry-tail624-original-intake-root-admission.v1" and
         parent_admission["status"] == "ACCEPTED_DISTINCT_CARRY_DERIVED_TAIL624_FROM_EXACT_ORIGINAL_OUTPUT" and
         parent_admission["actual_input"]["pairs"] == 624 and
         parent_admission["actual_input"]["map"] == admission["parent"]["map"] and
         parent_admission["actual_input"]["receipt"] == admission["parent"]["receipt"] and
         parent_admission["predecessor"]["all623_complete_records_unchanged"] is True and
         parent_admission["added_module"]["module"] == carry_module and
         parent_admission["added_module"]["established_acceptance"] == text_pin("Carry_root_proof") and
         carry_proof["schema"] == "p196.e8-carry08-root-passed-prefix-admission.v1" and
         carry_proof["status"] == "ACCEPTED_EXACT_ONE_MODULE_SIX_ENDPOINT_PREFIX" and
         carry_proof["accepted_module"] == carry_module and
         carry_proof["accepted_source"] == parent_admission["added_module"]["source"] and
         carry_proof["accepted_object"] == parent_admission["added_module"]["object"] and
         tail_proof["schema"] == "e8-tail-original-passed-prefix-root-acceptance-v1" and
         tail_proof["status"] == "LEAN_VERIFIED_THREE_CONDITIONAL_TAIL_ENDPOINTS" and
         sixth_proof["status"] == "ACCEPTED_LEAN_KERNEL_VERIFIED_EXACT_ONE_MODULE_ONE_ENDPOINT" and
         sixth_proof["module"] == sixth_module and
         sixth_proof["source"] == admission["added"]["source"] and
         sixth_proof["object"] == admission["added"]["object"] and
         sixth_proof["endpoint"] == admission["added"]["endpoint"] and
         not {sixth_module, carry_module, tail_module}.intersection(TARGET_BINDINGS),
         "Accepted Sixth, Carry or Tail proof identities differ")
    need(source_dependencies["schema"] == "p196.late-terminal-three-source01.complete-dependencies.v1" and
         source_dependencies["status"] == "EXACT_ACCEPTED104_EXTERNAL_CLOSURE_WITH_THREE_PENDING_TARGETS" and
         source_dependencies["accepted_logical"]["count"] ==
         len(source_dependencies["accepted_logical"]["records"]) == 104 and
         source_dependencies["accepted_logical"]["order_kind"] == "TRUE_DFS_DEPENDENCY_BEFORE_CONSUMER" and
         source_dependencies["cohort_order"] == TARGET_ORDER and
         source_dependencies["same_cohort_edges"] == STAGING["same_cohort_imports"] and
         source_dependencies["Q13_Q18_imported"] is False and
         source_dependencies["source_compiled"] is False and source_dependencies["native_result"] is None and
         source_dependencies["actual_runtime_input"]["root_admission"] == text_pin("root_admission") and
         source_dependencies["actual_runtime_input"]["pair_count"] == 625 and
         source_dependencies["actual_runtime_input"]["all_original_105_records_unchanged"] is True and
         source_dependencies["actual_runtime_input"]["selected_historical_required105"] ==
         text_pin("complete105_binding"),
         "Exact accepted104 closure or unchanged625 context differs")
    source_texts = {}
    for name, original, api_row, packet_row in zip(TARGET_ORDER, specification["targets"],
            source_api["source_modules"], packet["sources"]):
        target = TARGET_BINDINGS[name]
        need(api_row["module"] == packet_row["module"] == original["module"] == name and
             all(original[key] == target[key] for key in ("module", "path", "sha256", "bytes",
                 "imports", "endpoints", "options", "classification", "definition_only")) and
             {key: original[key] for key in ("git_blob", "sha256", "bytes")} == api_row["source"] ==
             packet_row["source"] and original["actual_acceptance"] is False and
             target["new_mathematical_credit"] is True and
             api_row["imports"] == target["imports"] and api_row["options"] == target["options"],
             "Fixed mathematical source descriptor differs")
        source_path = regular(bundle, "source/" + name.replace(".", "/") + ".lean")
        need(sha(source_path) == target["sha256"] and source_path.stat().st_size == target["bytes"],
             "Mathematical source bytes differ")
        text = source_path.read_text(encoding="utf-8")
        source_texts[name] = text
        need(re.findall(r"^import (\S+)$", text, re.M) == target["imports"] and
             re.findall(r"^set_option .+$", text, re.M) == target["options"] and
             re.findall(r"^namespace (\S+)$", text, re.M) == [original["namespace"]],
             "Source imports, options or namespace differ")
        scoped_endpoints(text, target["endpoints"], False)
        need(not re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by)\b", text),
             "Unacceptable source token")
        need([item["endpoint"] for item in original["intended_types"]] == target["endpoints"] and
             [item["name"] for item in api_row["endpoints"]] == target["endpoints"] and
             [item["full_header"] for item in api_row["endpoints"]] ==
             [item["statement"] for item in original["intended_types"]] and
             all(text.count(item["source_header"]) == 1 for item in original["intended_types"]) and
             all(text.count(item["header"]) == text.count(item["text"]) == 1
                 for item in api_row["declarations"]),
             "Complete source declarations or public statement differ")
    need(source_texts[TARGET_ORDER[2]] == interface_inverse["current"]["full_text"],
         "Exact C12 two-change derivative differs")
    accepted_root = c["root"] / "accepted_sixth_carry625/intake"
    accepted = read_json(regular(accepted_root, "modules.json"))
    need(len(accepted) == 625 and not set(TARGET_ORDER) & set(accepted), "Accepted target repetition")
    historical = bound("complete105_binding")
    need(historical["schema"] == "p196.e8-upper-tail-ten-sixth625-complete105.v1" and
         historical["status"] == "EXACT_ORIGINAL_ACCEPTED105_PREREQUISITE_RECORDS_FROM_ADMITTED625" and
         historical["target"] == "P196.NeutralNineCap.EightBulkUpperTailTenRefinement" and
         historical["count"] == len(historical["records"]) == 105 and
         historical["original_record_count"] == 102 and
         historical["accepted_tail_count"] == historical["accepted_carry_count"] ==
         historical["accepted_sixth_count"] == 1 and
         historical["canonical_map_created"] is False and historical["input_union"] is False and
         historical["input"] == ACCEPTED and historical["all_original104_records_exact"] is True and
         historical["admission"] == text_pin("root_admission") and
         historical["compiler_imports"] == ["Lean.PrivateName", "Std"] and
         historical["accepted_sources_recompiled"] is False and historical["accepted_sources_replayed"] is False and
         historical["pending_external_source_dependencies"] == [] and historical["new_target_accepted"] is False and
         historical["native_result"] is None and historical["order_verified_dependency_before_consumer"] is True and
         historical["all105_records_equal_actual_admitted_map"] is True and
         specification["historical_complete105"] == bindings["complete105"] == text_pin("complete105_binding"),
         "Exact historical accepted105 records or preserved inventory differs")
    for name, record in historical["records"].items():
        need(name in accepted and accepted[name] == record, "Complete historical accepted record changed: " + name)
    historical_positions = {name: index for index, name in enumerate(historical["ordered_required_modules"])}
    need(len(historical_positions) == len(historical["ordered_required_modules"]) == 105 and
         set(historical_positions) == set(historical["records"]) and
         all(child in historical_positions and historical_positions[child] < historical_positions[name]
             for name in historical_positions for child in historical["records"][name]["imports"]
             if child.startswith("P196.")),
         "Historical true-DFS105 order differs")
    complete = bound("complete104_binding")
    need(complete["schema"] == "p196.late-terminal-three-source01.complete-accepted104.v1" and
         complete["status"] == "EXACT_ACCEPTED104_EXTERNAL_RECORDS_FROM_ADMITTED_SIXTH625" and
         complete["target_order"] == TARGET_ORDER and complete["count"] == len(complete["records"]) == 104 and
         complete["original_record_count"] == 102 and complete["accepted_tail_count"] == 1 and
         complete["accepted_carry_count"] == 1 and complete["accepted_sixth_logical_count"] == 0 and
         complete["input"] == ACCEPTED and complete["admission"] == text_pin("root_admission") and
         complete["historical_required105"] == text_pin("complete105_binding") and
         complete["order_kind"] == "TRUE_DFS_DEPENDENCY_BEFORE_CONSUMER" and
         complete["compiler_imports"] == ["Lean.PrivateName", "Std"] and
         complete["all104_records_equal_actual625"] is True and
         complete["all105_historical_records_retained"] is True and
         complete["canonical_map_created"] is False and complete["input_union"] is False and
         complete["accepted_sources_recompiled"] is False and complete["accepted_sources_replayed"] is False and
         complete["pending_external_source_dependencies"] == [] and
         complete["new_target_accepted"] is False and complete["native_result"] is None and
         specification["complete104"] == bindings["complete104"] == text_pin("complete104_binding"),
         "Exact current accepted104 logical closure differs")
    for name, record in complete["records"].items():
        need(name in accepted and accepted[name] == record, "Complete accepted record changed: " + name)
    ordered = complete["ordered_required_modules"]
    order_positions = {name: index for index, name in enumerate(ordered)}
    need(len(ordered) == len(order_positions) == 104 and set(ordered) == set(complete["records"]) and
         ordered == source_dependencies["accepted_logical"]["order"] and
         all(child in order_positions and order_positions[child] < order_positions[name]
             for name in ordered for child in complete["records"][name]["imports"]
             if child.startswith("P196.")),
         "Actual complete104 dependency-before-consumer order differs")
    need(complete["records"] == source_dependencies["accepted_logical"]["records"] and
         {**complete["records"], sixth_module: accepted[sixth_module]} == historical["records"] and
         accepted[sixth_module] == admission["added"]["exact_record"],
         "All104 source records or the preserved accepted Sixth supplement changed")
    for module, proof, source_key, object_key in (
            (sixth_module, sixth_proof, "source", "object"),
            (carry_module, carry_proof, "accepted_source", "accepted_object"),
            (tail_module, tail_proof, "source", "object")):
        record = accepted[module]
        need(record["source_sha256"] == proof[source_key]["sha256"] and
             record["object_sha256"] == proof[object_key]["sha256"],
             "Accepted source/object identity differs: " + module)
        pinned(accepted_root / "payload",
            {"path": record["source"], "sha256": record["source_sha256"], "bytes": proof[source_key]["bytes"]})
        pinned(accepted_root / "payload",
            {"path": record["object"], "sha256": record["object_sha256"], "bytes": proof[object_key]["bytes"]})
    supplier_texts, supplier_keys, source_pool = {}, {}, dict(source_texts)
    for item in source_api["accepted_provider_files"]:
        record = accepted[item["module"]]
        need(record["source_sha256"] == item["source"]["sha256"], "Accepted API source differs")
        path = pinned(accepted_root / "payload",
            {"path": record["source"], "sha256": record["source_sha256"], "bytes": item["source"]["bytes"]})
        supplier_texts[item["module"]] = path.read_text(encoding="utf-8")
        supplier_keys[item["key"]] = item["module"]
        source_pool[item["module"]] = supplier_texts[item["module"]]
    need(len(supplier_texts) == 14 and len(supplier_keys) == 14 and
         all(supplier_texts[item["module"]].count(item["text"]) == 1 and
             supplier_texts[item["module"]].count(item["header"]) == 1
             for item in source_api["direct_supplier_regions"]) and
         all(supplier_texts[carry_module].count(item["statement"]) == 1
             for item in carry_proof["public_statements"]),
         "Complete accepted supplier bodies or Carry interface differs")
    for binding, target in zip(source_api["inherited_macro_bindings"], source_api["macro_targets"]):
        region = binding["region"] if "region" in binding else binding
        supplied = target["target_region"]
        need(binding["alias"] == region["name"] == target["alias"] and
             source_pool[region["module"]].count(region["text"]) == 1 and
             source_pool[region["module"]].count(region["header"]) == 1 and
             supplied["module"] == target["target_module"] and
             supplied["qualified_name"] == target["target_name"] and supplied["private"] is True and
             supplier_texts[supplied["module"]].count(supplied["text"]) == 1 and
             supplier_texts[supplied["module"]].count(supplied["header"]) == 1 and
             re.findall(r"\x60([A-Za-z0-9_.]+)", region["text"]) ==
             [target["target_module"], target["target_name"]],
             "Complete inherited macro and accepted private declaration differ")
    seen = set()
    def visit(name):
        if name in seen:
            return
        need(name in accepted, "Dependency missing from actual Sixth-on-Carry625")
        seen.add(name)
        for child in accepted[name]["imports"]:
            if child.startswith("P196."):
                visit(child)
    per_source = {}
    positions = {name: index for index, name in enumerate(TARGET_ORDER)}
    observed_edges = []
    for name in TARGET_ORDER:
        local_seen = set()
        local_pending = set()
        def local_visit(child):
            if child in TARGET_BINDINGS:
                need(positions[child] < positions[name],
                     "Same-cohort imports require an earlier pending target")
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
        for child in local_seen:
            visit(child)
        need(local_pending == set(next(item for item in specification["targets"] if item["module"] == name)["pending_same_cohort"]),
             "Exact pending same-cohort suppliers differ")
        descriptor = next(item for item in specification["targets"] if item["module"] == name)
        need(sorted(local_seen) == descriptor["required_project_dependency_names"] and
             len(local_seen) == descriptor["required_project_dependency_count"],
             "Per-source project dependency closure differs")
        per_source[name] = len(local_seen)
    need(observed_edges == STAGING["same_cohort_imports"] and
         STAGING["same_batch_predecessors_require_successful_strict_gates"] is True and
         per_source == STAGING["per_source_project_dependency_counts"] and
         sorted(seen) == STAGING["required_project_dependency_names"] and
         set(complete["records"]) == seen and len(seen) == 104,
         "Exact accepted104 closure and the two pending same-cohort edges differ")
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

