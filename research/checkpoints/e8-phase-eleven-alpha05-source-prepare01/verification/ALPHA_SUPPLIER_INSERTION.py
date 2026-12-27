    alpha = STAGING["source_strict_alpha_repair"]
    alpha_current = specification["targets"][0]
    alpha_subject = {key: alpha_current[key] for key in ("git_blob", "sha256", "bytes")}
    need(specification["source_strict_alpha_repair"] ==
         stage["source_strict_alpha_repair"] == alpha and
         stage["strict_alpha_source_peer"] == alpha["review_pin"] and
         alpha["schema"] == "e8-phase-eleven-strict-alpha05-preparation-supplier-v1" and
         alpha["module"] == TARGET_ORDER[0] and alpha["source"] == alpha_subject and
         alpha["previous_source"] == cell_subject and
         alpha_current["source_packet"] == alpha["packet_pin"] and
         alpha_current["intended_types"] == cell_current["intended_types"] and
         alpha_current["imports"] == cell_current["imports"] and
         alpha_current["options"] == cell_current["options"],
         "The current alpha05 provider or its unchanged public interface differs")
    pinned(bundle, {"path": alpha["previous_path"],
                   **{key: alpha["previous_source"][key] for key in ("sha256", "bytes")}})
    pinned(bundle, {"path": alpha["diagnostic_path"],
                   **{key: alpha["diagnostic_pin"][key] for key in ("sha256", "bytes")}})
    alpha_documents = {}
    for kind in ("packet", "contract", "inverse", "api", "dependencies", "dependency_inverse",
                 "diagnostic_mapping", "failure", "review", "review_checks"):
        alpha_documents[kind] = read_json(pinned(bundle, {"path": alpha[kind + "_path"],
            **{key: alpha[kind + "_pin"][key] for key in ("sha256", "bytes")}}))
    alpha_packet = alpha_documents["packet"]
    alpha_contract = alpha_documents["contract"]
    alpha_inverse = alpha_documents["inverse"]
    alpha_api = alpha_documents["api"]
    alpha_dependency = alpha_documents["dependencies"]
    alpha_dependency_inverse = alpha_documents["dependency_inverse"]
    alpha_mapping = alpha_documents["diagnostic_mapping"]
    alpha_review = alpha_documents["review"]
    alpha_checks = alpha_documents["review_checks"]
    need(alpha_packet["schema"] == "e8-phase-eleven-tail-strict-alpha-repair05-source-packet-v1" and
         alpha_packet["status"] == "SOURCE_ONLY_STRICT_LINTER_ALPHA_REPAIR_UNCOMPILED" and
         alpha_packet["source"] == alpha_contract["source"] == alpha_inverse["revised"] ==
         alpha_api["source"] == alpha_dependency["source"] == alpha_subject and
         alpha_packet["original_source"] == alpha_contract["previous_source"] ==
         alpha_inverse["original"] == alpha_api["original_source"] == cell_subject and
         alpha_packet["original_source_packet"] == cellwise["packet_pin"] and
         alpha_packet["original_mathematical_peer"] == cellwise["review_pin"] and
         alpha_packet["original_strict_diagnostic"] == alpha["diagnostic_pin"] and
         alpha_packet["repair"] == alpha["repair"] and
         len(alpha_packet["source_files"]) == 1 and
         {key: alpha_packet["source_files"][0][key] for key in ("git_blob", "sha256", "bytes")} ==
         alpha_subject and alpha_packet["source_files"][0]["module"] == TARGET_ORDER[0] and
         alpha_packet["source_files"][0]["canonical_path"] == alpha_current["path"] and
         alpha_packet["source_files"][0]["direct_imports"] == alpha_current["imports"] and
         alpha_packet["source_files"][0]["endpoints"] == alpha_current["endpoints"] and
         all(alpha_packet[key] == alpha[kind + "_pin"] for key, kind in
             (("contract", "contract"), ("exact_source_inverse", "inverse"), ("api", "api"),
              ("dependencies", "dependencies"), ("dependency_inverse", "dependency_inverse"),
              ("diagnostic_mapping", "diagnostic_mapping"), ("failure_context", "failure"))),
         "The exact alpha05 source, predecessor or document identities differ")
    need(alpha_inverse["schema"] == "e8-phase-eleven-tail-strict-alpha-repair05-exact-source-inverse-v1" and
         alpha_inverse["region_count"] == len(alpha_inverse["regions"]) == 42 and
         alpha_inverse["whole_forward_exact"] is True and alpha_inverse["whole_inverse_exact"] is True and
         alpha_inverse["total_bytes_added"] == 42 and alpha_inverse["lines_added"] == 0 and
         all(item["new_text"] == "_" + item["old_text"] and
             item["unique_old_identifier_occurrence"] is True and item["fresh_new_identifier"] is True
             for item in alpha_inverse["regions"]) and
         alpha_contract["schema"] == "e8-phase-eleven-tail-strict-alpha-repair05-source-contract-v1" and
         alpha_contract["exact_source_edits"] == 42 and alpha_contract["changed_private_headers"] == 26 and
         alpha_contract["new_declarations"] == alpha_contract["removed_declarations"] == 0 and
         alpha_contract["all75_declaration_types_alpha_identical"] is True and
         alpha_contract["all75_proof_or_definition_bodies_byte_exact"] is True and
         alpha_contract["all3_public_declarations_byte_exact"] is True and
         alpha_contract["imports_options_prints_unchanged"] is True and
         alpha_contract["capture_avoiding"] is True and alpha_contract["renamed_named_argument_calls"] == 0 and
         alpha_contract["changes_to_limits"] == alpha_contract["new_accepted_results"] == 0,
         "The alpha repair must add exactly42 capture-avoiding underscores and change no proof")
    need(alpha_api["schema"] == "e8-phase-eleven-tail-strict-alpha-repair05-complete-declaration-api-v1" and
         alpha_api["declaration_count"] == len(alpha_api["declarations"]) == 75 and
         alpha_api["changed_private_headers"] == 26 and alpha_api["byte_identical_bodies"] == 75 and
         alpha_api["complete_unchanged_declarations"] == 49 and alpha_api["macro_count"] == 11 and
         all(item["alpha_equivalent"] is True and item["proof_body_byte_exact"] is True and
             item["all_renames_in_header"] is True for item in alpha_api["declarations"]) and
         alpha_api["direct_imports"] == alpha_current["imports"] and
         alpha_api["options"] == alpha_current["options"] and
         alpha_api["public_types"] ==
         [{"endpoint": item["endpoint"], "type": item["source_header"], "byte_exact": True}
          for item in alpha_current["intended_types"]] and
         alpha_api["named_argument_scan"] == {"candidate_named_argument_forms": 0,
              "old_named_argument_forms": 0, "affected_private_call_sites": 26,
              "all_positional_calls_unchanged": True} and
         alpha_api["no_removed_premises"] is True and alpha_api["no_algorithm_change"] is True and
         alpha_api["no_option_change"] is True and alpha_api["no_new_axioms_or_admissions"] is True and
         alpha_mapping["schema"] == "e8-phase-eleven-tail-strict-alpha-repair05-diagnostic-mapping-v1" and
         alpha_mapping["original_source"] == cell_subject and alpha_mapping["new_source"] == alpha_subject and
         alpha_mapping["original_strict_log"] == alpha["diagnostic_pin"] and
         alpha_mapping["error_count"] == len(alpha_mapping["entries"]) == 42 and
         alpha_mapping["other_error_kinds"] == [] and alpha_mapping["new_mathematical_acceptance"] == 0,
         "The alpha05 complete type/body/callsite API or exact diagnostic mapping differs")
    need(alpha_dependency["schema"] == "e8-phase-eleven-tail-strict-alpha-repair05-dependencies-v1" and
         alpha_dependency["status"] == "SOURCE_ONLY_ALPHA_REPAIR_ORIGINAL622_RECORDS_UNCHANGED_UNCOMPILED" and
         alpha_dependency["required_project_count"] == 102 and
         all(alpha_dependency.get(key) == cell_dependency.get(key)
             for key in set(alpha_dependency) | set(cell_dependency)
             if key not in {"schema", "status", "source"}) and
         alpha_dependency_inverse["schema"] ==
         "e8-phase-eleven-tail-strict-alpha-repair05-dependency-metadata-inverse-v1" and
         alpha_dependency_inverse["original"] == cellwise["dependencies_pin"] and
         alpha_dependency_inverse["revised"] == alpha["dependencies_pin"] and
         alpha_dependency_inverse["changed_fields"] == ["schema", "status", "source"] and
         alpha_dependency_inverse["old_values"] ==
         {key: cell_dependency[key] for key in ("schema", "status", "source")} and
         alpha_dependency_inverse["new_values"] ==
         {key: alpha_dependency[key] for key in ("schema", "status", "source")} and
         alpha_dependency_inverse["all_other_fields_exact"] is True and
         alpha_dependency_inverse["all102_complete_original_records_exact"] is True,
         "Alpha05 must preserve every complete original622 dependency record")
    need(alpha_review["schema"] == alpha["review_schema"] ==
         "e8-phase-eleven-tail-strict-alpha-repair05-independent-source-review-v1" and
         alpha_review["status"] == alpha["review_status"] ==
         "PASS_SOURCE_API_ALPHA_REPAIR_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED" and
         alpha_review["subject"] == alpha["review_subject"] and
         alpha_review["subject"]["candidate"] == alpha["source_candidate"] and
         alpha_review["subject"]["tree"] == alpha["source_tree"] and
         alpha_review["subject"]["source_packet"] == alpha["packet_pin"] and
         alpha_review["source"] == alpha_subject and alpha_review["source_packet"] == alpha["packet_pin"] and
         alpha_review["original_source"] == cell_subject and
         alpha_review["reused_mathematical_source_peer"] == cellwise["review_pin"] and
         alpha_review["checks"] == alpha["review_checks"] and
         {key: alpha_review["checks"][key] for key in ("git_blob", "sha256", "bytes")} ==
         alpha["review_checks_pin"] and alpha_review["checks"]["all_pass"] is True and
         alpha_review["check_count"] == alpha_review["checks"]["count"] == alpha["review_check_count"] == 1756 and
         alpha_review["exact_alpha_repair"] == alpha["review_exact_repair"] and
         alpha_review["exact_alpha_repair"]["inverse"] == alpha["inverse_pin"] and
         alpha_review["public_types"] ==
         [{"name": item["endpoint"].rsplit(".", 1)[-1], "type": item["source_header"]}
          for item in alpha_current["intended_types"]] and
         alpha_review["dependencies"] == alpha["review_dependency_scope"] and
         alpha_review["dependencies"]["descriptor"] == alpha["dependencies_pin"] and
         alpha_review["dependencies"]["records_checked"] == 102 and
         alpha_review["dependencies"]["computed_transitive_closure"] == 102 and
         alpha_review["dependencies"]["accepted_input"]["pairs"] == 622 and
         alpha_review["dependencies"]["accepted_input"]["map"]["sha256"] == ACCEPTED["modules_sha256"] and
         alpha_review["blockers"] == alpha_review["source_changes_requested"] == [],
         "The genuine alpha05 independent peer or its exact source/API subject differs")
    need(alpha_checks["schema"] == "e8-phase-eleven-tail-strict-alpha-repair05-independent-checks-v1" and
         alpha_checks["source"] == alpha_subject and alpha_checks["source_packet"] == alpha["packet_pin"] and
         alpha_checks["check_count"] == len(alpha_checks["checks"]) == 1756 and
         all(item["pass"] is True for item in alpha_checks["checks"]) and
         alpha_checks["compiler_invocations"] == alpha_checks["accepted_results"] == 0 and
         alpha_review["unchanged_cohort"] == alpha_packet["unchanged_cohort_modules"] ==
         [{"module": item["module"], "source": {key: item[key] for key in ("git_blob", "sha256", "bytes")},
           "endpoints": len(item["endpoints"])} for item in specification["targets"][1:]] and
         alpha_review["resources"] == alpha_packet["resources"] == alpha_contract["resources"] == alpha["resources"] and
         all(alpha["resources"][key] == ORIGINAL_NATIVE_LIMITS[key] for key in
             ("cpu_affinity_count", "address_space_bytes", "proof_action_cpu_seconds", "proof_action_wall_seconds")) and
         all(type(value) is int and value == 0 for value in alpha_review["actions"].values()) and
         alpha_review["future"]["mathematical_acceptance"] == 0 and
         all(value is None for key, value in alpha_review["future"].items() if key != "mathematical_acceptance") and
         all(value is None for value in alpha_packet["future"].values()),
         "Alpha05 must retain unchanged consumers/resources and an uncompiled review boundary")
    alpha_compatibility = STAGING["source_alpha_compatibility"]
    need(specification["source_alpha_compatibility"] ==
         stage["source_alpha_compatibility"] == alpha_compatibility and
         alpha_compatibility["schema"] == "e8-phase-eleven-alpha05-same-cohort-interface-binding-v1" and
         alpha_compatibility["previous_provider"] == cell_subject and
         alpha_compatibility["current_provider"] == alpha_subject and
         alpha_compatibility["current_source_review"] == alpha["review_pin"] and
         alpha_compatibility["preserved_provider_public_types"] == alpha_current["intended_types"] and
         alpha_compatibility["unchanged_consumers"] == cell_compatibility["unchanged_consumers"] and
         alpha_compatibility["historical_dependency_descriptors_preserved"] is True and
         alpha_compatibility["actual_same_cohort_imports"] == STAGING["same_cohort_imports"] and
         alpha_compatibility["current_provider_object"] is None and
         alpha_compatibility["current_provider_acceptance"] is None and
         alpha_compatibility["actual_combined_input"] is None,
         "The alpha05 provider must preserve the exact pending consumer interfaces")
