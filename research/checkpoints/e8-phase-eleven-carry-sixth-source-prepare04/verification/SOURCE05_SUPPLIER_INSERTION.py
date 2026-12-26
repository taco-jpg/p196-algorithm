    cellwise = STAGING["source_cellwise_arithmetic"]
    cell_current = specification["targets"][0]
    cell_subject = {key: cell_current[key] for key in ("git_blob", "sha256", "bytes")}
    need(specification["source_cellwise_arithmetic"] ==
         stage["source_cellwise_arithmetic"] == cellwise and
         stage["cellwise_arithmetic_source_peer"] == cellwise["review_pin"] and
         cellwise["module"] == TARGET_ORDER[0] and cellwise["source"] == cell_subject and
         cellwise["previous_source"] == scoped_subject and
         cellwise["exact_source_regions"] == 13 and cellwise["old_declaration_types"] == 56 and
         cellwise["public_endpoints"] == 3 and cellwise["unchanged_whole_declarations"] == 44 and
         cellwise["new_private_nat_helpers"] == 19 and cellwise["changed_private_bodies"] == 12 and
         cellwise["public_proofs_changed"] == 0 and cellwise["measured_performance"] is None and
         cell_current["intended_types"] == scoped_current["intended_types"] and
         cell_current["imports"] == scoped_current["imports"] and
         cell_current["options"] == scoped_current["options"] and
         cell_current["source_packet"] == cellwise["packet_pin"],
         "The source05 cellwise-arithmetic binding or unchanged provider API differs")
    pinned(bundle, {"path": cellwise["previous_path"],
                   **{key: cellwise["previous_source"][key] for key in ("sha256", "bytes")}})
    cell_documents = {}
    for kind in ("packet", "contract", "inverse", "api", "dependencies", "dependency_inverse",
                 "review", "failure", "assessment"):
        cell_documents[kind] = read_json(pinned(bundle, {"path": cellwise[kind + "_path"],
            **{key: cellwise[kind + "_pin"][key] for key in ("sha256", "bytes")}}))
    cell_packet = cell_documents["packet"]
    cell_contract = cell_documents["contract"]
    cell_inverse = cell_documents["inverse"]
    cell_api = cell_documents["api"]
    cell_dependency = cell_documents["dependencies"]
    cell_dependency_inverse = cell_documents["dependency_inverse"]
    cell_review = cell_documents["review"]
    need(cell_packet["schema"] == "e8-phase-eleven-tail-source05-cellwise-arithmetic-source-packet-v1" and
         cell_packet["status"] == "SOURCE_ONLY_UNCOMPILED_NO_NATIVE_ACCEPTANCE" and
         cell_contract["schema"] == "e8-phase-eleven-tail-source05-cellwise-arithmetic-contract-v1" and
         cell_contract["status"] == "UNCOMPILED_SOURCE_ONLY" and
         {key: cell_packet["source"][key] for key in ("git_blob", "sha256", "bytes")} ==
         cell_contract["source"] == cell_inverse["after"] == cell_api["source"] ==
         cell_dependency["source"] == cell_subject and
         cell_packet["source_files"] == [{**cell_packet["source"], "endpoint_count": 3}] and
         cell_packet["history_source"] == cell_contract["old_source"] ==
         cell_inverse["before"] == cell_api["history_source"] == scoped_subject and
         cell_packet["history_source_packet"] == scoping["packet_pin"] and
         cell_packet["reused_source04_peer"] == cell_api["reused_independent_source_peer"] ==
         scoping["review_pin"] and
         all(cell_packet[key] == cellwise[kind + "_pin"] for key, kind in
             (("contract", "contract"), ("source_inverse", "inverse"), ("api", "api"),
              ("dependencies", "dependencies"), ("dependency_inverse", "dependency_inverse"),
              ("failure_provenance", "failure"), ("arithmetic_assessment", "assessment"))),
         "The source05 current/history source and exact document identities differ")
    need(cell_inverse["schema"] == "e8-phase-eleven-tail-source05-exact-source-inverse-v1" and
         len(cell_inverse["groups"]) == 13 and
         cell_inverse["forward_result"] == cell_subject and
         cell_inverse["inverse_result"] == scoped_subject and
         cell_inverse["all_other_source_bytes_identical"] is True and
         [item["kind"] for item in cell_inverse["groups"]] ==
         ["insert_private_nat_helpers"] + ["replace_private_proof_body"] * 12 and
         cell_api["schema"] == "e8-phase-eleven-tail-source05-cellwise-arithmetic-api-v1" and
         cell_api["status"] == "SOURCE_ONLY_UNCOMPILED" and
         len(cell_api["unchanged_declaration_types"]) == 56 and
         len(cell_api["unchanged_whole_declarations"]) == 44 and
         len(cell_api["new_private_nat_helpers"]) == 19 and
         len(cell_api["changed_private_proof_bodies"]) == 12 and
         cell_api["unchanged_imports"] == ["import " + name for name in cell_current["imports"]] and
         cell_api["inherited_exact_api"] == scoping["api_pin"] and
         cell_api["public_proof_suffix"]["byte_exact"] is True and
         cell_api["no_new_project_import"] is True and cell_api["native_performance_verified"] is False,
         "The thirteen-region source05 repair or preserved types and imports differ")
    cell_repair = cell_packet["source_repair"]
    need(cell_repair == {"exact_regions": 13, "private_proof_bodies_replaced": 12,
             "new_nat_only_helpers": 19, "all_existing_declaration_types_preserved": 56,
             "whole_declarations_unchanged": 44, "all_public_proofs_unchanged": 3,
             "original_scalar_helper_bodies_unchanged": 18,
             "existing_scoped_arithmetic_helpers_unchanged": 17,
             "common_list_and_terminal_helpers_unchanged": 3,
             "source_omega_before": 56, "source_omega_after": 56,
             "rewritten_body_omega_calls": 0, "new_omega_max_Nat_variables": 4,
             "new_omega_max_proof_premises": 4, "new_omega_max_quotient_remainder_terms": 2,
             "OOM_declaration_location": None, "OOM_cause_identified": False,
             "native_performance_verified": False} and
         cell_packet["scope"] == {"modules": 1, "endpoints": 3, "additional_public_statements": 0,
             "all_original_mathematical_premises_unchanged": True,
             "complete_original_records": 102, "accepted_input_pairs": 622, "new_pending_imports": 0,
             "source_preparation_authored": False, "Carry_modified": False, "Sixth_modified": False},
         "Source05 repair scope or unmeasured OOM boundary differs")
    cell_headers = {value["endpoint"].rsplit(".", 1)[-1]: value["source_header"][:-2]
                    for value in cell_current["intended_types"]}
    need(all(value["source_header"].endswith(":=") for value in cell_current["intended_types"]) and
         len(cell_contract["endpoints"]) == 3 and
         cell_api["public_endpoints"] == cell_contract["endpoints"] and
         {value["name"]: value["type"] for value in cell_contract["endpoints"]} == cell_headers and
         cell_contract["scope"] == {"modules": 1, "endpoints": 3, "new_public_types": 0,
             "existing_private_or_public_types_preserved": 56, "existing_whole_declarations_preserved": 44,
             "new_private_nat_helpers": 19, "changed_private_bodies": 12, "public_proofs_changed": 0} and
         cell_contract["source_options_changed"] is False and
         cell_contract["native_resource_changes"] == cell_contract["trusted_checker_changes"] == 0 and
         cell_contract["preserved_downstream_sources"] ==
         [{"module": value["module"], "source_git_blob": value["git_blob"], "modified": False}
          for value in specification["targets"][1:]] and
         all(type(value) is int and value == 0 for value in cell_packet["actions"].values()) and
         all(type(value) is int and value == 0 for value in cell_contract["actions"].values()) and
         all(value is None for value in cell_packet["future"].values()) and
         all(value is None for value in cell_contract["future"].values()),
         "Source05 public statements, unchanged consumers or uncompiled boundaries differ")
    need(cell_dependency["schema"] == "e8-phase-eleven-tail-source05-original-dependency-closure-v1" and
         cell_dependency["status"] == "EXACT_ORIGINAL622_RECORDS_CELLWISE_ARITHMETIC_SOURCE_ONLY_UNCOMPILED" and
         cell_dependency["required_project_count"] == 102 and
         cell_dependency["complete_original_records"] == scoped_dependency["complete_original_records"] and
         cell_dependency["required_project_names"] == scoped_dependency["required_project_names"] and
         cell_dependency["direct_imports"] == cell_current["imports"] and
         cell_dependency["actual_input"] == scoped_dependency["actual_input"] and
         cell_dependency["pending_external_imports"] == cell_dependency["same_cohort_imports"] == [] and
         cell_dependency["new_source_in_accepted_map"] is False and
         cell_dependency["future_source_freeze"] is None and cell_dependency["future_native_result"] is None and
         all(cell_dependency.get(key) == scoped_dependency.get(key)
             for key in set(cell_dependency) | set(scoped_dependency)
             if key not in {"schema", "status", "source"}),
         "Source05 must preserve all102 complete accepted records and the pending-provider boundary")
    need(cell_dependency_inverse["schema"] == "e8-phase-eleven-tail-source05-dependency-exact-inverse-v1" and
         cell_dependency_inverse["baseline"] == scoping["dependencies_pin"] and
         cell_dependency_inverse["after"] == cellwise["dependencies_pin"] and
         cell_dependency_inverse["records"] == 102 and
         cell_dependency_inverse["all_complete_original_records_unchanged"] is True and
         cell_dependency_inverse["groups"] ==
         [{"path": [key], "before": scoped_dependency[key], "after": cell_dependency[key]}
          for key in ("schema", "status", "source")],
         "Source05 dependency descriptor may change only its three exact identity roots")
    need(cell_review["schema"] == cellwise["review_schema"] ==
         "e8-phase-eleven-tail-source05-independent-source-review-v1" and
         cell_review["status"] == cellwise["review_status"] ==
         "PASS_SOURCE_MATHEMATICS_API_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED" and
         cell_review["candidate"] == cellwise["review_candidate"] and
         cell_review["candidate"]["tree"] == cellwise["review_tree"] and
         cell_review["candidate"]["parent"] == cellwise["review_parent"] and
         cell_review["module"] == TARGET_ORDER[0] and cell_review["source"] == cell_subject and
         cell_review["source_packet"] == cellwise["packet_pin"] and
         cell_review["source_history"]["source"] == scoped_subject and
         cell_review["source_history"]["genuine_reused_peer"] == scoping["review_pin"] and
         cell_review["checks"] == cellwise["review_checks"] and
         cell_review["checks"]["count"] == 439 and cell_review["checks"]["all_pass"] is True and
         cell_review["exact_derivation"] == cellwise["review_derivation"] and
         cell_review["exact_derivation"]["inverse"] == cellwise["inverse_pin"] and
         cell_review["exact_derivation"]["whole_forward_and_inverse_exact"] is True and
         cell_review["public_endpoints"] == cell_review["public_types"] == cell_contract["endpoints"] and
         cell_review["blockers"] == cell_review["source_changes_requested"] == [],
         "The genuine source05 root source peer or its exact subject differs")
    need(cell_review["dependency_scope"] == cellwise["review_dependency_scope"] and
         cell_review["dependency_scope"]["complete_original_records"] == 102 and
         cell_review["dependency_scope"]["direct_imports"] == cell_current["imports"] and
         cell_review["dependency_scope"]["dependencies"] == cellwise["dependencies_pin"] and
         cell_review["dependency_scope"]["accepted_input"]["pairs"] == 622 and
         cell_review["dependency_scope"]["accepted_input"]["map"]["sha256"] == ACCEPTED["modules_sha256"] and
         cell_review["dependency_scope"]["pending_external_imports"] ==
         cell_review["dependency_scope"]["same_cohort_imports"] == [] and
         cell_review["dependency_scope"]["new_input_union"] is False and
         cell_review["arithmetic_scope"] == cellwise["review_arithmetic_scope"] and
         cell_review["arithmetic_scope"]["memory_use_measured"] is False and
         cell_review["arithmetic_scope"]["native_performance_verified"] is False and
         cell_review["resource_limits"] == cellwise["review_resource_limits"] == cell_packet["resources"] and
         all(cell_review["resource_limits"][key] == ORIGINAL_NATIVE_LIMITS[key] for key in
             ("cpu_affinity_count", "address_space_bytes", "proof_action_cpu_seconds", "proof_action_wall_seconds")) and
         cell_review["imports_options_and_trusted_checkers_unchanged"] is True and
         cell_review["source_prohibited_constructs_absent"] is True and
         all(type(cell_review[key]) is int and cell_review[key] == 0 for key in
             ("compiler_invocations", "original_acquisitions", "mathematical_acceptance")) and
         all(value is None for value in cell_review["future"].values()),
         "Source05 review must retain the exact input, resource caps and uncompiled boundary")
    cell_compatibility = STAGING["source_cellwise_compatibility"]
    need(specification["source_cellwise_compatibility"] ==
         stage["source_cellwise_compatibility"] == cell_compatibility and
         cell_compatibility["schema"] == "e8-phase-eleven-source05-same-cohort-interface-binding-v1" and
         cell_compatibility["previous_provider"] == scoped_subject and
         cell_compatibility["current_provider"] == cell_subject and
         cell_compatibility["current_source_review"] == cellwise["review_pin"] and
         cell_compatibility["preserved_provider_public_types"] == cell_current["intended_types"] and
         cell_compatibility["unchanged_consumers"] == compatibility["unchanged_consumers"] and
         cell_compatibility["historical_dependency_descriptors_preserved"] is True and
         cell_compatibility["actual_same_cohort_imports"] == STAGING["same_cohort_imports"] and
         cell_compatibility["current_provider_object"] is None and
         cell_compatibility["current_provider_acceptance"] is None and
         cell_compatibility["actual_combined_input"] is None,
         "The cellwise provider revision must preserve the exact pending consumer interfaces")
