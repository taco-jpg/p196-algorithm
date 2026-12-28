    need(set(packet["source"]) == {"git_blob", "sha256", "bytes"} and
         packet["source_path"] == TARGET_BINDINGS[TARGET_ORDER[0]]["path"] and
         packet["source"] ==
         {key: specification["targets"][0][key] for key in ("git_blob", "sha256", "bytes")} and
         packet["schema"] == "p196.e8-fifth-predecessor-repair03-source-packet.v1" and
         packet["status"] == "AUTHOR_SOURCE_API_STATIC_CLOSED_UNCOMPILED" and
         packet["scope"]["source_modules"] == 1 and packet["scope"]["public_endpoints"] == 2 and
         packet["scope"]["own_declarations"] == 8 and packet["scope"]["private_helpers"] == 6 and
         packet["scope"]["unchanged_headers"] == 8 and packet["scope"]["unchanged_public_types"] == 2 and
         packet["scope"]["source_change_regions"] == 1 and
         packet["scope"]["complete_accepted_records"] == 104 and
         packet["scope"]["original_records"] == 102 and
         packet["scope"]["accepted_tail_records"] == packet["scope"]["accepted_carry_records"] == 1 and
         packet["scope"]["full_input_records"] == 624 and
         packet["scope"]["accepted_supplier_source_files"] == 13 and
         packet["scope"]["complete_supplier_spans"] == 53 and packet["scope"]["input_union"] is False and
         packet["scope"]["separate_accepted_sixth_context_imported"] is False and
         packet["native"]["compiled"] is False and packet["native"]["accepted"] is False and
         packet["native"]["new_accepted_modules"] == packet["native"]["new_accepted_endpoints"] == 0 and
         all(packet["native"][key] is None for key in
             ("source_freeze", "source_bundle", "source_preparation", "native_result")),
         "Exact corrected Fifth source packet differs")
    need(peer["schema"] == "p196.e8-fifth-predecessor-repair03-genuine-source-review.v1" and
         peer["status"] == "PASS_GENUINE_SOURCE_REPAIR_REVIEW_UNCOMPILED" and
         peer["reviewer"] == "/root/frontier_audit" and peer["source"] == packet["source"] and
         peer["failed_source"] == packet["failed_source"] and
         peer["source_packet"] == specification["source_packet"] == text_pin("source_packet") and
         peer["source_api"] == specification["source_api"] == text_pin("source_api") and
         peer["source_inverse"] == specification["source_inverse"] == text_pin("source_inverse") and
         peer["dependencies"] == packet["dependencies"] and peer["root_delta"] == packet["root_delta"] and
         peer["metadata_inverses"] == packet["metadata_inverses"] and
         peer["exact_strict_log"] == packet["exact_strict_log"] == inverse["exact_strict_log"] and
         peer["saved_original_raw"] == packet["saved_original_raw"] == inverse["failed_original_raw"] and
         peer["public_types"] == source_api["public_types"] == packet["public_types"] and
         peer["source_corrections"] == peer["metadata_corrections"] == peer["blockers"] == [] and
         peer["own_declarations"] == peer["unchanged_headers"] == 8 and
         peer["public_endpoints"] == 2 and peer["accepted_dependencies"] == 104 and
         peer["pending_providers"] == peer["new_accepted_modules"] == peer["new_accepted_endpoints"] == 0 and
         peer["compiled"] is False and peer["new_native_acceptance"] is None and
         peer["fresh_source_binding"]["parent"] == packet["parent"] and
         peer["fresh_source_binding"]["path"] == TARGET_BINDINGS[TARGET_ORDER[0]]["path"] and
         all(type(peer["actions"][key]) is int and peer["actions"][key] == 0 for key in
             ("original_requests", "opaque_body_reads", "local_remote_gets", "compiler_invocations",
              "accepted_proof_replays", "ref_writes", "runtime_actions")),
         "Genuine Fifth source03 repair review differs")
    need(checks["schema"] == "p196.fifth-source03-genuine-checks.v1" and
         checks["status"] == "PASS_SOURCE_REVIEW_ONLY_UNCOMPILED" and
         checks["check_count"] == len(checks["checks"]) == peer["check_count"] == 509 and
         all(item["result"] == "PASS" for item in checks["checks"]) and checks["failed"] == [] and
         peer["failed_checks"] == 0 and
         peer["checks"] == specification["current_source_checks"] == text_pin("source_checks") and
         specification["current_source_review"] == text_pin("source_review") and
         stage["current_source_review"] == STAGING["source_review"] and
         stage["current_source_checks"] == STAGING["source_checks"],
         "Complete genuine source03 checks differ")
    custody = bound("source_custody")
    need(custody["schema"] == "p196.fifth-source03-genuine-full-custody.v1" and
         custody["status"] == "CLOSED_GENUINE_SOURCE_REPAIR_REVIEW_UNCOMPILED" and
         custody["source"] == packet["source"] and
         custody["source_packet"] == text_pin("source_packet") and
         custody["source_api"] == text_pin("source_api") and
         custody["dependencies"] == packet["dependencies"] and
         custody["review"] == text_pin("source_review") and
         custody["checks"] == text_pin("source_checks") and
         custody["check_count"] == peer["check_count"] == 509 and
         custody["author_reproduction_count"] == 263 and custody["findings"] == 12 and
         custody["full_payload_count"] == 13 and custody["total_bytes"] == 754322 and
         custody["fixed_parent"] == packet["parent"] and
         custody["published_source_path"] == TARGET_BINDINGS[TARGET_ORDER[0]]["path"] and
         custody["source_changes_requested"] == custody["metadata_changes_requested"] ==
         custody["blockers"] == [] and custody["compiled"] is False and custody["native_result"] is None and
         all(type(custody[key]) is int and custody[key] == 0 for key in
             ("original_requests", "opaque_body_reads", "local_remote_gets",
              "compiler_invocations", "ref_writes", "runtime_actions")),
         "Complete genuine source03 custody differs")
    need(inverse["schema"] == "p196.e8-fifth-predecessor-repair03-exact-source-inverse.v1" and
         inverse["status"] == "EXACT_SOURCE_ONLY_UNCOMPILED" and
         inverse["current_source"] == packet["source"] and
         inverse["failed_source"] == packet["failed_source"] and
         inverse["group_count"] == len(inverse["groups"]) == 1 and
         inverse["forward_exact"] is True and inverse["reverse_exact"] is True and
         inverse["public_statements_changed"] is False and
         inverse["imports_options_prints_changed"] is False and
         inverse["accepted_supplier_sources_changed"] is False and inverse["compiled"] is False and
         specification["source_packet"] == text_pin("source_packet") and
         specification["source_api"] == text_pin("source_api") and
         specification["source_inverse"] == text_pin("source_inverse") and
         source_api["schema"] == "p196.e8-phase-nine-fifth-predecessor-repair03-source-api.v1" and
         source_api["status"] == "SOURCE_API_CLOSED_REPAIR_UNCOMPILED" and
         source_api["source"] == packet["source"] and
         source_api["public_types"] == packet["public_types"] and
         source_api["own_declaration_count"] == len(source_api["own_declarations"]) == 8 and
         source_api["public_endpoint_count"] == len(source_api["public_types"]) == 2 and
         source_api["inherited_private_alias_count"] == 14 and source_api["new_private_alias_count"] == 0 and
         packet["limits"] == source_api["limits"] ==
         {"maxHeartbeats": 4000000, "maxRecDepth": 1000, "autoImplicit": False, "Elab_async": False},
         "Exact Fifth source03 inverse or public statement differs")
