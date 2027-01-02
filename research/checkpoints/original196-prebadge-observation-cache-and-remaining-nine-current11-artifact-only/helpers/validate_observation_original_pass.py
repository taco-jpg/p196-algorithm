def validate_observation_original_pass(available):
    global OBSERVATION_COPY_VALIDATED
    OBSERVATION_COPY_VALIDATED = False
    def require(ok, why):
        if not ok:
            raise RuntimeError("Accepted Observation original copies: " + why)
    evidence = {}
    for name, pin in OBSERVATION_EVIDENCE_PINS.items():
        evidence[name], _ = pinned_json(pin, "Accepted Observation original " + name)
    r1, r2 = evidence["part01_receipt"], evidence["part02_receipt"]
    old_m, old_c, old_p = (evidence["original_manifest"], evidence["original_source_catalog"],
                           evidence["original_provider_catalog"])
    actual, summary, adoption = (evidence["original_actual_authority"], evidence["original_summary"],
                                 evidence["Root_adoption"])
    p1, p2 = OBSERVATION_PROVIDER_SPECS
    legacy = [CORE_PROVIDER_SPEC, SUPPORT_PROVIDER_SPEC, GEOMETRY_PROVIDER_SPEC]
    require(PROVIDERS["accepted_pairs"] == PROVIDER_SPECS
            and PROVIDERS["compiled_proof_providers"] == legacy + [p1, p2],
            "exact current eleven copied rows")
    require(available == set(p["module"] for p in PROVIDER_SPECS + legacy) and len(available) == 9,
            "exact nine prior copied providers")
    require(PROVIDERS["accepted_observation_evidence_pins"] == OBSERVATION_EVIDENCE_PINS,
            "complete original evidence pins")
    require(old_p["accepted_pairs"] == PROVIDER_SPECS and old_p["compiled_proof_providers"] == legacy
            and old_p["count"] == old_p["required_union"] == 9 and old_p["unused_providers"] == 0
            and old_p["topological_order"] == [p["module"] for p in PROVIDER_SPECS + legacy],
            "original nine copied context")
    for key in ("authorities", "runtime", "canonical_provider_records", "original_first_eight_qualified_receipts",
                "native_inline_providers", "donors", "accepted_core_evidence", "accepted_core_evidence_pins",
                "accepted_core_physical_pins", "accepted_support_evidence", "accepted_support_evidence_pins",
                "accepted_support_physical_pins", "accepted_geometry_evidence", "accepted_geometry_evidence_pins",
                "accepted_geometry_physical_pins"):
        require(old_p[key] == PROVIDERS[key], "literal inherited qualification " + key)
    require(old_m["provider_catalog"] == OBSERVATION_EVIDENCE_PINS["original_provider_catalog"]
            and old_m["source_catalog"] == OBSERVATION_EVIDENCE_PINS["original_source_catalog"]
            and old_m["runtime"] == PINNED_RUNTIME and old_m["checker"] == PINNED_CHECKER
            and old_m["limits"] == PINNED_LIMITS
            and old_m["allowed_axioms"] == ["propext", "Classical.choice", "Quot.sound"],
            "original manifest runtime and catalogues")
    require(actual["schema"] == "ROOT361_OBSERVATION_CURRENT9_ACTUAL_CREATION_AND_ADMISSION_V1"
            and actual["frozen_manifest"] == OBSERVATION_EVIDENCE_PINS["original_manifest"]
            and actual["controller"] == old_m["controller_identity"]
            and actual["source_catalog"] == old_m["source_catalog"]
            and actual["provider_catalog"] == old_m["provider_catalog"],
            "independent complete original authority")
    run = actual["run"]
    jobs = [j for j in actual["jobs"]["jobs"] if j["id"] == 164983455415]
    require(run["id"] == 53274748524 and run["run_attempt"] == 1
            and run["head_sha"] == "47e569a2d5500872e5ee693818d4e8c5ae55a970"
            and run["event"] == "push" and run["head_branch"] == "main"
            and len(jobs) == 1 and jobs[0]["run_id"] == run["id"]
            and jobs[0]["head_sha"] == run["head_sha"] and jobs[0]["name"] == old_m["workflow_job_name"],
            "actual original run and job")
    require(adoption["schema"] == "ROOT361_OBSERVATION_REPAIRED_PART01_ORIGINAL_CONTINUATIONS_NATIVE_OUTCOME_V1"
            and adoption["status"] == "TWO_FULL_NATIVE_PASS_ONE_MEASURED_MEMORY_REJECTION"
            and adoption["run"] == run["id"] and adoption["job"] == jobs[0]["id"]
            and adoption["head"] == run["head_sha"]
            and adoption["frozen_manifest"] == OBSERVATION_EVIDENCE_PINS["original_manifest"]
            and adoption["controller"] == old_m["controller_identity"]
            and adoption["original_summary"] == OBSERVATION_EVIDENCE_PINS["original_summary"],
            "Root actual original adoption and separate summary")
    require(summary["run_id"] == str(run["id"]) and summary["head"] == run["head_sha"]
            and len(summary["targets"]) == len(old_c["sources"]) == len(actual["rendered"]["files"]) == 3
            and len(actual["original_successes"]) == 3
            and summary["accepted_provider_compiles"] == summary["accepted_provider_replays"] == 0,
            "complete three-target original outcome context")
    admission = actual["rendered"]["admission"]
    require(set(admission) == {"schema", "repository", "run_id", "run_attempt", "head", "manifest",
                               "zero_entry_adoption", "entries"}
            and admission["schema"] == "FFBA_ROOT_OBSERVATION_PART01_REPAIR_PARTS02_03_CURRENT9_ADMISSIONS_V1"
            and admission["repository"] == REPO and type(admission["run_id"]) is str
            and admission["run_id"] == str(run["id"]) and type(admission["run_attempt"]) is int
            and admission["run_attempt"] == 1 and admission["head"] == run["head_sha"]
            and admission["manifest"] == OBSERVATION_EVIDENCE_PINS["original_manifest"]
            and len(admission["entries"]) == 3
            and actual["rendered"]["repository_mutations_performed"] == 0
            and actual["rendered"]["native_processes_performed"] == 0,
            "exact original typed eight-field admission")
    begin = "<!-- FFBA_ROOT_OBSERVATION_PART01_REPAIR_PARTS02_03_CURRENT9_ADMISSIONS_V1 -->"
    end = "<!-- /FFBA_ROOT_OBSERVATION_PART01_REPAIR_PARTS02_03_CURRENT9_ADMISSIONS_V1 -->"
    raw_admission = actual["rendered"]["raw_admission"]
    require(raw_admission.count(begin) == raw_admission.count(end) == 1
            and raw_admission.index(begin) < raw_admission.index(end)
            and json.loads(raw_admission.split(begin, 1)[1].split(end, 1)[0].strip()) == admission,
            "complete original delimiter-bearing admission")
    for i, (provider, receipt) in enumerate(((p1, r1), (p2, r2))):
        name = "part01_receipt" if i == 0 else "part02_receipt"
        target = old_c["sources"][i]
        entry, binding = receipt["original_entry"], receipt["original_entry"]["binding"]
        row, success = actual["rendered"]["files"][i], actual["original_successes"][i]
        accepted = adoption["accepted"][i]
        expected_types = [44, 72][i]
        require(provider["source"] == target["source_identity"] == receipt["source"] == receipt["source_after"]
                and provider["module"] == target["module"] == receipt["module"]
                and provider["imports"] == target["imports"] == receipt["imports"]
                and receipt["exact_source_utf8"] == target["full_source_utf8"]
                and provider["object"] == receipt["object"],
                "exact accepted source object imports " + str(i))
        checked(receipt["exact_source_utf8"].encode(), provider["source"], "Accepted Observation source")
        q = provider["qualification"]
        require(q["kind"] == "ORIGINAL_FULL_PASS_EXACT_COPY"
                and q["original_receipt"] == OBSERVATION_EVIDENCE_PINS[name]
                and q["Root_adoption"] == OBSERVATION_EVIDENCE_PINS["Root_adoption"]
                and q["original_actual_authority"] == OBSERVATION_EVIDENCE_PINS["original_actual_authority"]
                and q["original_entry_kind"] == receipt["entry_kind"]
                and q["full_imported_type_count"] == expected_types
                and q["inline_axiom_report_count"] == q["imported_axiom_report_count"] == 0
                and q["compiler_invocations_in_current_context"] == q["checker_replays_in_current_context"] == 0,
                "literal original qualification and no current replay " + str(i))
        require(receipt["status"] == receipt["verification_status"] == PASS
                and receipt["invocations"] == 1 and receipt["accepted_provider_compiles"] == 0
                and receipt["accepted_provider_replays"] == 0
                and receipt["source_entry_claim_created"] is True
                and receipt["source_entry_claim_created_by_runner"] is False
                and receipt["root_original_binding_validated"] is True
                and receipt["local_exclusive_intent_created"] is True
                and receipt["provider_source_objects_unchanged"] is True
                and receipt["compile_preserved_before_checker"] is True
                and receipt["transport_status"] == "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED",
                "actual three-gate PASS and once-only entry " + str(i))
        require(receipt["input_manifest"] == OBSERVATION_EVIDENCE_PINS["original_manifest"]
                and receipt["source_catalog"] == OBSERVATION_EVIDENCE_PINS["original_source_catalog"]
                and receipt["source_catalog_index"] == i and receipt["source_commit"] == run["head_sha"]
                and receipt["verification_scope"] == target["verification_scope"]
                and receipt["proof_claim"] == target["proof_claim"],
                "original exact scope and current-run identities " + str(i))
        require(set(receipt["stages"]) == {"compile", "official_checker", "imported_axiom_audit"},
                "all three original stage records " + str(i))
        for stage_name, stage in receipt["stages"].items():
            require(stage["status"] == "COLLECTED" and stage["process_created"] is True
                    and stage["exit_code"] == 0 and stage["wall_timeout"] is False
                    and 0 <= stage["elapsed_seconds"] <= 1200,
                    "successful original stage " + str(i) + "/" + stage_name)
            for stream in ("stdout", "stderr"):
                checked(stage[stream].encode(), stage[stream + "_identity"], "Original Observation stage stream")
        require("replaying " + provider["module"] in receipt["stages"]["official_checker"]["stdout"],
                "same-module official checker " + str(i))
        require(receipt["runtime_integrity_before"]["status"] == "EXACT"
                and receipt["runtime_integrity_before"] == receipt["runtime_integrity_after"]
                and receipt["runtime_integrity_before"]["lean_sha256"] == PINNED_RUNTIME["lean_binary_sha256"]
                and receipt["runtime_integrity_before"]["standard_object_count"] == 1471
                and receipt["runtime_integrity_before"]["standard_catalog"] == old_m["standard_object_catalog"],
                "same exact original runtime " + str(i))
        require(receipt["expected_public_theorem_audits"] == receipt["expected_imported_axiom_reports"] == 0
                and receipt["inline_axiom_audit"] == audit_output(receipt["stages"]["compile"], [])
                and receipt["imported_axiom_audit"] == audit_output(receipt["stages"]["imported_axiom_audit"], [])
                and receipt["inline_axiom_audit"] == receipt["imported_axiom_audit"]
                == {"passed": True, "reports": [], "expected": []},
                "literal zero-axiom prefix qualification " + str(i))
        types = target["imported_type_check_names"]
        require(len(types) == expected_types and receipt["expected_existing_api_type_checks"] == types
                and receipt["imported_api_type_checks"] == {
                    "names": types, "command_template": "LITERAL_REVIEWED_FULL_TYPE_EXAMPLES_ZERO_AXIOM_REPORTS",
                    "passed": True, "source": target["imported_audit_source_identity"]}
                and receipt["imported_audit_source_utf8"] == target["imported_audit_source_utf8"],
                "complete original imported type driver " + str(i))
        checked(receipt["imported_audit_source_utf8"].encode(), target["imported_audit_source_identity"],
                "Original full Observation type driver")
        require(len(receipt["object_versions"]) == 1
                and receipt["object_versions"][0]["stage"] == "compile"
                and receipt["object_versions"][0]["identity"] == provider["object"],
                "one preserved original object " + str(i))
        require(row["target_index"] == i + 1 and row["binding"] == binding
                and row["content_identity"] == entry["binding_identity"]
                and row["path"] == entry["binding_path"]
                and json.loads(row["content_utf8"]) == binding,
                "complete independently generated original binding " + str(i))
        checked(row["content_utf8"].encode(), row["content_identity"], "Original Observation binding bytes")
        creation = entry["creation_authority"]
        admitted = admission["entries"][i]
        require(success["tool"] == "mcp__codex_apps__github_create_file"
                and success["source_git_blob"] == provider["source"]["git_blob"]
                and success["arguments"]["repository_full_name"] == REPO
                and success["arguments"]["branch"] == "main"
                and success["arguments"]["path"] == row["path"]
                and success["arguments"]["content"] == row["content_utf8"]
                and "sha" not in success["arguments"]
                and success["original_response"].get("isError") is False
                and success["original_response"]["structuredContent"] == {"commit_sha": entry["commit"]},
                "original supported create-only request and response " + str(i))
        commit = success["full_creation_commit"]
        require(commit["sha"] == entry["commit"] and len(commit["parents"]) == 1
                and len(commit["files"]) == 1 and commit["files"][0]["filename"] == row["path"]
                and commit["files"][0]["status"] == "added"
                and commit["files"][0]["sha"] == row["content_identity"]["git_blob"]
                and admitted == creation["original_connector_record"]
                and admitted["request"] == {"repository_full_name": REPO, "branch": "main", "path": row["path"],
                    "content_identity": row["content_identity"], "sha_argument_supplied": False}
                and admitted["response"] == {"commit_sha": entry["commit"]}
                and admitted["response_disposition"] == "ORIGINAL_SUCCESS_RESULT_COLLECTED"
                and creation["single_added_file_commit_verified"] is True
                and creation["commit"] == entry["commit"],
                "exact sole-added creation and admission " + str(i))
        dependency = ([{"kind": "COPIED_EXACT_PROVIDER", "module": GEOMETRY_PROVIDER_SPEC["module"],
                        "source": GEOMETRY_PROVIDER_SPEC["source"], "object": GEOMETRY_PROVIDER_SPEC["object"]}]
                      if i == 0 else [{"kind": "PLANNED_EARLIER_FRESH_TARGET", "module": p1["module"],
                        "source": p1["source"], "target_index": 1, "ordered_audits": [],
                        "verification_scope": old_c["sources"][0]["verification_scope"],
                        "required_status": "REQUIRE_FULL_PASS",
                        "object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"}])
        path = (old_m["global_source_entry_prefix"] if i == 0 else old_m["global_continuation_entry_prefix"])
        path += "/" + provider["source"]["git_blob"] + ".json"
        expected = {"schema": "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",
            "status": "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT", "repository": REPO, "branch": "main",
            "run_id": str(run["id"]), "run_attempt": 1, "head": run["head_sha"],
            "workflow_id": run["workflow_id"], "workflow_path": old_m["workflow_path"],
            "job_id": jobs[0]["id"], "job_name": old_m["workflow_job_name"],
            "owner_anchor": old_m["owner_anchor"], "claim_marker": old_m["claim_marker"],
            "manifest": OBSERVATION_EVIDENCE_PINS["original_manifest"], "controller": old_m["controller_identity"],
            "source_catalog": old_m["source_catalog"], "provider_catalog": old_m["provider_catalog"],
            "module": provider["module"], "source": provider["source"], "ordered_audits": [],
            "verification_scope": target["verification_scope"], "proof_claim": target["proof_claim"],
            "max_original_compiler_entries": 1, "probe_artifact": actual["probe"]["id"],
            "initial_context_artifact": actual["context"]["id"], "direct_project_dependency_plan": dependency,
            "fresh_dependency_policy": old_m["fresh_dependency_policy"], "excluded_prior_sources": old_m["excluded_prior_source_ids"],
            "prior_http403_not_resolved_or_retried": True, "root_create_only_file_required": True,
            "global_entry_path": path}
        if i == 1:
            preserved = entry["original_run_authority"]
            compact = {"run_id": preserved["original_run_id"], "run_attempt": 1,
                "head": preserved["original_head"], "job_id": preserved["original_job_id"],
                "binding_path": preserved["original_binding_path"], "binding_identity": preserved["original_binding_identity"],
                "binding_commit": preserved["original_binding_commit"],
                "binding_schema": preserved["original_binding"]["schema"],
                "summary_record": preserved["original_summary_record"], "evidence": preserved["zero_entry_evidence"],
                "original_native_entries": 0, "status": "UNENTERED_BLOCKED"}
            expected.update(schema=old_m["zero_entry_continuation_policy"]["current_binding_schema"],
                status="ROOT_CREATE_ONLY_ZERO_ENTRY_CONTINUATION_RESERVED_FOR_THIS_RUN_ATTEMPT",
                maximum_total_selected_source_native_entries=1, original_run_authority=compact,
                recursive_continuation=False, original_global_entry_path=preserved["original_binding_path"],
                continuation_entry_path=path)
        require(binding == expected and len(binding) == [31, 36][i]
                and entry["binding_path"] == path
                and receipt["intended_source_entry_file"] == old_m["global_source_entry_prefix"] + "/" + provider["source"]["git_blob"] + ".json"
                and (i == 0 or receipt["intended_continuation_file"] == path),
                "complete original 31/36-field binding " + str(i))
        require(entry["created_by_this_controller"] is False and entry["readback_complete"] is True
                and entry["source_invocations"] == 0 and entry["repository_write_by_runner"] is False
                and entry["local_status"] == "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
                and entry["once_only_claim_remains_held_on_any_failure"] is True
                and summary["root_bindings"][provider["source"]["git_blob"]] == entry["commit"],
                "original before-process once-only custody " + str(i))
        require(summary["targets"][i]["source"] == provider["source"]
                and summary["targets"][i]["status"] == summary["targets"][i]["verification_status"] == PASS
                and summary["targets"][i]["invocations"] == 1
                and summary["targets"][i]["original_entry"] == entry,
                "complete original terminal summary row " + str(i))
        require(accepted["module"] == provider["module"] and accepted["source"] == provider["source"]
                and accepted["object"] == provider["object"] and accepted["receipt"] == OBSERVATION_EVIDENCE_PINS[name]
                and accepted["status"] == PASS and accepted["full_type_count"] == expected_types
                and accepted["inline_axiom_reports"] == accepted["imported_axiom_reports"] == 0
                and accepted["compile_carrier"] == receipt["compile_carrier"]
                and accepted["final_carrier"] == receipt["final_carrier"]
                and accepted["original_binding_identity"] == entry["binding_identity"]
                and accepted["original_binding_commit"] == entry["commit"],
                "Root exact accepted receipt and object join " + str(i))
        for carrier_name in ("compile_carrier", "final_carrier"):
            carrier = receipt[carrier_name]
            require(carrier["run"] == str(run["id"]) and carrier["head"] == run["head_sha"]
                    and carrier["immutable_overwrite"] is False
                    and carrier["transport"]["exit_code"] == 0 and carrier["transport"]["wall_timeout"] is False
                    and carrier["transport"]["package"] == carrier["package"],
                    "both original immutable artifact carriers " + str(i) + "/" + carrier_name)
    require(r1["entry_kind"] == "FRESH_ORIGINAL_FIRST_COMPILATION"
            and r2["entry_kind"] == "ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION",
            "actual fresh parent and sole continuation child")
    u = r2["original_entry"]["original_run_authority"]
    prior_b, prior_m, prior_s = (evidence["prior_binding02"], evidence["prior_manifest"], evidence["prior_summary"])
    require(len(u) == 25 and u["schema"] == "FFBA_PRESERVED_INFRASTRUCTURE_ZERO_ENTRY_AUTHORITY_V1"
            and u["original_binding"] == prior_b and len(prior_b) == 31
            and u["source"] == p2["source"] and u["module"] == p2["module"] and u["ordered_audits"] == []
            and u["original_summary_row"] == prior_s["targets"][1]
            and u["original_summary_row"]["status"] == "UNENTERED_BLOCKED"
            and u["original_summary_row"]["invocations"] == 0
            and u["original_summary_row"]["original_entry"] is None
            and u["original_native_entries"] == 0 and u["recursive_continuation"] is False,
            "literal complete25 authority with original zero/null")
    require(prior_b["owner_anchor"] == prior_m["owner_anchor"] == 8297535583
            and prior_b["manifest"] == OBSERVATION_EVIDENCE_PINS["prior_manifest"]
            and prior_b["source"] == p2["source"] and prior_b["module"] == p2["module"]
            and prior_b["head"] == u["original_head"] == "b0336131d6107faf94638b482099ff9784083cdf"
            and prior_b["run_id"] == u["original_run_id"] == "53267008355"
            and u["zero_entry_evidence"]["original_manifest"] == OBSERVATION_EVIDENCE_PINS["prior_manifest"]
            and u["zero_entry_evidence"]["terminal_summary"] == OBSERVATION_EVIDENCE_PINS["prior_summary"]
            and u["zero_entry_evidence"]["adoption"] == OBSERVATION_EVIDENCE_PINS["prior_adoption"]
            and u["original_binding_identity"] == OBSERVATION_EVIDENCE_PINS["prior_binding02"],
            "historical owner and immutable zero-entry evidence")
    require(r2["original_zero_entry_adoption"] == OBSERVATION_EVIDENCE_PINS["prior_adoption"]
            and r2["original_run_id"] == "53267008355" and r2["original_run_source_native_entries"] == 0
            and r2["maximum_total_selected_source_native_entries"] == 1 and r2["recursive_continuation"] is False
            and admission["zero_entry_adoption"] == OBSERVATION_EVIDENCE_PINS["prior_adoption"],
            "historical zero then one actual entry without recursion")
    require(set(r2["continuation_authority_revalidations"]) == {"compile", "official_checker", "imported_audit"},
            "all three original continuation process guards")
    for stage, guard in r2["continuation_authority_revalidations"].items():
        require(guard["source"] == p2["source"] and guard["original_binding"] == u["original_binding_identity"]
                and guard["original_binding_commit"] == u["original_binding_commit"]
                and guard["zero_entry_adoption"] == OBSERVATION_EVIDENCE_PINS["prior_adoption"]
                and guard["continuation_binding"] == r2["original_entry"]["binding_identity"]
                and guard["continuation_commit"] == r2["original_entry"]["commit"]
                and guard["runtime"] == r2["runtime_integrity_before"]
                and guard["providers_unchanged"] is True and guard["local_exclusive_intent_unchanged"] is True
                and guard["current_run_id"] == str(run["id"]) and guard["current_head"] == run["head_sha"]
                and guard["process_not_created_before_this_guard"] is True,
                "exact original per-process continuation revalidation " + stage)
    resolved = r2["original_entry"]["resolved_project_providers_before_entry"]
    require(len(resolved) == 1 and resolved[0]["module"] == p1["module"]
            and resolved[0]["source"] == p1["source"] and resolved[0]["object"] == p1["object"]
            and resolved[0]["resolution"] == "SAME_RUN_THREE_GATES_AND_BOTH_ORIGINAL_ARTIFACTS_REVALIDATED"
            and resolved[0]["original_binding_commit"] == r1["original_entry"]["commit"]
            and resolved[0]["final_local_receipt"] == OBSERVATION_EVIDENCE_PINS["part01_receipt"]
            and resolved[0]["compile_carrier"] == r1["compile_carrier"]
            and resolved[0]["final_carrier"] == r1["final_carrier"],
            "same-run accepted Part01 dependency of original Part02")
    OBSERVATION_COPY_VALIDATED = True
    return evidence

