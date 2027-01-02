def validate_observation_cache_original_pass(available):
    global CACHE_COPY_VALIDATED
    CACHE_COPY_VALIDATED = False
    def require(ok, why):
        if not ok:
            raise RuntimeError("Accepted Observation cache originals: " + why)
    values = {}
    for name, pin in CACHE_EVIDENCE_PINS.items():
        values[name], _ = pinned_json(pin, "Original cache " + name)
    old_m, old_c, old_p = (values["original_manifest"], values["original_source_catalog"],
                           values["original_provider_catalog"])
    actual, summary, adoption, terminal = (values["original_actual_authority"], values["original_summary"],
                                           values["Root_adoption"], values["terminal_metadata"])
    legacy = [CORE_PROVIDER_SPEC, SUPPORT_PROVIDER_SPEC, GEOMETRY_PROVIDER_SPEC] + OBSERVATION_PROVIDER_SPECS
    require(OBSERVATION_COPY_VALIDATED is True
        and PROVIDERS["accepted_pairs"] == PROVIDER_SPECS
        and PROVIDERS["compiled_proof_providers"] == legacy + CACHE_PROVIDER_SPECS
        and len(CACHE_PROVIDER_SPECS) == 3
        and available == set(p["module"] for p in PROVIDER_SPECS + legacy) and len(available) == 11
        and PROVIDERS["accepted_cache_evidence_pins"] == CACHE_EVIDENCE_PINS,
        "exact eleven qualified prior rows and three appended cache rows")
    require(old_p["accepted_pairs"] == PROVIDER_SPECS and old_p["compiled_proof_providers"] == legacy
        and old_p["count"] == old_p["required_union"] == 11 and old_p["unused_providers"] == 0
        and old_p["topological_order"] == [p["module"] for p in PROVIDER_SPECS + legacy],
        "complete original eleven-copy context")
    for key in ("authorities", "runtime", "canonical_provider_records", "original_first_eight_qualified_receipts",
                "native_inline_providers", "donors", "accepted_core_evidence", "accepted_core_evidence_pins",
                "accepted_core_physical_pins", "accepted_support_evidence", "accepted_support_evidence_pins",
                "accepted_support_physical_pins", "accepted_geometry_evidence", "accepted_geometry_evidence_pins",
                "accepted_geometry_physical_pins", "accepted_observation_evidence_pins",
                "accepted_observation_physical_pins"):
        require(old_p[key] == PROVIDERS[key], "literal historical qualification " + key)
    require(old_m["status"] == "ROOT_FROZEN_FOR_ONE_EXECUTION"
        and old_m["provider_catalog"] == CACHE_EVIDENCE_PINS["original_provider_catalog"]
        and old_m["source_catalog"] == CACHE_EVIDENCE_PINS["original_source_catalog"]
        and old_m["runtime"] == PINNED_RUNTIME and old_m["checker"] == PINNED_CHECKER
        and old_m["limits"] == PINNED_LIMITS
        and old_m["allowed_axioms"] == ["propext", "Classical.choice", "Quot.sound"],
        "original frozen runtime and catalogues")
    run, jobs, artifacts = terminal["run"], terminal["jobs"], terminal["artifacts"]
    require(run["id"] == 53289231420 and run["run_attempt"] == 1
        and run["head_sha"] == "c43b092c34bf1503655bd602b5e5d11b527b65b3"
        and run["head_branch"] == "main" and run["event"] == "push"
        and run["status"] == "completed" and run["conclusion"] == "failure"
        and run["path"] == old_m["workflow_path"]
        and jobs["total_count"] == len(jobs["jobs"]) == 1,
        "completed original nine-source run")
    job = jobs["jobs"][0]
    require(job["id"] == 165029610100 and job["run_id"] == run["id"] and job["head_sha"] == run["head_sha"]
        and job["name"] == old_m["workflow_job_name"] and job["status"] == "completed"
        and job["conclusion"] == "failure" and artifacts["total_count"] == len(artifacts["artifacts"]),
        "completed original job and complete artifact metadata")
    require(actual["schema"] == "ROOT361_OBSERVATION9_ACTUAL_CREATION_AND_ADMISSION_V1"
        and actual["frozen_manifest"] == CACHE_EVIDENCE_PINS["original_manifest"]
        and actual["controller"] == old_m["controller_identity"]
        and actual["source_catalog"] == old_m["source_catalog"]
        and actual["provider_catalog"] == old_m["provider_catalog"]
        and actual["run"]["id"] == run["id"] and actual["run"]["head_sha"] == run["head_sha"]
        and actual["run"]["workflow_id"] == run["workflow_id"] and actual["run"]["run_attempt"] == 1
        and actual["source_creations"] == 9 and actual["compile_claims"] == 0,
        "independent original creation authority")
    require(adoption["schema"] == "ROOT361_OBSERVATION9_ORIGINAL_RESULT_ADOPTION_V1"
        and adoption["status"] == "THREE_CACHE_MODULES_ACCEPTED_ONE_STACK_FAILURE_FIVE_UNENTERED"
        and adoption["run"] == run["id"] and adoption["job"] == job["id"] and adoption["head"] == run["head_sha"]
        and adoption["manifest"] == CACHE_EVIDENCE_PINS["original_manifest"]
        and adoption["controller"] == old_m["controller_identity"]
        and adoption["source_catalog"] == old_m["source_catalog"]
        and adoption["original_final_summary"] == CACHE_EVIDENCE_PINS["original_summary"]
        and adoption["accepted_provider_compiles"] == adoption["accepted_provider_replays"] == 0
        and adoption["all_nine_original_bindings_remain_held"] is True
        and len(adoption["accepted"]) == 3 and len(adoption["unentered"]) == 5,
        "complete Root three-cache adoption")
    require(summary["run_id"] == str(run["id"]) and summary["head"] == run["head_sha"]
        and len(summary["targets"]) == len(old_c["sources"]) == len(actual["rendered"]["files"]) == 9
        and len(actual["original_successes"]) == 9
        and summary["accepted_provider_compiles"] == summary["accepted_provider_replays"] == 0,
        "complete original nine-target outcome context")
    admission = actual["rendered"]["admission"]
    require(set(admission) == {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "entries"}
        and admission["schema"] == "FFBA_ROOT_OBSERVATION_CACHE_REMAINING_NINE11_FIRST_ENTRY_ADMISSIONS_V1"
        and admission["repository"] == REPO and type(admission["run_id"]) is str
        and admission["run_id"] == str(run["id"]) and type(admission["run_attempt"]) is int
        and admission["run_attempt"] == 1 and admission["head"] == run["head_sha"]
        and admission["manifest"] == CACHE_EVIDENCE_PINS["original_manifest"]
        and len(admission["entries"]) == 9
        and actual["rendered"]["repository_mutations_performed"] == actual["rendered"]["native_processes_performed"] == 0,
        "exact original seven-field nine-entry admission")
    begin = "<!-- FFBA_ROOT_OBSERVATION_CACHE_REMAINING_NINE11_FIRST_ENTRY_ADMISSIONS_V1 -->"
    end = "<!-- /FFBA_ROOT_OBSERVATION_CACHE_REMAINING_NINE11_FIRST_ENTRY_ADMISSIONS_V1 -->"
    raw_admission = actual["rendered"]["raw_admission"]
    require(raw_admission.count(begin) == raw_admission.count(end) == 1
        and raw_admission.index(begin) < raw_admission.index(end)
        and json.loads(raw_admission.split(begin, 1)[1].split(end, 1)[0].strip()) == admission,
        "literal original delimiter-bearing admission")
    receipts = [values["cache_terminal_receipt"], values["cache_middle_receipt"], values["cache_start_receipt"]]
    receipt_names = ["cache_terminal_receipt", "cache_middle_receipt", "cache_start_receipt"]
    for i, (provider, receipt) in enumerate(zip(CACHE_PROVIDER_SPECS, receipts)):
        target, accepted = old_c["sources"][i], adoption["accepted"][i]
        entry, binding = receipt["original_entry"], receipt["original_entry"]["binding"]
        row, success = actual["rendered"]["files"][i], actual["original_successes"][i]
        types = [b["qualified_name"] for b in target["imported_type_bindings"]]
        audits = target["exact_ordered_audit_names"]
        imported = target["exact_ordered_imported_audit_names"]
        q = provider["qualification"]
        require(provider["module"] == target["module"] == receipt["module"]
            and provider["source"] == target["source_identity"] == receipt["source"] == receipt["source_after"]
            and provider["imports"] == target["imports"] == receipt["imports"]
            and provider["object"] == receipt["object"]
            and receipt["exact_source_utf8"] == target["full_source_utf8"],
            "same original source object and imports " + str(i))
        checked(receipt["exact_source_utf8"].encode(), provider["source"], "Original accepted cache source")
        require(q["kind"] == "ORIGINAL_FULL_PASS_EXACT_COPY"
            and q["original_receipt"] == CACHE_EVIDENCE_PINS[receipt_names[i]]
            and q["Root_adoption"] == CACHE_EVIDENCE_PINS["Root_adoption"]
            and q["original_actual_authority"] == CACHE_EVIDENCE_PINS["original_actual_authority"]
            and q["original_entry_kind"] == "FRESH_ORIGINAL"
            and q["full_imported_type_count"] == [73, 148, 274][i] == len(types)
            and q["inline_axiom_report_count"] == len(audits) == [0, 0, 3][i]
            and q["imported_axiom_report_count"] == len(imported) == [0, 0, 3][i]
            and q["compiler_invocations_in_current_context"] == q["checker_replays_in_current_context"] == 0,
            "literal original scope and zero current replay " + str(i))
        require(receipt["status"] == receipt["verification_status"] == PASS and receipt["invocations"] == 1
            and receipt["accepted_provider_compiles"] == receipt["accepted_provider_replays"] == 0
            and receipt["source_entry_claim_created"] is True
            and receipt["source_entry_claim_created_by_runner"] is False
            and receipt["root_original_binding_validated"] is True and receipt["local_exclusive_intent_created"] is True
            and receipt["provider_source_objects_unchanged"] is True
            and receipt["compile_preserved_before_checker"] is True
            and receipt["transport_status"] == "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED",
            "actual three gates and sole original compiler entry " + str(i))
        require(receipt["input_manifest"] == CACHE_EVIDENCE_PINS["original_manifest"]
            and receipt["source_catalog"] == CACHE_EVIDENCE_PINS["original_source_catalog"]
            and receipt["source_catalog_index"] == i and receipt["source_commit"] == run["head_sha"]
            and receipt["original_catalog_sequence"] is None
            and receipt["verification_scope"] == target["verification_scope"]
            and receipt["proof_claim"] == target["proof_claim"] and "entry_kind" not in receipt,
            "original fresh receipt schema and scope " + str(i))
        require(set(receipt["stages"]) == {"compile", "official_checker", "imported_axiom_audit"},
            "three original native stage records " + str(i))
        for stage_name, stage in receipt["stages"].items():
            require(stage["status"] == "COLLECTED" and stage["process_created"] is True
                and stage["exit_code"] == 0 and stage["wall_timeout"] is False
                and 0 <= stage["elapsed_seconds"] <= 1200, "successful original stage " + str(i) + "/" + stage_name)
            for stream in ("stdout", "stderr"):
                checked(stage[stream].encode(), stage[stream + "_identity"], "Original cache native stream")
        require("replaying " + provider["module"] in receipt["stages"]["official_checker"]["stdout"],
            "same original module official checker " + str(i))
        require(receipt["runtime_integrity_before"] == receipt["runtime_integrity_after"]
            and receipt["runtime_integrity_before"]["status"] == "EXACT"
            and receipt["runtime_integrity_before"]["lean_sha256"] == PINNED_RUNTIME["lean_binary_sha256"]
            and receipt["runtime_integrity_before"]["standard_object_count"] == 1471
            and receipt["runtime_integrity_before"]["standard_catalog"] == old_m["standard_object_catalog"],
            "same original runtime " + str(i))
        require(receipt["expected_public_theorem_audits"] == len(audits)
            and receipt["expected_imported_axiom_reports"] == len(imported)
            and receipt["inline_axiom_audit"] == audit_output(receipt["stages"]["compile"], audits)
            and receipt["imported_axiom_audit"] == audit_output(receipt["stages"]["imported_axiom_audit"], imported)
            and receipt["inline_axiom_audit"]["passed"] is True
            and receipt["imported_axiom_audit"]["passed"] is True,
            "exact original ordered inline and imported axiom reports " + str(i))
        require(receipt["expected_existing_api_type_checks"] == types and target["imported_type_check_names"] == []
            and receipt["imported_api_type_checks"] == {
                "names": types, "command_template": "LITERAL_REVIEWED_FULL_TYPE_EXAMPLES_AND_EXACT_ORDERED_AXIOM_REPORTS",
                "passed": True, "source": target["imported_audit_source_identity"]}
            and receipt["imported_audit_source_utf8"] == target["imported_audit_source_utf8"],
            "full typed-driver assertions, distinct from empty check whitelist " + str(i))
        checked(receipt["imported_audit_source_utf8"].encode(), target["imported_audit_source_identity"],
            "Original complete cache typed driver")
        require(len(receipt["object_versions"]) == 1 and receipt["object_versions"][0]["stage"] == "compile"
            and receipt["object_versions"][0]["identity"] == provider["object"], "one exact original object " + str(i))
        if i == 0:
            parent = OBSERVATION_PROVIDER_SPECS[1]
            plan = [{"kind": "COPIED_EXACT_PROVIDER", "module": parent["module"],
                     "source": parent["source"], "object": parent["object"]}]
        else:
            parent = CACHE_PROVIDER_SPECS[i - 1]
            old_parent = old_c["sources"][i - 1]
            plan = [{"kind": "PLANNED_EARLIER_FRESH_TARGET", "module": parent["module"],
                     "source": parent["source"], "target_index": i,
                     "ordered_audits": old_parent["exact_ordered_audit_names"],
                     "verification_scope": old_parent["verification_scope"], "required_status": "REQUIRE_FULL_PASS",
                     "object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"}]
        expected_binding = {
            "schema": "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",
            "status": "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT", "repository": REPO, "branch": "main",
            "run_id": str(run["id"]), "run_attempt": 1, "head": run["head_sha"], "workflow_id": run["workflow_id"],
            "workflow_path": old_m["workflow_path"], "job_id": job["id"], "job_name": old_m["workflow_job_name"],
            "owner_anchor": old_m["owner_anchor"], "claim_marker": old_m["claim_marker"],
            "manifest": CACHE_EVIDENCE_PINS["original_manifest"], "controller": old_m["controller_identity"],
            "source_catalog": old_m["source_catalog"], "provider_catalog": old_m["provider_catalog"],
            "module": provider["module"], "source": provider["source"], "ordered_audits": audits,
            "verification_scope": target["verification_scope"], "proof_claim": target["proof_claim"],
            "max_original_compiler_entries": 1, "probe_artifact": actual["probe"]["id"],
            "initial_context_artifact": actual["context"]["id"], "direct_project_dependency_plan": plan,
            "fresh_dependency_policy": old_m["fresh_dependency_policy"],
            "excluded_prior_sources": old_m["excluded_prior_source_ids"],
            "prior_http403_not_resolved_or_retried": True, "root_create_only_file_required": True,
            "global_entry_path": GLOBAL_ENTRY_PREFIX + "/" + provider["source"]["git_blob"] + ".json"}
        require(len(binding) == 31 and binding == expected_binding
            and type(binding["run_id"]) is str and type(binding["run_attempt"]) is int
            and target["entry_kind"] == "FRESH_ORIGINAL" and target["original_catalog_sequence"] is None,
            "complete original thirty-one-field fresh binding " + str(i))
        require(row["target_index"] == i + 1 and row["binding"] == binding
            and row["content_identity"] == entry["binding_identity"] and row["path"] == entry["binding_path"]
            and json.loads(row["content_utf8"]) == binding, "independent original binding content " + str(i))
        checked(row["content_utf8"].encode(), row["content_identity"], "Original cache binding bytes")
        admitted = admission["entries"][i]
        require(success["tool"] == "mcp__codex_apps__github_create_file"
            and success["source_git_blob"] == provider["source"]["git_blob"]
            and success["arguments"]["repository_full_name"] == REPO and success["arguments"]["branch"] == "main"
            and success["arguments"]["path"] == row["path"] and success["arguments"]["content"] == row["content_utf8"]
            and "sha" not in success["arguments"] and success["original_response"].get("isError") is False
            and success["original_response"]["structuredContent"] == {"commit_sha": entry["commit"]},
            "original supported create-only request and success " + str(i))
        commit = success["full_creation_commit"]
        require(commit["sha"] == entry["commit"] and len(commit["parents"]) == 1 and len(commit["files"]) == 1
            and commit["files"][0]["filename"] == row["path"] and commit["files"][0]["status"] == "added"
            and commit["files"][0]["sha"] == row["content_identity"]["git_blob"]
            and admitted == entry["creation_authority"]["original_connector_record"]
            and admitted["source_git_blob"] == provider["source"]["git_blob"]
            and admitted["tool"] == "mcp__codex_apps__github_create_file"
            and admitted["request"] == {"repository_full_name": REPO, "branch": "main", "path": row["path"],
                "content_identity": row["content_identity"], "sha_argument_supplied": False}
            and admitted["response"] == {"commit_sha": entry["commit"]}
            and admitted["response_disposition"] == "ORIGINAL_SUCCESS_RESULT_COLLECTED",
            "sole-added original creation and admitted response " + str(i))
        require(entry["readback_complete"] is True and entry["created_by_this_controller"] is False
            and entry["repository_write_by_runner"] is False
            and entry["local_status"] == "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
            and entry["source_invocations"] == 0 and entry["once_only_claim_remains_held_on_any_failure"] is True
            and summary["root_bindings"][provider["source"]["git_blob"]] == entry["commit"]
            and summary["targets"][i]["original_entry"] == entry
            and summary["targets"][i]["status"] == summary["targets"][i]["verification_status"] == PASS
            and summary["targets"][i]["invocations"] == 1,
            "complete original summary/readback/local once-only intent " + str(i))
        resolved = entry["resolved_project_providers_before_entry"]
        if i == 0:
            require(len(resolved) == 1 and all(resolved[0][k] == v for k, v in plan[0].items())
                and resolved[0]["resolution"] == "EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED",
                "original copied Part02 dependency " + str(i))
        else:
            pr = receipts[i - 1]
            require(len(resolved) == 1 and all(resolved[0][k] == v for k, v in plan[0].items())
                and resolved[0]["resolution"] == "SAME_RUN_THREE_GATES_AND_BOTH_ORIGINAL_ARTIFACTS_REVALIDATED"
                and resolved[0]["object"] == parent["object"]
                and resolved[0]["final_local_receipt"] == CACHE_EVIDENCE_PINS[receipt_names[i - 1]]
                and resolved[0]["original_binding_commit"] == pr["original_entry"]["commit"]
                and resolved[0]["compile_carrier"] == pr["compile_carrier"]
                and resolved[0]["final_carrier"] == pr["final_carrier"],
                "same-run previous accepted cache and both original carriers " + str(i))
        for key, suffix in (("compile_carrier", "compile"), ("final_carrier", "result")):
            carrier = receipt[key]
            matches = [x for x in artifacts["artifacts"] if x["id"] == carrier["artifact_id"]]
            require(len(matches) == 1 and matches[0]["name"] == carrier["artifact_name"]
                and matches[0]["workflow_run"]["id"] == run["id"]
                and matches[0]["workflow_run"]["head_sha"] == run["head_sha"]
                and matches[0]["size_in_bytes"] == carrier["outer_archive"]["bytes"]
                and matches[0]["digest"] == "sha256:" + carrier["outer_archive"]["sha256"]
                and carrier["run"] == str(run["id"]) and carrier["head"] == run["head_sha"]
                and carrier["immutable_overwrite"] is False
                and carrier["package_member"] == "target" + str(i + 1).zfill(3) + "-" + suffix + ".tar.gz"
                and carrier["transport"]["exit_code"] == 0 and carrier["transport"]["wall_timeout"] is False,
                "exact original artifact metadata " + str(i) + "/" + key)
        require(accepted["module"] == provider["module"] and accepted["source"] == provider["source"]
            and accepted["receipt"] == CACHE_EVIDENCE_PINS[receipt_names[i]]
            and accepted["object"] == provider["object"]
            and accepted["compile_artifact"] == receipt["compile_carrier"]["artifact_id"]
            and accepted["result_artifact"] == receipt["final_carrier"]["artifact_id"]
            and accepted["compile_seconds"] == receipt["stages"]["compile"]["elapsed_seconds"]
            and accepted["kernel_seconds"] == receipt["stages"]["official_checker"]["elapsed_seconds"]
            and accepted["type_count"] == len(types) and accepted["audit_count"] == len(audits)
            and accepted["public_audits"] == receipt["inline_axiom_audit"]["reports"]
            and accepted["verification_status"] == PASS and accepted["native_reentry_authorized"] is False
            and accepted["physical_git_object_transport"] == "PENDING",
            "historical exact adopted record, without replacing its pending transport field " + str(i))
    CACHE_COPY_VALIDATED = True
    write_json("accepted_observation_caches/original_qualification.json", {
        "status": "THREE_ORIGINAL_CACHE_PASSES_VALIDATED_WITHOUT_REPLAY",
        "evidence": CACHE_EVIDENCE_PINS, "sources": [p["source"] for p in CACHE_PROVIDER_SPECS],
        "objects": [p["object"] for p in CACHE_PROVIDER_SPECS],
        "current_provider_compiles": 0, "current_provider_checker_replays": 0})
    return values

