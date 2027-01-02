def validate_zero_entry_evidence():
    global ZERO_ENTRY_CONTROLLER_BYTES
    def require(ok, why):
        if not ok:
            raise RuntimeError("Observation five original zero-entry continuations: " + why)
    policy = ZERO_ENTRY_POLICY
    reviewed, _ = pinned_json(ZERO_ENTRY_POLICY_PIN, "Reviewed Observation continuation policy")
    require(policy == reviewed == M["zero_entry_continuation_policy"]
        and M["zero_entry_continuation_policy_identity"] == ZERO_ENTRY_POLICY_PIN,
        "complete reviewed policy identity")
    pins = policy["pins"]
    expected_pins = {"original_controller", "original_manifest", "original_source_catalog",
        "original_provider_catalog", "terminal_summary", "adoption", "terminal_metadata",
        "original_actual_authority", "original_raw_admission_preservation", "original_failed_parent_receipt",
        "parent_repair_delta", "parent_repair_author", "parent_repair_peer"}
    for old_index in range(5, 10):
        expected_pins.update(("original_creation_custody_" + str(old_index), "original_binding_" + str(old_index)))
    require(set(pins) == expected_pins, "complete twenty-three immutable evidence inputs")
    values, raw_values = {}, {}
    for name, pin in pins.items():
        if name == "original_controller":
            if ZERO_ENTRY_CONTROLLER_BYTES is None:
                ZERO_ENTRY_CONTROLLER_BYTES = blob(pin["git_blob"])
            raw = ZERO_ENTRY_CONTROLLER_BYTES
            checked(raw, pin, name)
        else:
            value, raw = pinned_json(pin, "Original Observation continuation " + name)
            values[name] = value
        raw_values[name] = raw
    old_run, old_job, old_head = "53289231420", 165029610100, "c43b092c34bf1503655bd602b5e5d11b527b65b3"
    source_ids = ("f8291b057e50653d58ac3fdbe341bbf3b78de4cc",
        "ca5a0c76d6a04471f182657c7c69394b79609458", "207e263b691dbcfb00fc7d6e1be89e76fd9fb27d",
        "97929bfcc063a1de5e317a6a7d4f9af372fdd22a", "fa5a0281118cd7ccbbcf03a4e4481e144da0e73f",
        "1550b8023a09f7e263d906aa4a955ab6b0ed8a6c")
    require(type(policy["original_run_id"]) is str and policy["original_run_id"] == old_run
        and type(policy["original_job_id"]) is int and policy["original_job_id"] == old_job
        and policy["original_head"] == old_head and tuple(TARGET_SOURCES) == source_ids
        and tuple(CONTINUED_SOURCES) == source_ids[1:]
        and len(TARGETS) == len(TARGET_SPECS) == len(CATALOG["sources"]) == 6
        and len(policy["source_contracts"]) == 5, "exact old-nine to current-six selection")
    require(policy["maximum_continuation_claims_per_source"] == 1
        and policy["maximum_total_compiler_entries_per_source"] == 1
        and policy["recursive_continuation"] is False and policy["old_run_retry"] is False
        and policy["old_global_file_overwrites"] == 0
        and policy["original_admission_accepted"] is True and policy["original_admission_failure"] is None
        and policy["fresh_target_indices"] == [1] and policy["continued_target_indices"] == [2, 3, 4, 5, 6]
        and policy["no_new_native_authority"] is True
        and policy["per_native_guard_metadata_seconds"] == 60, "first-entry-only authority and finite guard")
    require(GLOBAL_ENTRY_PREFIX == policy["global_entry_prefix"]
        and CONTINUATION_PREFIX == CONTINUATION_ENTRY_PREFIX == policy["continuation_entry_prefix"],
        "separate immutable original and first-continuation prefixes")
    old_m, old_c, old_p = values["original_manifest"], values["original_source_catalog"], values["original_provider_catalog"]
    summary, adoption, terminal = values["terminal_summary"], values["adoption"], values["terminal_metadata"]
    actual, raw_adoption = values["original_actual_authority"], values["original_raw_admission_preservation"]
    require(old_m["status"] == "ROOT_FROZEN_FOR_ONE_EXECUTION"
        and old_m["controller_identity"] == pins["original_controller"]
        and old_m["source_catalog"] == pins["original_source_catalog"]
        and old_m["provider_catalog"] == pins["original_provider_catalog"]
        and old_m["runtime"] == M["runtime"] and old_m["checker"] == M["checker"]
        and old_m["limits"] == PINNED_LIMITS == M["limits"]
        and PINNED_LIMITS == {"address_space_bytes": 8589934592, "per_process_seconds": 1200, "threads": 1}
        and old_m["standard_object_catalog"] == M["standard_object_catalog"]
        and old_m["owner_anchor"] == policy["original_owner_anchor"] == 8302706624
        and old_m["workflow_path"] == policy["original_workflow_path"]
        and old_m["workflow_job_name"] == policy["original_job_name"]
        and old_m["claim_marker"] == policy["original_claim_marker"]
        and old_c["source_count"] == len(old_c["sources"]) == 9,
        "complete original frozen context and historical owner")
    require(M["source_catalog"] == policy["current_source_catalog"]
        and M["provider_catalog"] == policy["current_copy_base"]
        and policy["current_context_count"] == policy["current_required_count"] == 14
        and policy["current_unused_count"] == policy["current_donor_count"] == 0
        and PROVIDERS["count"] == PROVIDERS["required_union"] == 14
        and PROVIDERS["unused_providers"] == 0 and PROVIDERS["donors"] == []
        and PROVIDERS["accepted_pairs"] == old_p["accepted_pairs"] == PROVIDER_SPECS
        and old_p["count"] == old_p["required_union"] == 11 and old_p["unused_providers"] == 0
        and PROVIDERS["compiled_proof_providers"] == old_p["compiled_proof_providers"] + CACHE_PROVIDER_SPECS
        and CACHE_COPY_VALIDATED is True and CACHE_PHYSICAL_VALIDATED is True,
        "literal eleven copies plus three separately qualified cache copies")
    for index, (target, specification, row) in enumerate(zip(TARGETS, TARGET_SPECS, CATALOG["sources"]), 1):
        require(target["module"] == specification["module"] == row["module"]
            and target["source"] == specification["source"] == row["source_identity"]
            and target["source"]["git_blob"] == source_ids[index - 1]
            and target["source_utf8"] == row["full_source_utf8"]
            and target["imports"] == specification["imports"] == row["imports"]
            and target["audits"] == specification["audits"] == row["exact_ordered_audit_names"]
            and target["imported_audits"] == specification["imported_audits"] == row["exact_ordered_imported_audit_names"]
            and target["entry_kind"] == row["entry_kind"]
            and target["entry_kind"] == ("FRESH_ORIGINAL" if index == 1 else "ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION")
            and row["native_entries_at_preparation"] == 0
            and row["original_catalog_sequence"] == (None if index == 1 else index + 3),
            "exact current source and entry-kind join " + str(index))
        checked(target["source_utf8"].encode(), target["source"], "Current Observation source")
        checked(row["imported_audit_source_utf8"].encode(), row["imported_audit_source_identity"], "Current literal typed driver")
    text = ZERO_ENTRY_CONTROLLER_BYTES.decode("utf-8")
    require(set(policy["original_entry_invariant_functions"]) == {
        "main", "run_cohort", "check_target", "reserve_original", "record_unentered",
        "finish_unentered", "await_root_bindings"}, "original control witness set")
    for name, witness in policy["original_entry_invariant_functions"].items():
        checked(witness["text"].encode(), witness["identity"], "Original entry control " + name)
        require(witness["text"].startswith("def " + name + "(") and text.count(witness["text"]) == 1,
            "complete literal original control witness " + name)
    require(text.count("        await_root_bindings()\n") == text.count("        run_cohort(lean, checker, env)\n") == 1
        and text.index("        await_root_bindings()\n") < text.index("        run_cohort(lean, checker, env)\n")
        and 'record_unentered(index, target, "UNENTERED_BLOCKED", blockers)\n            continue\n        check_target(' in text,
        "original blocker precedes every source reservation and process")
    run, jobs, artifacts = terminal["run"], terminal["jobs"], terminal["artifacts"]
    require(type(run["id"]) is int and run["id"] == int(old_run) and run["run_attempt"] == 1
        and run["head_sha"] == old_head and run["head_branch"] == "main" and run["event"] == "push"
        and run["status"] == "completed" and run["conclusion"] == "failure"
        and run["workflow_id"] == policy["original_workflow_id"] and run["path"] == policy["original_workflow_path"]
        and jobs["total_count"] == len(jobs["jobs"]) == 1, "completed exact original run")
    job = jobs["jobs"][0]
    require(job["id"] == old_job and job["run_id"] == int(old_run) and job["head_sha"] == old_head
        and job["name"] == policy["original_job_name"] and job["status"] == "completed"
        and job["conclusion"] == "failure"
        and artifacts["total_count"] == len(artifacts["artifacts"]) == 12, "completed original job and all twelve artifact metadata rows")
    require(actual["schema"] == "ROOT361_OBSERVATION9_ACTUAL_CREATION_AND_ADMISSION_V1"
        and actual["frozen_manifest"] == pins["original_manifest"] and actual["controller"] == pins["original_controller"]
        and actual["source_catalog"] == pins["original_source_catalog"]
        and actual["provider_catalog"] == pins["original_provider_catalog"]
        and actual["run"]["id"] == run["id"] and actual["run"]["head_sha"] == old_head
        and actual["run"]["run_attempt"] == 1 and actual["run"]["workflow_id"] == run["workflow_id"]
        and actual["source_creations"] == 9 and actual["compile_claims"] == 0
        and len(actual["rendered"]["files"]) == len(actual["original_successes"]) == 9,
        "independent complete original nine-create authority")
    require(summary["run_id"] == old_run and summary["head"] == old_head and summary["branch"] == "main"
        and summary["status"] == "COMPLETE_WITH_REJECTIONS_OR_UNENTERED"
        and len(summary["targets"]) == 9
        and [r["invocations"] for r in summary["targets"]] == [1, 1, 1, 1, 0, 0, 0, 0, 0]
        and [r["status"] for r in summary["targets"]] == [PASS, PASS, PASS, "COMPILE_OR_INLINE_AUDIT_REJECTED"]
            + ["UNENTERED_BLOCKED"] * 5
        and summary["accepted_provider_compiles"] == summary["accepted_provider_replays"] == 0,
        "original accepted/rejected/blocked entry vector")
    require(adoption["schema"] == "ROOT361_OBSERVATION9_ORIGINAL_RESULT_ADOPTION_V1"
        and adoption["status"] == "THREE_CACHE_MODULES_ACCEPTED_ONE_STACK_FAILURE_FIVE_UNENTERED"
        and adoption["run"] == int(old_run) and adoption["job"] == old_job and adoption["head"] == old_head
        and adoption["manifest"] == pins["original_manifest"] and adoption["controller"] == pins["original_controller"]
        and adoption["source_catalog"] == pins["original_source_catalog"]
        and adoption["original_final_summary"] == pins["terminal_summary"]
        and adoption["all_nine_original_bindings_remain_held"] is True
        and adoption["accepted_provider_compiles"] == adoption["accepted_provider_replays"] == 0
        and len(adoption["accepted"]) == 3 and len(adoption["unentered"]) == 5,
        "separate complete Root adoption")
    admission = actual["rendered"]["admission"]
    require(set(admission) == {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "entries"}
        and admission["schema"] == policy["original_admission_schema"]
        and admission["repository"] == REPO and type(admission["run_id"]) is str and admission["run_id"] == old_run
        and type(admission["run_attempt"]) is int and admission["run_attempt"] == 1
        and admission["head"] == old_head and admission["manifest"] == pins["original_manifest"]
        and len(admission["entries"]) == 9
        and actual["rendered"]["repository_mutations_performed"] == actual["rendered"]["native_processes_performed"] == 0,
        "complete original seven-field nine-success admission")
    begin, end = policy["original_admission_begin"], policy["original_admission_end"]
    raw = actual["rendered"]["raw_admission"]
    require(raw.count(begin) == raw.count(end) == 1 and raw.index(begin) < raw.index(end)
        and json.loads(raw.split(begin, 1)[1].split(end, 1)[0].strip()) == admission
        and raw_adoption["schema"] == "ROOT361_OBSERVATION9_RAW_ADMISSION_PRESERVATION_V1"
        and raw_adoption["authority"] == pins["original_actual_authority"]
        and raw_adoption["raw_admission"] == raw and raw_adoption["admission"] == admission,
        "original raw admission wrapper and exact delimiters")
    require(actual["probe"]["id"] == policy["original_probe_artifact"] == 18461814642
        and actual["context"]["id"] == policy["original_context_artifact"] == 18462636301
        and summary["audit_probe"]["carrier"]["artifact_id"] == policy["original_probe_artifact"]
        and summary["initial_context_carrier"]["artifact_id"] == policy["original_context_artifact"],
        "original successful nonproject probe and exact copied context")
    for artifact in (actual["probe"], actual["context"]):
        matches = [x for x in artifacts["artifacts"] if x["id"] == artifact["id"]]
        require(len(matches) == 1 and matches[0]["workflow_run"]["id"] == int(old_run)
            and matches[0]["workflow_run"]["head_sha"] == old_head
            and all(matches[0][k] == artifact[k] for k in ("name", "size_in_bytes", "digest")),
            "original probe/context artifact metadata")
    original_plans = []
    old_providers = {p["module"]: p for p in old_p["accepted_pairs"] + old_p["compiled_proof_providers"]}
    for i, old_target in enumerate(old_c["sources"]):
        plan = []
        for module in old_target["imports"]:
            previous = [(j, t) for j, t in enumerate(old_c["sources"][:i]) if t["module"] == module]
            if previous:
                j, parent = previous[0]
                plan.append({"kind": "PLANNED_EARLIER_FRESH_TARGET", "module": module,
                    "source": parent["source_identity"], "target_index": j + 1,
                    "ordered_audits": parent["exact_ordered_audit_names"], "verification_scope": parent["verification_scope"],
                    "required_status": "REQUIRE_FULL_PASS", "object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"})
            else:
                parent = old_providers[module]
                plan.append({"kind": "COPIED_EXACT_PROVIDER", "module": module,
                    "source": parent["source"], "object": parent["object"]})
        original_plans.append(plan)
        row, success, admitted = actual["rendered"]["files"][i], actual["original_successes"][i], admission["entries"][i]
        source = old_target["source_identity"]
        path = GLOBAL_ENTRY_PREFIX + "/" + source["git_blob"] + ".json"
        binding = {
            "schema": policy["original_binding_schema"], "status": "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",
            "repository": REPO, "branch": "main", "run_id": old_run, "run_attempt": 1, "head": old_head,
            "workflow_id": policy["original_workflow_id"], "workflow_path": policy["original_workflow_path"],
            "job_id": old_job, "job_name": policy["original_job_name"], "owner_anchor": policy["original_owner_anchor"],
            "claim_marker": policy["original_claim_marker"], "manifest": pins["original_manifest"],
            "controller": pins["original_controller"], "source_catalog": pins["original_source_catalog"],
            "provider_catalog": pins["original_provider_catalog"], "module": old_target["module"], "source": source,
            "ordered_audits": old_target["exact_ordered_audit_names"], "verification_scope": old_target["verification_scope"],
            "proof_claim": old_target["proof_claim"], "max_original_compiler_entries": 1,
            "probe_artifact": policy["original_probe_artifact"], "initial_context_artifact": policy["original_context_artifact"],
            "direct_project_dependency_plan": plan, "fresh_dependency_policy": old_m["fresh_dependency_policy"],
            "excluded_prior_sources": old_m["excluded_prior_source_ids"], "prior_http403_not_resolved_or_retried": True,
            "root_create_only_file_required": True, "global_entry_path": path}
        require(len(binding) == 31 and row["binding"] == binding and json.loads(row["content_utf8"]) == binding
            and row["path"] == path and row["target_index"] == i + 1
            and type(row["binding"]["run_id"]) is str and type(row["binding"]["run_attempt"]) is int,
            "complete original thirty-one-field binding " + str(i + 1))
        checked(row["content_utf8"].encode(), row["content_identity"], "Original exact binding " + str(i + 1))
        require(success["tool"] == "mcp__codex_apps__github_create_file"
            and success["source_git_blob"] == source["git_blob"]
            and success["arguments"]["repository_full_name"] == REPO and success["arguments"]["branch"] == "main"
            and success["arguments"]["path"] == path and success["arguments"]["content"] == row["content_utf8"]
            and "sha" not in success["arguments"] and success["original_response"].get("isError") is False,
            "original create-only request " + str(i + 1))
        commit = success["full_creation_commit"]
        require(success["original_response"]["structuredContent"] == {"commit_sha": commit["sha"]}
            and len(commit["parents"]) == 1 and len(commit["files"]) == 1
            and commit["files"][0]["filename"] == path and commit["files"][0]["status"] == "added"
            and commit["files"][0]["sha"] == row["content_identity"]["git_blob"]
            and summary["root_bindings"][source["git_blob"]] == commit["sha"]
            and admitted == {"source_git_blob": source["git_blob"], "tool": "mcp__codex_apps__github_create_file",
                "request": {"repository_full_name": REPO, "branch": "main", "path": path,
                            "content_identity": row["content_identity"], "sha_argument_supplied": False},
                "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED", "response": {"commit_sha": commit["sha"]}},
            "original sole-added commit and exact admission " + str(i + 1))
    failed = values["original_failed_parent_receipt"]
    require(failed["module"] == old_c["sources"][3]["module"] == TARGETS[0]["module"]
        and failed["source"] == old_c["sources"][3]["source_identity"]
        and failed["source"]["git_blob"] == "cddd907dc1982ad2c5556136a6f52c22d66882cc"
        and failed["exact_source_utf8"] == old_c["sources"][3]["full_source_utf8"]
        and failed["source_after"] == failed["source"] and failed["invocations"] == 1
        and failed["status"] == failed["verification_status"] == "COMPILE_OR_INLINE_AUDIT_REJECTED"
        and set(failed["stages"]) == {"compile"} and failed["stages"]["compile"]["exit_code"] == -6
        and failed["stages"]["compile"]["wall_timeout"] is False
        and failed["stages"]["compile"]["stdout"] == ""
        and failed["stages"]["compile"]["stderr"] == "\nStack overflow detected. Aborting.\n"
        and "object" not in failed and failed["input_manifest"] == pins["original_manifest"]
        and failed["source_commit"] == old_head and failed["source_catalog"] == pins["original_source_catalog"]
        and failed["original_entry"]["binding"] == actual["rendered"]["files"][3]["binding"]
        and failed["original_entry"] == summary["targets"][3]["original_entry"],
        "measured original parent stack failure, without inferred proof location")
    for stream in ("stdout", "stderr"):
        checked(failed["stages"]["compile"][stream].encode(), failed["stages"]["compile"][stream + "_identity"],
            "Original consumed parent stream")
    require(values["parent_repair_peer"] == policy["fresh_repair_peer_record"]
        and policy["fresh_repair_peer_record"] is not None
        and pins["parent_repair_peer"] == SOURCE_REVIEW["fresh_repair"]["Root_peer"]
        and values["parent_repair_peer"]["status"] == "CLOSED_DISTINCT_SOURCE_REVIEW_NATIVE_PENDING"
        and values["parent_repair_peer"]["source"] == TARGETS[0]["source"]
        and values["parent_repair_peer"]["driver"] == CATALOG["sources"][0]["imported_audit_source_identity"],
        "actual closed distinct fresh source-peer record")
    delta = values["parent_repair_delta"]
    require(delta["basis"] == failed["source"] and delta["selected"] == TARGETS[0]["source"]
        and len(delta["spans"]) == 37, "exact measured thirty-seven-span repair")
    repaired = failed["exact_source_utf8"]
    for edit in delta["spans"]:
        require(repaired.count(edit["before"]) == 1, "unique exact old repair span")
        repaired = repaired.replace(edit["before"], edit["after"], 1)
    require(repaired == TARGETS[0]["source_utf8"]
        and CATALOG["sources"][0]["imported_audit_source_utf8"] == old_c["sources"][3]["imported_audit_source_utf8"]
        and CATALOG["sources"][0]["imports"] == old_c["sources"][3]["imports"],
        "complete repair, unchanged imports and full typed driver")
    validated = {}
    for contract in policy["source_contracts"]:
        oi, ci = contract["original_target_index"], contract["current_target_index"]
        require(oi in range(5, 10) and ci == oi - 3, "exact original-five to current-five index map")
        target, current = TARGETS[ci - 1], CATALOG["sources"][ci - 1]
        old_target, row = old_c["sources"][oi - 1], summary["targets"][oi - 1]
        source = target["source"]["git_blob"]
        binding = values["original_binding_" + str(oi)]
        saved = actual["rendered"]["files"][oi - 1]
        custody = values["original_creation_custody_" + str(oi)]
        require(custody == actual["original_successes"][oi - 1]
            and binding == saved["binding"]
            and pins["original_binding_" + str(oi)] == saved["content_identity"]
            and raw_values["original_binding_" + str(oi)].decode("utf-8") == saved["content_utf8"],
            "independent full held binding and creation custody " + str(oi))
        require(target["source"] == contract["source"] == old_target["source_identity"]
            and target["module"] == contract["module"] == old_target["module"]
            and target["source_utf8"] == old_target["full_source_utf8"]
            and target["imports"] == old_target["imports"]
            and target["audits"] == contract["ordered_audits"] == old_target["exact_ordered_audit_names"]
            and target["imported_audits"] == contract["ordered_imported_audits"] == old_target["exact_ordered_imported_audit_names"]
            and current["imported_type_bindings"] == old_target["imported_type_bindings"]
            and contract["imported_type_names"] == [b["qualified_name"] for b in old_target["imported_type_bindings"]]
            and current["imported_audit_source_identity"] == contract["imported_type_driver"]
                == old_target["imported_audit_source_identity"]
            and current["imported_audit_source_utf8"] == old_target["imported_audit_source_utf8"]
            and current["diagnostics"] == old_target["diagnostics"],
            "literal unchanged held source, diagnostics and complete driver " + str(oi))
        require(row == contract["original_summary_row"] and len(row) == 13
            and row["module"] == target["module"] and row["source"] == target["source"]
            and row["status"] == contract["original_status"] == "UNENTERED_BLOCKED"
            and row["invocations"] == contract["original_native_entries"] == 0
            and row["original_entry"] is contract["original_entry"] is None
            and row["verification_status"] is None and row["blocked_by"] == contract["original_blocked_by"]
            and row["record_path"] == contract["original_summary_record"]
            and row["verification_scope"] == old_target["verification_scope"]
            and row["proof_claim"] == old_target["proof_claim"]
            and row["expected_public_theorem_audits"] == len(old_target["exact_ordered_audit_names"])
            and row["expected_imported_axiom_reports"] == len(old_target["exact_ordered_imported_audit_names"])
            and row["expected_existing_api_type_checks"] == old_target["imported_type_check_names"],
            "complete thirteen-field original zero-entry summary " + str(oi))
        adopted = adoption["unentered"][oi - 5]
        require(adopted == contract["Root_adoption_outcome"] and len(adopted) == 5
            and adopted == {"module": row["module"], "source": row["source"], "invocations": 0,
                            "status": "UNENTERED_BLOCKED", "blocked_by": row["blocked_by"]},
            "separate five-field Root adoption, never the thirteen-field summary " + str(oi))
        require(contract["original_global_path"] == saved["path"] == GLOBAL_ENTRY_PREFIX + "/" + source + ".json"
            and contract["original_binding_identity"] == saved["content_identity"]
            and contract["original_binding_commit"] == custody["full_creation_commit"]["sha"]
            and contract["current_continuation_path"] == CONTINUATION_PREFIX + "/" + source + ".json"
            and contract["recursive_continuation"] is False
            and contract["original_dependency_plan"] == binding["direct_project_dependency_plan"] == original_plans[oi - 1]
            and contract["current_parent_is_continued"] is (ci > 2),
            "preserved original global file and sole new first-continuation path " + str(oi))
        current_plan = direct_dependency_plan(target)
        parent = TARGETS[ci - 2]
        expected_plan = [{"kind": "PLANNED_EARLIER_FRESH_TARGET", "module": parent["module"],
            "source": parent["source"], "target_index": ci - 1, "ordered_audits": parent["audits"],
            "verification_scope": parent["verification_scope"], "required_status": "REQUIRE_FULL_PASS",
            "object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"}]
        require(current_plan == contract["current_dependency_plan"] == expected_plan,
            "same-run full-parent dependency before first entry " + str(oi))
        repair = contract["ancestor_repair"]
        require(repair["source"] == TARGETS[0]["source"] and repair["old_rejected_source"] == failed["source"]
            and repair["original_failed_receipt"] == pins["original_failed_parent_receipt"]
            and repair["delta"] == pins["parent_repair_delta"] and repair["repair_author"] == pins["parent_repair_author"]
            and repair["repair_peer"] == pins["parent_repair_peer"],
            "same reviewed repaired ancestor for every unchanged descendant " + str(oi))
        require(repair["original_driver"] == old_c["sources"][3]["imported_audit_source_identity"]
            and repair["current_driver"] == CATALOG["sources"][0]["imported_audit_source_identity"]
            and repair["immediate_parent_repaired"] is (ci == 2)
            and repair["old_selected_ancestor_index"] == 4 and repair["current_selected_ancestor_index"] == 1,
            "fresh ancestor repair without relabeling later held parents as failed " + str(oi))
        args, response, commit = custody["arguments"], custody["original_response"], custody["full_creation_commit"]
        authority = {
            "schema": "FFBA_PRESERVED_INFRASTRUCTURE_ZERO_ENTRY_AUTHORITY_V1",
            "source": target["source"], "module": target["module"], "ordered_audits": target["audits"],
            "original_run_id": old_run, "original_job_id": old_job, "original_head": old_head,
            "original_binding_path": contract["original_global_path"],
            "original_binding_identity": pins["original_binding_" + str(oi)],
            "original_binding_commit": contract["original_binding_commit"],
            "original_binding": binding, "original_create_file_arguments": args, "original_create_file_response": response,
            "original_single_added_file_commit": {"sha": commit["sha"], "parents": [p["sha"] for p in commit["parents"]],
                "file": {k: commit["files"][0][k] for k in ("filename", "status", "sha")}},
            "original_commit_verification_provenance": {
                "kind": "ORIGINAL_COMPLETE_CREATE_FILE_COMMIT_CAPTURE", "container": pins["original_creation_custody_" + str(oi)],
                "original_create_file_success_container": pins["original_creation_custody_" + str(oi)]},
            "original_owner_admission": {"status": "ACCEPTED_ORIGINAL_NINE_SOURCE_ADMISSION",
                "parsed_raw_block": admission, "original_actual_authority": pins["original_actual_authority"]},
            "original_summary_record": contract["original_summary_record"], "original_summary_row": row,
            "original_native_entries": 0, "zero_entry_evidence": pins,
            "zero_entry_control_flow": "EXACT_ORIGINAL_BLOCKED_ROW_PRECEDES_CHECK_TARGET_RESERVATION_AND_POPEN",
            "original_binding_run_id_preserved_as_string": True, "original_failure_status_preserved": True,
            "current_dependency_plan": current_plan, "recursive_continuation": False}
        require(len(authority) == 25, "literal twenty-five-field continuation authority")
        require(source not in validated, "unique held source authority")
        validated[source] = authority
    require(set(validated) == set(CONTINUED_SOURCES), "exact five returned continuation authorities")
    ZERO_ENTRY_AUTHORITIES.clear()
    ZERO_ENTRY_AUTHORITIES.update(validated)
    write_json("original_zero_entry/validated_authorities.json", validated)
    return validated

