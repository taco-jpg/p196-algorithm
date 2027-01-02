def validate_observation_original_evidence():
    """Read only saved originals; no old Actions/log/archive endpoint is used."""
    def need(ok, label):
        if not ok:
            raise RuntimeError("Observation original first-entry evidence: " + label)
    policy, pins = ZERO_ENTRY_POLICY, ZERO_ENTRY_POLICY["pins"]
    d = {name: pinned_json(pins[name], "Exact saved Observation " + name)[0]
         for name in policy["runtime_evidence_names"]}
    old_m, old_c, old_p = d["original_manifest"], d["original_source_catalog"], d["original_provider_catalog"]
    summary, adoption, terminal = d["terminal_summary"], d["adoption"], d["terminal_metadata"]
    actual, receipt = d["original_actual_authority"], d["original_parent_receipt"]
    run, jobs, artifacts = terminal["run"], terminal["jobs"], terminal["artifacts"]
    for name, value in (("run", run), ("jobs", jobs), ("artifacts", artifacts)):
        response = terminal[name + "_supported_response"]
        need(response["isError"] is False
             and json.loads(response["structuredContent"]["content"]) == value,
             "complete terminal supported response: " + name)
    need(terminal["original_job_logs_refetched"] is False
         and str(terminal["run_id"]) == policy["original_run_id"]
         and terminal["job_id"] == policy["original_job_id"]
         and str(run["id"]) == policy["original_run_id"] and run["run_attempt"] == 1
         and run["head_sha"] == policy["original_head"] and run["status"] == "completed"
         and run["conclusion"] == "failure" and run["event"] == "push"
         and run["head_branch"] == BRANCH and run["repository"]["full_name"] == REPO
         and run["workflow_id"] == policy["original_workflow_id"]
         and run["path"] == policy["original_workflow_path"],
         "actual completed original run")
    need(jobs["total_count"] == len(jobs["jobs"]) == 1, "one exact original terminal job")
    job = jobs["jobs"][0]
    need(job["id"] == policy["original_job_id"] and str(job["run_id"]) == policy["original_run_id"]
         and job["head_sha"] == policy["original_head"] and job["name"] == policy["original_job_name"]
         and job["status"] == "completed" and job["conclusion"] == "failure",
         "actual completed original job")
    need(old_m["status"] == "ROOT_FROZEN_FOR_ONE_EXECUTION"
         and old_m["repository"] == REPO and old_m["branch"] == BRANCH
         and old_m["controller_identity"] == pins["original_controller"]
         and old_m["source_catalog"] == pins["original_source_catalog"]
         and old_m["provider_catalog"] == pins["original_provider_catalog"]
         and old_m["owner_anchor"] == policy["original_owner_anchor"]
         and old_m["claim_marker"] == policy["original_claim_marker"]
         and old_m["workflow_path"] == policy["original_workflow_path"]
         and old_m["workflow_job_name"] == policy["original_job_name"]
         and old_m["limits"] == PINNED_LIMITS and old_m["runtime"] == PINNED_RUNTIME
         and old_m["checker"] == PINNED_CHECKER and old_m["allowed_axioms"] == M["allowed_axioms"],
         "exact frozen original runtime, owner and catalog authority")
    need(len(old_c["sources"]) == old_c["source_count"] == 3
         and old_c["copied_context_count"] == old_p["count"] == 9
         and old_p["required_union"] == 9 and old_p["unused_providers"] == 0
         and old_p["donors"] == [] and old_p == PROVIDERS
         and M["provider_catalog"] == pins["original_provider_catalog"],
         "literal nine-copy context, without a new provider")
    need(summary["run_id"] == policy["original_run_id"] and summary["head"] == policy["original_head"]
         and summary["branch"] == BRANCH and summary["status"] == "COMPLETE_WITH_REJECTIONS_OR_UNENTERED"
         and len(summary["targets"]) == 3
         and [r["status"] for r in summary["targets"]] == policy["original_terminal_statuses"]
         and [r["invocations"] for r in summary["targets"]] == [1, 0, 0]
         and summary["accepted_provider_compiles"] == summary["accepted_provider_replays"] == 0
         and summary["repository_api_mutations"] == summary["repository_checkpoint_operations"] == 0
         and summary["source_entry_claims_for_blocked_targets"] == 0
         and summary["usable_provider_count"] == 9 and summary["p196_impossibility_claims"] == 0,
         "actual original one-rejected/two-blocked terminal vector")
    need(adoption["schema"] == "P196_OBSERVATION_PREFIX_THREE_ROOT_ACTUAL_REJECTION_REVIEW_V1"
         and adoption["status"] == "EXACT_COMPILE_FAILURE_PRESERVED"
         and str(adoption["run"]) == policy["original_run_id"] and adoption["job"] == policy["original_job_id"]
         and adoption["head"] == policy["original_head"] and adoption["receipt"] == pins["original_parent_receipt"]
         and adoption["summary"] == pins["terminal_summary"]
         and adoption["source"] == old_c["sources"][0]["source_identity"]
         and adoption["established_mathematical_results"] == 0
         and adoption["blocked_unentered"] == [
             {"module": r["module"], "source": r["source"], "invocations": 0, "original_entry": None}
             for r in summary["targets"][1:]],
         "Root adoption joins its own blocked-entry schema, separately from full summary rows")
    need(actual["frozen_manifest"] == pins["original_manifest"]
         and actual["source_catalog"] == pins["original_source_catalog"]
         and actual["provider_catalog"] == pins["original_provider_catalog"]
         and actual["run"]["id"] == run["id"] and actual["run"]["run_attempt"] == 1
         and actual["run"]["head_sha"] == policy["original_head"]
         and actual["run"]["workflow_id"] == policy["original_workflow_id"]
         and actual["jobs"]["jobs"][0]["id"] == job["id"]
         and actual["probe"]["id"] == policy["original_probe_artifact"]
         and actual["context"]["id"] == policy["original_context_artifact"],
         "complete original admission capture belongs to the same run")
    admission = actual["rendered"]["admission"]
    raw_admission = actual["rendered"]["raw_admission"]
    checked(raw_admission.encode(), pins["original_raw_admission"], "Original delimiter-bearing raw admission")
    need(set(admission) == {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "entries"}
         and admission["schema"] == policy["original_admission_schema"]
         and admission["repository"] == REPO and type(admission["run_id"]) is str
         and admission["run_id"] == policy["original_run_id"] and type(admission["run_attempt"]) is int
         and admission["run_attempt"] == 1 and admission["head"] == policy["original_head"]
         and admission["manifest"] == pins["original_manifest"] and len(admission["entries"]) == 3
         and raw_admission.count(policy["original_admission_begin"]) == 1
         and raw_admission.count(policy["original_admission_end"]) == 1
         and raw_admission.index(policy["original_admission_begin"]) < raw_admission.index(policy["original_admission_end"])
         and json.loads(raw_admission.split(policy["original_admission_begin"], 1)[1]
                        .split(policy["original_admission_end"], 1)[0].strip()) == admission
         and len(actual["rendered"]["files"]) == len(actual["original_successes"]) == 3,
         "accepted original three-success seven-field admission")
    providers = {r["module"]: r for r in old_p["accepted_pairs"] + old_p["compiled_proof_providers"]}
    old_rows = old_c["sources"]
    binding_map = {}
    for index, old_target in enumerate(old_rows, 1):
        custody = d["original_creation_custody_" + str(index)]
        args, response, commit = custody["arguments"], custody["original_response"], custody["full_creation_commit"]
        binding, identity = custody["binding"], custody["binding_identity"]
        need(identity == pins["original_binding_" + str(index)]
             and custody["tool"] == "mcp__codex_apps__github_create_file"
             and custody["source_git_blob"] == old_target["source_identity"]["git_blob"]
             and set(args) == {"repository_full_name", "branch", "path", "message", "content"}
             and args["repository_full_name"] == REPO and args["branch"] == BRANCH
             and args["path"] == GLOBAL_ENTRY_PREFIX + "/" + old_target["source_identity"]["git_blob"] + ".json"
             and type(args["content"]) is str and json.loads(args["content"]) == binding,
             "exact original supported create arguments: " + str(index))
        checked(args["content"].encode(), identity, "Original full binding " + str(index))
        readback = custody["full_file_readback"]
        payload = readback["structuredContent"]
        need(readback["isError"] is False and payload["encoding"] == "utf-8"
             and payload["content"] == args["content"] and payload["sha"] == identity["git_blob"]
             and response["isError"] is False and set(response["structuredContent"]) == {"commit_sha"}
             and response["structuredContent"]["commit_sha"] == commit["sha"]
             and len(commit["parents"]) == 1 and commit["parents"][0]["sha"] == custody["absence_head"]
             and len(commit["files"]) == 1
             and {k: commit["files"][0][k] for k in ("filename", "status", "sha")} ==
                 {"filename": args["path"], "status": "added", "sha": identity["git_blob"]},
             "complete original create success, sole-added commit and physical UTF8 readback: " + str(index))
        plan = []
        for module in old_target["imports"]:
            if not module.startswith("P196."):
                continue
            if module in providers:
                provider = providers[module]
                plan.append({"kind": "COPIED_EXACT_PROVIDER", "module": module,
                             "source": provider["source"], "object": provider["object"]})
            else:
                matches = [(i + 1, r) for i, r in enumerate(old_rows[:index - 1]) if r["module"] == module]
                need(len(matches) == 1, "original direct earlier-parent uniqueness")
                parent_index, parent = matches[0]
                plan.append({"kind": "PLANNED_EARLIER_FRESH_TARGET", "module": module,
                             "source": parent["source_identity"], "target_index": parent_index,
                             "ordered_audits": parent["exact_ordered_audit_names"],
                             "verification_scope": parent["verification_scope"], "required_status": "REQUIRE_FULL_PASS",
                             "object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"})
        expected = {
            "schema": policy["original_binding_schema"], "status": "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",
            "repository": REPO, "branch": BRANCH, "run_id": policy["original_run_id"], "run_attempt": 1,
            "head": policy["original_head"], "workflow_id": policy["original_workflow_id"],
            "workflow_path": policy["original_workflow_path"], "job_id": policy["original_job_id"],
            "job_name": policy["original_job_name"], "owner_anchor": policy["original_owner_anchor"],
            "claim_marker": policy["original_claim_marker"], "manifest": pins["original_manifest"],
            "controller": pins["original_controller"], "source_catalog": pins["original_source_catalog"],
            "provider_catalog": pins["original_provider_catalog"], "module": old_target["module"],
            "source": old_target["source_identity"], "ordered_audits": old_target["exact_ordered_audit_names"],
            "verification_scope": old_target["verification_scope"], "proof_claim": old_target["proof_claim"],
            "max_original_compiler_entries": 1, "probe_artifact": policy["original_probe_artifact"],
            "initial_context_artifact": policy["original_context_artifact"], "direct_project_dependency_plan": plan,
            "fresh_dependency_policy": "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",
            "excluded_prior_sources": old_m["excluded_prior_source_ids"],
            "prior_http403_not_resolved_or_retried": True, "root_create_only_file_required": True,
            "global_entry_path": args["path"]}
        need(len(expected) == 31 and binding == expected and type(binding["run_id"]) is str
             and type(binding["run_attempt"]) is int, "complete original thirty-one-field binding: " + str(index))
        original_file = actual["rendered"]["files"][index - 1]
        success = actual["original_successes"][index - 1]
        entry = admission["entries"][index - 1]
        need(original_file["target_index"] == index and original_file["path"] == args["path"]
             and original_file["binding"] == binding and original_file["content_utf8"] == args["content"]
             and original_file["content_identity"] == identity
             and success["tool"] == custody["tool"] and success["source_git_blob"] == custody["source_git_blob"]
             and success["arguments"] == args and success["original_response"] == response
             and success["full_creation_commit"] == commit
             and entry == {"source_git_blob": old_target["source_identity"]["git_blob"],
                           "tool": "mcp__codex_apps__github_create_file",
                           "request": {"repository_full_name": REPO, "branch": BRANCH, "path": args["path"],
                                       "content_identity": identity, "sha_argument_supplied": False},
                           "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED",
                           "response": {"commit_sha": commit["sha"]}},
             "complete original rendered binding/admission/create capture joins: " + str(index))
        row = summary["targets"][index - 1]
        need(row["module"] == old_target["module"] and row["source"] == old_target["source_identity"]
             and row["record_path"] == "targets/target" + str(index).zfill(3) + ".json"
             and row["verification_scope"] == old_target["verification_scope"]
             and row["proof_claim"] == old_target["proof_claim"]
             and row["expected_public_theorem_audits"] == row["expected_imported_axiom_reports"] == 0
             and row["expected_existing_api_type_checks"] == old_target["imported_type_check_names"],
             "complete original source/summary/type associations: " + str(index))
        if index > 1:
            need(row["status"] == "UNENTERED_BLOCKED" and type(row["invocations"]) is int
                 and row["invocations"] == 0 and row["original_entry"] is None
                 and row["verification_status"] is None and row["blocked_by"] == old_target["imports"],
                 "actual held row is blocked with zero invocations and null entry: " + str(index))
        binding_map[old_target["source_identity"]["git_blob"]] = commit["sha"]
        d["original_binding_" + str(index)] = binding
    need(summary["root_bindings"] == binding_map, "all three original creations remain held")
    failed = old_rows[0]
    need(receipt["source"] == failed["source_identity"] and receipt["module"] == failed["module"]
         and receipt["exact_source_utf8"] == failed["full_source_utf8"] and receipt["imports"] == failed["imports"]
         and receipt["source_catalog"] == pins["original_source_catalog"] and receipt["source_catalog_index"] == 0
         and receipt["input_manifest"] == pins["original_manifest"] and receipt["source_commit"] == policy["original_head"]
         and receipt["invocations"] == 1 and set(receipt["stages"]) == {"compile"}
         and receipt["status"] == receipt["verification_status"] == "COMPILE_OR_INLINE_AUDIT_REJECTED"
         and receipt["stages"]["compile"]["exit_code"] == 1 and receipt["stages"]["compile"]["wall_timeout"] is False
         and receipt["stages"]["compile"]["elapsed_seconds"] == adoption["compiler"]["seconds"]
         and receipt.get("object") is None and receipt.get("captured_object") is None
         and receipt["original_entry"] == summary["targets"][0]["original_entry"]
         and receipt["original_entry"]["binding"] == d["original_binding_1"]
         and receipt["original_entry"]["source_invocations"] == 0
         and receipt["source_entry_claim_created"] is True and receipt["source_entry_claim_created_by_runner"] is False
         and receipt["root_original_binding_validated"] is True and receipt["local_exclusive_intent_created"] is True
         and receipt["accepted_provider_compiles"] == receipt["accepted_provider_replays"] == 0
         and receipt["provider_source_objects_unchanged"] is True,
         "one actual failed original Part01 compile, with no object or checker")
    need(artifacts["total_count"] == len(artifacts["artifacts"]) == 6, "complete six-artifact terminal inventory")
    for key in ("compile_carrier", "final_carrier"):
        carrier = receipt[key]
        matches = [x for x in artifacts["artifacts"] if x["id"] == carrier["artifact_id"]]
        need(len(matches) == 1, "unique original compiler/result artifact")
        artifact = matches[0]
        need(carrier["run"] == policy["original_run_id"] and carrier["head"] == policy["original_head"]
             and carrier["immutable_overwrite"] is False and carrier["transport"]["exit_code"] == 0
             and carrier["transport"]["wall_timeout"] is False and carrier["transport"]["package"] == carrier["package"]
             and artifact["name"] == carrier["artifact_name"]
             and artifact["size_in_bytes"] == carrier["outer_archive"]["bytes"]
             and artifact["digest"] == "sha256:" + carrier["outer_archive"]["sha256"]
             and str(artifact["workflow_run"]["id"]) == policy["original_run_id"]
             and artifact["workflow_run"]["head_sha"] == policy["original_head"],
             "exact preserved original artifact, metadata only: " + key)
    d["original_admission_parsed"] = admission
    return d


def validate_zero_entry_evidence():
    """Two original blocked sources; Part03's current parent is continued Part02."""
    def need(ok, label):
        if not ok:
            raise RuntimeError("Observation two original first continuations: " + label)
    policy, pins = ZERO_ENTRY_POLICY, ZERO_ENTRY_POLICY["pins"]
    d = validate_observation_original_evidence()
    need(M["zero_entry_continuation_policy"] == policy
         and M["zero_entry_continuation_policy_identity"] == ZERO_ENTRY_POLICY_PIN
         and M["global_source_entry_prefix"] == GLOBAL_ENTRY_PREFIX == policy["global_entry_prefix"]
         and M["global_continuation_entry_prefix"] == CONTINUATION_ENTRY_PREFIX == policy["continuation_entry_prefix"]
         and M["source_catalog"] == policy["current_source_catalog"]
         and M["provider_catalog"] == policy["current_copy_base"] == pins["original_provider_catalog"]
         and policy["maximum_continuation_claims_per_source"] == policy["maximum_total_compiler_entries_per_source"] == 1
         and policy["recursive_continuation"] is False and policy["old_run_retry"] is False
         and policy["old_global_file_overwrites"] is False,
         "exact bounded nonrecursive continuation policy")
    need(len(TARGETS) == 3 and tuple(t["source"]["git_blob"] for t in TARGETS) == TARGET_SOURCES
         and CONTINUED_SOURCES == frozenset(TARGET_SOURCES[1:])
         and policy["continued_target_indices"] == [2, 3] and policy["fresh_target_indices"] == [1]
         and [t["entry_kind"] for t in TARGETS] ==
             ["FRESH_ORIGINAL_FIRST_COMPILATION", "ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION",
              "ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"]
         and len(policy["source_contracts"]) == 2
         and CATALOG["selected_target_dependencies"] == policy["current_same_run_edges"],
         "one exact fresh source and two exact held first continuations")
    old_rows, fresh, delta = d["original_source_catalog"]["sources"], TARGETS[0], d["parent_repair_delta"]
    need(delta["old_source"] == old_rows[0]["source_identity"]
         and delta["new_source"] == fresh["source"]
         and delta["actual_error_authority"] == pins["original_parent_receipt"]
         and len(delta["edits"]) == 2 and delta["all_other_source_bytes_literal"] is True
         and delta["public_interfaces_unchanged"] is True
         and fresh["predecessor"]["source"] == old_rows[0]["source_identity"]
         and fresh["predecessor"]["receipt"] == pins["original_parent_receipt"]
         and fresh["predecessor"]["Root_adoption"] == pins["adoption"]
         and fresh["predecessor"]["historical_source_basis"] == old_rows[0]["predecessor"]
         and fresh["source"]["git_blob"] in TARGET_SOURCES
         and old_rows[0]["source_identity"]["git_blob"] in EXCLUDED_PRIOR_SOURCES,
         "fresh measured two-bound ancestor repair, old failed source excluded")
    forward, inverse = old_rows[0]["full_source_utf8"], fresh["full_source_utf8"]
    for span in delta["edits"]:
        need(forward.count(span["old"]) == 1 and inverse.count(span["new"]) == 1,
             "exact unique two-bound proof span")
        forward = forward.replace(span["old"], span["new"], 1)
    for span in reversed(delta["edits"]):
        inverse = inverse.replace(span["new"], span["old"], 1)
    need(forward == fresh["full_source_utf8"] and inverse == old_rows[0]["full_source_utf8"]
         and fresh["imports"] == old_rows[0]["imports"]
         and fresh["exact_ordered_audit_names"] == old_rows[0]["exact_ordered_audit_names"] == []
         and fresh["imported_audit_source_identity"] == old_rows[0]["imported_audit_source_identity"]
         and fresh["imported_audit_source_utf8"] == old_rows[0]["imported_audit_source_utf8"],
         "actual inverse repair and unchanged full imported type driver")
    validated = {}
    for contract in policy["source_contracts"]:
        index = contract["current_target_index"]
        need(index in (2, 3) and contract["original_target_index"] == index,
             "held original/current index retained")
        target, old_target = TARGETS[index - 1], old_rows[index - 1]
        parent, old_parent = TARGETS[index - 2], old_rows[index - 2]
        binding = d["original_binding_" + str(index)]
        custody = d["original_creation_custody_" + str(index)]
        row = d["terminal_summary"]["targets"][index - 1]
        need(contract["source"] == target["source"] == old_target["source_identity"]
             and contract["module"] == target["module"] == old_target["module"]
             and contract["ordered_audits"] == target["audits"] == old_target["exact_ordered_audit_names"] == []
             and target["full_source_utf8"] == old_target["full_source_utf8"]
             and target["imports"] == old_target["imports"]
             and target["verification_scope"] == old_target["verification_scope"]
             and target["proof_claim"] == old_target["proof_claim"]
             and target["predecessor"] == old_target["predecessor"]
             and contract["imported_type_names"] == target["imported_type_check_names"] == old_target["imported_type_check_names"]
             and len(contract["imported_type_names"]) == (72 if index == 2 else 1)
             and contract["imported_type_driver"] == target["imported_audit_source_identity"] == old_target["imported_audit_source_identity"]
             and target["imported_audit_source_utf8"] == old_target["imported_audit_source_utf8"],
             "byte-literal held source/imports/types/provenance: " + str(index))
        need(target["original_catalog_sequence"] is None and target["original_zero_entry"] == {
             "original_target_index": index, "original_zero_based_index": index - 1,
             "original_status": "UNENTERED_BLOCKED", "original_invocations": 0,
             "original_entry": None, "original_binding": pins["original_binding_" + str(index)]}
             and contract["original_status"] == row["status"] == "UNENTERED_BLOCKED"
             and contract["original_native_entries"] == row["invocations"] == 0
             and contract["original_entry"] is None and row["original_entry"] is None
             and contract["original_binding_identity"] == pins["original_binding_" + str(index)] == custody["binding_identity"]
             and contract["original_binding_commit"] == custody["full_creation_commit"]["sha"]
             and contract["original_summary_record"] == row["record_path"]
             and contract["original_global_path"] == binding["global_entry_path"]
             and contract["current_continuation_path"] == CONTINUATION_ENTRY_PREFIX + "/" + target["source"]["git_blob"] + ".json",
             "exact held zero-entry record and sole new continuation path: " + str(index))
        current_plan = direct_dependency_plan(target)
        need(current_plan == contract["current_dependency_plan"]
             and binding["direct_project_dependency_plan"] == contract["original_dependency_plan"]
             and len(current_plan) == len(contract["original_dependency_plan"]) == 1
             and current_plan[0]["kind"] == "PLANNED_EARLIER_FRESH_TARGET"
             and current_plan[0]["module"] == parent["module"] == old_parent["module"]
             and current_plan[0]["source"] == parent["source"]
             and current_plan[0]["target_index"] == index - 1
             and contract["original_dependency_plan"][0]["source"] == old_parent["source_identity"]
             and contract["original_dependency_plan"][0]["target_index"] == index - 1
             and current_plan[0]["ordered_audits"] == parent["audits"] == []
             and current_plan[0]["required_status"] == "REQUIRE_FULL_PASS"
             and current_plan[0]["object_resolution"] == "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"
             and contract["original_direct_parent_status"] == d["terminal_summary"]["targets"][index - 2]["status"]
             and contract["current_parent_is_continued"] == (index == 3)
             and (current_plan != contract["original_dependency_plan"] if index == 2
                  else current_plan == contract["original_dependency_plan"]),
             "truthful immediate-parent lineage and same-run full-PASS plan: " + str(index))
        repair = contract["ancestor_repair"]
        need(repair["source"] == fresh["source"] and repair["old_rejected_source"] == old_rows[0]["source_identity"]
             and repair["original_failed_receipt"] == pins["original_parent_receipt"]
             and repair["delta"] == pins["parent_repair_delta"] and repair["same_public_headers_imports_audits"] is True
             and repair["unchanged_imported_type_driver"] == fresh["imported_audit_source_identity"]
             and repair["repair_peer"] == OBSERVATION_REPAIR_PEER_PIN,
             "same exact repaired ancestor for direct and transitive continuation")
        args, response, commit = custody["arguments"], custody["original_response"], custody["full_creation_commit"]
        authority = {
            "schema": "FFBA_PRESERVED_INFRASTRUCTURE_ZERO_ENTRY_AUTHORITY_V1",
            "source": target["source"], "module": target["module"], "ordered_audits": target["audits"],
            "original_run_id": policy["original_run_id"], "original_job_id": policy["original_job_id"],
            "original_head": policy["original_head"],
            "original_binding_path": contract["original_global_path"],
            "original_binding_identity": pins["original_binding_" + str(index)], "original_binding_commit": contract["original_binding_commit"],
            "original_binding": binding, "original_create_file_arguments": args, "original_create_file_response": response,
            "original_single_added_file_commit": {
                "sha": commit["sha"], "parents": [p["sha"] for p in commit["parents"]],
                "file": {k: commit["files"][0][k] for k in ("filename", "status", "sha")}},
            "original_commit_verification_provenance": {
                "kind": "ORIGINAL_COMPLETE_CREATE_FILE_COMMIT_CAPTURE", "container": pins["original_creation_custody_" + str(index)],
                "original_create_file_success_container": pins["original_creation_custody_" + str(index)]},
            "original_owner_admission": {
                "status": "ACCEPTED_BY_ORIGINAL_RUN", "complete_original_admission": d["original_admission_parsed"],
                "original_authority_container": pins["original_actual_authority"],
                "original_raw_admission": pins["original_raw_admission"],
                "original_owner_anchor": policy["original_owner_anchor"],
                "accepted_root_bindings": d["terminal_summary"]["root_bindings"]},
            "original_summary_record": contract["original_summary_record"], "original_summary_row": row,
            "original_native_entries": 0, "zero_entry_evidence": pins,
            "zero_entry_control_flow": "EXACT_ORIGINAL_SEQUENTIAL_RUN_COHORT_PART01_REJECTED_PART02_AND_PART03_BLOCKED",
            "original_binding_run_id_preserved_as_string": True, "original_failure_status_preserved": True,
            "current_dependency_plan": current_plan, "recursive_continuation": False}
        need(len(authority) == 25, "literal twenty-five-field returned authority")
        validated[target["source"]["git_blob"]] = authority
    need(set(validated) == set(CONTINUED_SOURCES), "exact two held-source authority map")
    ZERO_ENTRY_AUTHORITIES.clear()
    ZERO_ENTRY_AUTHORITIES.update(validated)
    write_json("original_zero_entry/validated_authorities.json", validated)
    return validated

