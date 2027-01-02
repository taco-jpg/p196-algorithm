def validate_zero_entry_evidence():
    global ZERO_ENTRY_CONTROLLER_BYTES
    def same(a, b):
        return json.dumps(a, sort_keys=True, separators=(",", ":")) == json.dumps(b, sort_keys=True, separators=(",", ":"))
    def require(value, message):
        if not value:
            raise RuntimeError("Keyed parent TWO first continuation: " + message)
    policy = ZERO_ENTRY_POLICY
    require(ZERO_ENTRY_POLICY_PIN == {"bytes":36408,"sha256":"3651874c2d308e6957654d9ac642924e51545c60dde9cceee084a3654f9d6dab","git_blob":"072a6749e60c12f423c00e7113d69bbb3c37a0f1"}, "selected policy identity changed")
    reviewed, _ = pinned_json(ZERO_ENTRY_POLICY_PIN, "Reviewed b87 first-continuation policy")
    require(same(policy, reviewed) and same(policy, M["zero_entry_continuation_policy"]), "complete reviewed policy changed")
    pins = policy["pins"]
    require(set(pins) == {"original_controller", "original_manifest", "original_source_catalog",
        "original_provider_catalog", "terminal_summary", "terminal_metadata", "original_actual_authority",
        "adoption", "original_parent_receipt", "metadata_peer", "original_creation_custody_4",
        "original_binding_4", "original_raw_admission", "original_admission_parsed"},
        "all fourteen original inputs are mandatory")
    values, raw_values = {}, {}
    for name, pin in pins.items():
        if name == "original_controller":
            if ZERO_ENTRY_CONTROLLER_BYTES is None:
                ZERO_ENTRY_CONTROLLER_BYTES = blob(pin["git_blob"])
            raw = ZERO_ENTRY_CONTROLLER_BYTES
            checked(raw, pin, name)
        elif name == "original_raw_admission":
            if pin["git_blob"] not in RECEIPT_CACHE:
                raw = blob(pin["git_blob"])
                checked(raw, pin, name)
                RECEIPT_CACHE[pin["git_blob"]] = (None, raw)
            _, raw = RECEIPT_CACHE[pin["git_blob"]]
            checked(raw, pin, name)
        else:
            value, raw = pinned_json(pin, "Original b87 first-continuation " + name)
            values[name] = value
        raw_values[name] = raw
    old_run, old_job, old_head = "53283685511", 165011984683, "55fa76a2556c709dba96e6b2e8afb466269c87b0"
    source_ids = ("b87bf2295d6699bb25c02b38ec8797bf7e65a0c7", "aecf4ae822a0ea138b69edf5a200a7fd7faf906f")
    old_ids = ("08a08efcb18dd68cc75d03d783bac603433e2f53", "f66276ad5134aef8292251d85c426f079b8e161d",
        "b832173d2245d747840f2706c2589c1295170d18", source_ids[0])
    require(type(policy["original_run_id"]) is str and policy["original_run_id"] == old_run
        and type(policy["original_job_id"]) is int and policy["original_job_id"] == old_job
        and policy["original_head"] == old_head and tuple(TARGET_SOURCES) == source_ids
        and tuple(CONTINUED_SOURCES) == (source_ids[0],)
        and len(TARGETS) == len(TARGET_SPECS) == len(CATALOG["sources"]) == 2
        and len(policy["source_contracts"]) == 1, "exact two-source selection")
    require(policy["maximum_continuation_claims_per_source"] == 1
        and policy["maximum_total_compiler_entries_per_source"] == 1
        and policy["recursive_continuation"] is False and policy["old_run_retry"] is False
        and policy["old_global_file_overwrites"] == 0 and policy["original_admission_accepted"] is True
        and policy["original_admission_failure"] is None and policy["fresh_target_indices"] == [2]
        and policy["continued_target_indices"] == [1] and policy["no_new_native_authority"] is True,
        "one-time first-continuation boundary")
    require(GLOBAL_ENTRY_PREFIX == policy["global_entry_prefix"]
        and CONTINUATION_PREFIX == CONTINUATION_ENTRY_PREFIX == policy["continuation_entry_prefix"],
        "global and continuation paths")
    original, old_catalog = values["original_manifest"], values["original_source_catalog"]
    old_providers, summary = values["original_provider_catalog"], values["terminal_summary"]
    terminal, adoption = values["terminal_metadata"], values["adoption"]
    actual, admission = values["original_actual_authority"], values["original_admission_parsed"]
    require(original["status"] == "ROOT_FROZEN_FOR_ONE_EXECUTION"
        and same(original["controller_identity"], pins["original_controller"])
        and same(original["source_catalog"], pins["original_source_catalog"])
        and same(original["provider_catalog"], pins["original_provider_catalog"])
        and same(original["runtime"], M["runtime"]) and same(original["checker"], M["checker"])
        and same(original["limits"], PINNED_LIMITS) and same(PINNED_LIMITS, M["limits"])
        and same(PINNED_LIMITS, {"address_space_bytes":8589934592,"per_process_seconds":1200,"threads":1})
        and same(original["standard_object_catalog"], M["standard_object_catalog"])
        and original["workflow_path"] == policy["original_workflow_path"]
        and original["workflow_job_name"] == policy["original_job_name"]
        and original["owner_anchor"] == policy["original_owner_anchor"] == 8302706624
        and M["owner_anchor"] == 8302706624 and original["claim_marker"] == policy["original_claim_marker"]
        and old_catalog["source_count"] == len(old_catalog["sources"]) == 4,
        "original runtime and authority remain literal")
    require(same(M["source_catalog"], policy["current_source_catalog"])
        and same(M["provider_catalog"], policy["current_copy_base"])
        and CATALOG["source_count"] == 2 and CATALOG["copied_context_count"] == 24
        and CATALOG["actual_selected_required_union"] == 24 and CATALOG["retained_unused_providers"] == 0
        and CATALOG["audit_vector"] == [5, 3] and CATALOG["full_imported_type_vector"] == [6, 4]
        and policy["current_context_count"] == policy["current_required_count"] == 24
        and policy["current_unused_count"] == policy["current_donor_count"] == 0
        and same(CATALOG["selected_target_dependencies"], policy["current_same_run_edges"])
        and [(e["consumer_index"], e["provider_index"]) for e in policy["current_same_run_edges"]] == [(2, 1)]
        and all(e["source"]["git_blob"] == source_ids[0] and e["required_status"] == "REQUIRE_FULL_PASS"
                for e in policy["current_same_run_edges"]), "current exact graph")
    old_rows = old_providers["accepted_pairs"] + old_providers["compiled_proof_providers"] + old_providers["native_inline_providers"]
    rows = PROVIDERS["accepted_pairs"] + PROVIDERS["compiled_proof_providers"] + PROVIDERS["native_inline_providers"]
    contract, bad = policy["source_contracts"][0], rows[-1]
    require(BAD_COPY_VALIDATED is True and BAD_PHYSICAL_VALIDATED is True
        and old_providers["count"] == len(old_rows) == PROVIDERS["count"] == len(rows) == 24
        and same(rows[:23], old_rows[:23]) and PROVIDERS["donors"] == [] and PROVIDERS["native_inline_providers"] == []
        and old_rows[-1]["module"] == "P196.OriginalCountObserver.HistoryTenBadSafeAncestry"
        and bad["module"] == "P196.OriginalCountObserver.HistoryTenBadSingleton"
        and same(bad["source"], contract["copied_bad_parent"]["source"])
        and same(bad["object"], contract["copied_bad_parent"]["object"])
        and same(bad["qualified_receipt"], pins["original_parent_receipt"])
        and same(bad["root_adoption"], pins["adoption"])
        and same(bad["source"], values["original_parent_receipt"]["source"])
        and same(bad["object"], values["original_parent_receipt"]["object"]),
        "separate corrected original Bad acceptance and completed physical qualification")
    for index, (target, row) in enumerate(zip(TARGETS, CATALOG["sources"]), 1):
        require(target["module"] == row["module"] and same(target["source"], row["source_identity"])
            and target["source"]["git_blob"] == source_ids[index - 1] and target["source_utf8"] == row["full_source_utf8"]
            and target["imports"] == row["imports"] and target["audits"] == row["exact_ordered_audit_names"]
            and target["imported_audits"] == row["exact_ordered_imported_audit_names"]
            and target["imported_type_check_names"] == row["imported_type_check_names"]
            and target["entry_kind"] == row["entry_kind"]
            and target["entry_kind"] == ("ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION" if index == 1 else "FRESH_ORIGINAL_FIRST_COMPILATION"),
            "current exact target/catalogue")
        checked(target["source_utf8"].encode(), target["source"], "Current exact source")
        checked(row["imported_audit_source_utf8"].encode(), row["imported_audit_source_identity"], "Current exact full-type driver")
    text = ZERO_ENTRY_CONTROLLER_BYTES.decode("utf-8")
    require(set(policy["original_entry_invariant_functions"]) == {"main","run_cohort","check_target",
        "reserve_original","record_unentered","finish_unentered","await_root_bindings"}, "original control witnesses")
    for name, witness in policy["original_entry_invariant_functions"].items():
        fragment = witness["text"]
        checked(fragment.encode(), witness["identity"], "Original entry control " + name)
        require(fragment.startswith("def " + name + "(") and text.count(fragment) == 1, "complete original function")
    require(text.count("        check_target(index, target, lean, checker, env)\n") == 1
        and text.count("        run_cohort(lean, checker, env)\n") == 1
        and text.count("        await_root_bindings()\n") == 1
        and text.index("        await_root_bindings()\n") < text.index("        run_cohort(lean, checker, env)\n")
        and 'record_unentered(index, target, "UNENTERED_BLOCKED", blockers)\n            continue\n        check_target(' in text,
        "original blocker precedes source entry")
    unwrapped = {}
    for name in ("run","jobs","artifacts"):
        response, data = terminal[name]["response"], terminal[name]["data"]
        require(response.get("isError") is False and isinstance(response["structuredContent"]["content"], str)
            and same(json.loads(response["structuredContent"]["content"]), data), "supported terminal wrapper/data")
        unwrapped[name] = data
    run, jobs, artifacts = unwrapped["run"], unwrapped["jobs"], unwrapped["artifacts"]
    require(type(run["id"]) is int and run["id"] == int(old_run) and run["run_attempt"] == 1
        and run["head_sha"] == old_head and run["head_branch"] == "main" and run["event"] == "push"
        and run["status"] == "completed" and run["conclusion"] == "failure"
        and run["workflow_id"] == policy["original_workflow_id"] and run["path"] == policy["original_workflow_path"]
        and jobs["total_count"] == len(jobs["jobs"]) == 1, "completed original run")
    job = jobs["jobs"][0]
    require(job["id"] == old_job and job["run_id"] == int(old_run) and job["head_sha"] == old_head
        and job["name"] == policy["original_job_name"] and job["status"] == "completed" and job["conclusion"] == "failure"
        and artifacts["total_count"] == len(artifacts["artifacts"]) == 8
        and all(a["workflow_run"]["id"] == int(old_run) and a["workflow_run"]["head_sha"] == old_head
            and "-target003-" not in a["name"] and "-target004-" not in a["name"] for a in artifacts["artifacts"]),
        "original job and absence of both unentered target artifacts")
    require(summary["run_id"] == old_run and summary["head"] == old_head
        and summary["status"] == "COMPLETE_WITH_REJECTIONS_OR_UNENTERED"
        and summary["accepted_provider_compiles"] == summary["accepted_provider_replays"] == 0
        and len(summary["targets"]) == 4
        and [r["source"]["git_blob"] for r in summary["targets"]] == list(old_ids)
        and [r["status"] for r in summary["targets"]] == policy["original_terminal_statuses"] ==
            [PASS, "IMPORTED_AXIOM_AUDIT_REJECTED", "UNENTERED_BLOCKED", "UNENTERED_BLOCKED"]
        and [r["invocations"] for r in summary["targets"]] == policy["original_invocation_vector"] == [1,1,0,0]
        and all(summary["targets"][i]["original_entry"] is None for i in (2,3)),
        "unchanged original mixed outcome and zero rows")
    parent = values["original_parent_receipt"]
    require(parent["status"] == parent["verification_status"] == summary["targets"][1]["status"]
        and parent["invocations"] == 1 and same(parent["source"], bad["source"]) and same(parent["object"], bad["object"])
        and same(parent["original_entry"], summary["targets"][1]["original_entry"])
        and same(adoption["original_receipt"], pins["original_parent_receipt"])
        and adoption["original_receipt_unchanged"] is True
        and adoption["original_controller_status"] == parent["status"]
        and adoption["status"] == "ACCEPTED_ORIGINAL_COMPILE_KERNEL_AND_EXACT_TYPED_IMPORTED_AXIOMS_WITH_METADATA_CORRECTION"
        and adoption["source_invocations"] == 1 and adoption["source_recompilations"] == 0
        and adoption["held_dependent_native_entries"] == 0
        and same(adoption["distinct_original_evidence_peer"], pins["metadata_peer"]),
        "parent unchanged rejection and separate acceptance are never conflated")
    raw_admission = raw_values["original_raw_admission"].decode("utf-8")
    begin, end = policy["original_admission_begin"], policy["original_admission_end"]
    require(raw_admission.count(begin) == raw_admission.count(end) == 1
        and raw_admission.index(begin) < raw_admission.index(end), "original raw delimiters")
    inner = raw_admission[raw_admission.index(begin) + len(begin):raw_admission.index(end)].strip()
    require(same(json.loads(inner), admission)
        and set(admission) == {"schema","repository","run_id","run_attempt","head","manifest","zero_entry_adoption","entries"}
        and admission["schema"] == policy["original_admission_schema"] and admission["repository"] == REPO
        and type(admission["run_id"]) is str and admission["run_id"] == old_run
        and type(admission["run_attempt"]) is int and admission["run_attempt"] == 1 and admission["head"] == old_head
        and same(admission["manifest"], pins["original_manifest"])
        and same(admission["zero_entry_adoption"], original["zero_entry_continuation_policy"]["pins"]["adoption"])
        and [e["source_git_blob"] for e in admission["entries"]] == list(old_ids), "original complete8-field admission")
    render = actual["render_input"]
    require(same(actual["manifest"], pins["original_manifest"]) and same(actual["controller"], pins["original_controller"])
        and same(render["manifest"], original) and same(render["manifest_identity"], pins["original_manifest"])
        and render["manifest_utf8"] == raw_values["original_manifest"].decode("utf-8")
        and same(render["catalog"], old_catalog) and render["catalog_utf8"] == raw_values["original_source_catalog"].decode("utf-8")
        and same(render["providers"], old_providers) and render["provider_catalog_utf8"] == raw_values["original_provider_catalog"].decode("utf-8")
        and same(render["original_successes"], actual["original_successes"])
        and same(actual["rendered"]["admission"], admission) and actual["rendered"]["raw_admission"] == raw_admission
        and actual["rendered"]["repository_mutations_performed"] == actual["rendered"]["native_processes_performed"] == 0
        and len(actual["original_successes"]) == len(actual["rendered"]["files"]) == 4, "complete original render/create custody")
    require(actual["run"]["id"] == render["run"]["id"] == int(old_run)
        and actual["run"]["head_sha"] == render["run"]["head_sha"] == old_head
        and actual["jobs"]["jobs"][0]["id"] == render["jobs"]["jobs"][0]["id"] == old_job
        and render["probe"]["id"] == policy["original_probe_artifact"] == summary["audit_probe"]["carrier"]["artifact_id"]
        and render["context"]["id"] == policy["original_context_artifact"] == summary["initial_context_carrier"]["artifact_id"],
        "original probe/context authority")
    require(policy["original_binding_field_counts"] == [31,31,36,31], "original mixed binding shapes")
    for i, (success, file, entry, old_target) in enumerate(zip(actual["original_successes"],
            actual["rendered"]["files"], admission["entries"], old_catalog["sources"]), 1):
        args, response, commit = success["arguments"], success["original_response"], success["full_creation_commit"]
        binding = file["binding"]
        continued = i == 3
        old_path = (CONTINUATION_PREFIX if continued else GLOBAL_ENTRY_PREFIX) + "/" + old_ids[i-1] + ".json"
        require(success["tool"] == "mcp__codex_apps__github_create_file" and success["source_git_blob"] == old_ids[i-1]
            and set(args) == {"repository_full_name","branch","path","message","content"}
            and args["repository_full_name"] == REPO and args["branch"] == "main"
            and file["target_index"] == i and args["path"] == file["path"] == old_path
            and args["content"] == file["content_utf8"] and same(json.loads(args["content"]), binding)
            and len(binding) == policy["original_binding_field_counts"][i-1]
            and same(binding["source"], old_target["source_identity"]) and binding["module"] == old_target["module"]
            and binding["ordered_audits"] == old_target["exact_ordered_audit_names"], "original heterogeneous binding")
        checked(args["content"].encode(), file["content_identity"], "Original full binding")
        require(response.get("isError") is False and set(response["structuredContent"]) == {"commit_sha"}
            and response["structuredContent"]["commit_sha"] == commit["sha"]
            and len(commit["parents"]) == len(commit["files"]) == 1
            and commit["files"][0]["filename"] == file["path"] and commit["files"][0]["status"] == "added"
            and commit["files"][0]["sha"] == file["content_identity"]["git_blob"]
            and summary["root_bindings"][old_ids[i-1]] == commit["sha"]
            and entry["source_git_blob"] == old_ids[i-1] and entry["tool"] == success["tool"]
            and same(entry["request"], {"repository_full_name":REPO,"branch":"main","path":file["path"],
                "content_identity":file["content_identity"],"sha_argument_supplied":False})
            and entry["response_disposition"] == "ORIGINAL_SUCCESS_RESULT_COLLECTED"
            and same(entry["response"], response["structuredContent"]), "original supported create and sole-added commit")
        require(binding["schema"] == ("FFBA_ROOT_CONNECTOR_ACTUAL17_ZERO_ENTRY_CONTINUATION_FILE_V1" if continued else policy["original_binding_schema"])
            and binding["status"] == ("ROOT_CREATE_ONLY_ZERO_ENTRY_CONTINUATION_RESERVED_FOR_THIS_RUN_ATTEMPT" if continued else "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT")
            and binding["repository"] == REPO and binding["branch"] == "main"
            and type(binding["run_id"]) is str and binding["run_id"] == old_run
            and type(binding["run_attempt"]) is int and binding["run_attempt"] == 1
            and binding["head"] == old_head and binding["job_id"] == old_job
            and binding["workflow_id"] == policy["original_workflow_id"]
            and binding["workflow_path"] == policy["original_workflow_path"] and binding["job_name"] == policy["original_job_name"]
            and binding["owner_anchor"] == policy["original_owner_anchor"] and binding["claim_marker"] == policy["original_claim_marker"]
            and same(binding["manifest"], pins["original_manifest"]) and same(binding["controller"], pins["original_controller"])
            and same(binding["source_catalog"], pins["original_source_catalog"])
            and same(binding["provider_catalog"], pins["original_provider_catalog"])
            and binding["verification_scope"] == old_target["verification_scope"] and binding["proof_claim"] == old_target["proof_claim"]
            and binding["max_original_compiler_entries"] == 1 and binding["probe_artifact"] == policy["original_probe_artifact"]
            and binding["initial_context_artifact"] == policy["original_context_artifact"]
            and binding["fresh_dependency_policy"] == original["fresh_dependency_policy"]
            and binding["excluded_prior_sources"] == original["excluded_prior_source_ids"]
            and binding["prior_http403_not_resolved_or_retried"] is True and binding["root_create_only_file_required"] is True
            and binding["global_entry_path"] == file["path"], "original complete authority scalar joins")
        if continued:
            require(old_ids[i-1] not in source_ids and binding["recursive_continuation"] is False
                and binding["maximum_total_selected_source_native_entries"] == 1
                and binding["continuation_entry_path"] == old_path
                and binding["original_global_entry_path"] == GLOBAL_ENTRY_PREFIX + "/" + old_ids[i-1] + ".json",
                "old b832 continuation remains excluded and held")
    target, current = TARGETS[0], CATALOG["sources"][0]
    old_target, row = old_catalog["sources"][3], summary["targets"][3]
    binding, custody = values["original_binding_4"], values["original_creation_custody_4"]
    require(contract["source"]["git_blob"] == source_ids[0] and contract["original_target_index"] == 4
        and contract["current_target_index"] == 1 and contract["original_status"] == row["status"] == "UNENTERED_BLOCKED"
        and contract["original_native_entries"] == row["invocations"] == 0 and type(row["invocations"]) is int
        and row["original_entry"] is None and contract["original_entry"] is None and row["verification_status"] is None
        and row["blocked_by"] == contract["original_blocked_by"] == [bad["module"]]
        and same(row, contract["original_summary_record"]), "exact original b87 zero/null row, no invented ledger")
    for key in ("module","full_source_utf8","imports","exact_ordered_audit_names","exact_ordered_imported_audit_names",
        "imported_type_check_names","imported_audit_source_utf8","imported_audit_source_identity",
        "verification_scope","proof_claim","source_review","full_imported_type_assertions"):
        require(same(current[key], old_target[key]), "unchanged held source field " + key)
    require(same(current["source_identity"], old_target["source_identity"]) and same(current["source_identity"], contract["source"])
        and current["native_entries_at_preparation"] == 0 and current["original_catalog_sequence"] == 4
        and current["full_topological_sequence"] == 1 and contract["ordered_audits"] == target["audits"]
        and contract["imported_type_names"] == [x["name"] for x in current["full_imported_type_assertions"]]
        and same(contract["imported_type_driver"], current["imported_audit_source_identity"]), "held source and full-type identities")
    created, exact = custody["original_source_creation"], custody["exact_binding"]
    args, response, commit = created["arguments"], created["original_response"], created["full_creation_commit"]
    require(custody["schema"] == "ROOT361_RECOVERED_ORIGINAL_SUPPORTED_SOURCE_CREATION_CUSTODY_V1"
        and same(created, actual["original_successes"][3]) and same(exact, actual["rendered"]["files"][3])
        and same(exact["binding"], binding) and same(exact["content_identity"], pins["original_binding_4"])
        and exact["content_utf8"] == raw_values["original_binding_4"].decode("utf-8")
        and same(exact["content_identity"], contract["original_binding_identity"])
        and response["structuredContent"]["commit_sha"] == contract["original_binding_commit"] == commit["sha"],
        "exact recovered supported creation wrapper; no missing absence/readback fields invented")
    require(binding["schema"] == policy["original_binding_schema"] and len(binding) == 31
        and binding["global_entry_path"] == contract["original_global_path"]
        and contract["current_continuation_path"] == CONTINUATION_PREFIX + "/" + source_ids[0] + ".json"
        and same(binding["direct_project_dependency_plan"], contract["original_dependency_plan"])
        and len(contract["original_dependency_plan"]) == 1
        and contract["original_dependency_plan"][0]["kind"] == "PLANNED_EARLIER_FRESH_TARGET"
        and contract["original_dependency_plan"][0]["source"]["git_blob"] == old_ids[1]
        and contract["original_dependency_plan"][0]["target_index"] == 2, "original first-run parent plan remains literal")
    current_plan = direct_dependency_plan(target)
    require(same(current_plan, contract["current_dependency_plan"])
        and current_plan == [{"kind":"COPIED_EXACT_PROVIDER","module":bad["module"],"source":bad["source"],"object":bad["object"]}]
        and contract["current_parent_is_continued"] is False,
        "current unchanged parent source is exact copied accepted object")
    authority = {
        "schema": "FFBA_PRESERVED_INFRASTRUCTURE_ZERO_ENTRY_AUTHORITY_V1",
        "source": target["source"], "module": target["module"], "ordered_audits": target["audits"],
        "original_run_id": old_run, "original_job_id": old_job, "original_head": old_head,
        "original_binding_path": contract["original_global_path"],
        "original_binding_identity": pins["original_binding_4"], "original_binding_commit": contract["original_binding_commit"],
        "original_binding": binding, "original_create_file_arguments": args, "original_create_file_response": response,
        "original_single_added_file_commit": {
            "sha": commit["sha"], "parents": [p["sha"] for p in commit["parents"]],
            "file": {k: commit["files"][0][k] for k in ("filename", "status", "sha")}},
        "original_commit_verification_provenance": {
            "kind": "ORIGINAL_COMPLETE_CREATE_FILE_COMMIT_CAPTURE", "container": pins["original_creation_custody_4"],
            "original_create_file_success_container": pins["original_creation_custody_4"]},
        "original_owner_admission": {"status": "ACCEPTED_ORIGINAL_FOUR_SOURCE_ADMISSION",
            "parsed_raw_block": admission, "original_actual_authority": pins["original_actual_authority"]},
        "original_summary_record": contract["original_summary_record"], "original_summary_row": row,
        "original_native_entries": 0, "zero_entry_evidence": pins,
        "zero_entry_control_flow": "EXACT_ORIGINAL_BLOCKED_ROW_PRECEDES_CHECK_TARGET_RESERVATION_AND_POPEN",
        "original_binding_run_id_preserved_as_string": True, "original_failure_status_preserved": True,
        "current_dependency_plan": current_plan, "recursive_continuation": False}
    require(len(authority) == 25, "continuation authority shape changed")
    validated = {source_ids[0]: authority}
    ZERO_ENTRY_AUTHORITIES.clear()
    ZERO_ENTRY_AUTHORITIES.update(validated)
    write_json("original_zero_entry/validated_authorities.json", validated)
    return validated

