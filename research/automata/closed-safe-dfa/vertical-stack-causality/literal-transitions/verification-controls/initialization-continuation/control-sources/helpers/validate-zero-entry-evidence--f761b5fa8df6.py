def validate_zero_entry_evidence():
    global ZERO_ENTRY_CONTROLLER_BYTES
    def same(a, b):
        return json.dumps(a, sort_keys=True, separators=(",", ":")) == json.dumps(b, sort_keys=True, separators=(",", ":"))
    def require(value, message):
        if not value:
            raise RuntimeError("Literal TWO held-zero continuation: " + message)
    policy = ZERO_ENTRY_POLICY
    require(same(policy, EXPECTED_ZERO_ENTRY_POLICY) and same(policy, M["zero_entry_continuation_policy"]),
            "complete reviewed policy changed")
    pins = policy["pins"]
    require(set(pins) == {"original_controller", "original_manifest", "original_source_catalog",
                         "original_provider_catalog", "terminal_summary", "terminal_metadata", "adoption",
                         "original_creation_custody_1", "original_binding_1",
                         "original_creation_custody_2", "original_binding_2", "original_raw_admission",
                         "attempted_raw_admission_parsed", "original_endpoint"}, "original evidence input set changed")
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
            value, raw = pinned_json(pin, "Literal TWO original zero-entry " + name)
            values[name] = value
        raw_values[name] = raw
        path = EVIDENCE / "original_zero_entry" / (name + (".py" if name == "original_controller" else ".txt" if name == "original_raw_admission" else ".json"))
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
    old_run, old_job, old_head = "53236064240", 164860252088, "6fecbf802bb40db06fbdb6d3dd9bbd5d9f9ea906"
    source_ids = ("6c50ae21375785baf7a50bb111901d632795f878", "72f84996bd55006839ad1d316733b646d7b154b0")
    require(type(policy["original_run_id"]) is str and policy["original_run_id"] == old_run
            and type(policy["original_job_id"]) is int and policy["original_job_id"] == old_job
            and policy["original_head"] == old_head and RUN != old_run and HEAD != old_head
            and tuple(TARGET_SOURCES) == source_ids and tuple(CONTINUED_SOURCES) == source_ids
            and len(TARGETS) == len(TARGET_SPECS) == len(policy["source_contracts"]) == 2,
            "exact original and current cohort changed")
    require(policy["maximum_continuation_claims_per_source"] == 1
            and policy["maximum_total_compiler_entries_per_source"] == 1
            and policy["recursive_continuation"] is False and policy["old_run_retry"] is False
            and policy["old_global_file_overwrites"] == 0
            and policy["original_terminal_statuses"] == ["UNENTERED_INFRASTRUCTURE_STOP", "UNENTERED_BLOCKED"]
            and policy["original_admission_accepted"] is False
            and policy["fresh_target_indices"] == [] and policy["continued_target_indices"] == [1, 2],
            "zero-entry status, source count, or no-replay policy changed")
    original, old_catalog = values["original_manifest"], values["original_source_catalog"]
    old_providers, summary = values["original_provider_catalog"], values["terminal_summary"]
    terminal, adoption = values["terminal_metadata"], values["adoption"]
    attempted = values["attempted_raw_admission_parsed"]
    require(original["status"] == "ROOT_FROZEN_FOR_ONE_EXECUTION"
            and same(original["controller_identity"], pins["original_controller"])
            and same(original["source_catalog"], pins["original_source_catalog"])
            and same(original["provider_catalog"], pins["original_provider_catalog"])
            and same(original["runtime"], PINNED_RUNTIME) and same(original["checker"], PINNED_CHECKER)
            and same(original["limits"], PINNED_LIMITS)
            and same(original["standard_object_catalog"], M["standard_object_catalog"])
            and original["workflow_path"] == policy["original_workflow_path"]
            and original["workflow_job_name"] == policy["original_job_name"]
            and original["owner_anchor"] == policy["original_owner_anchor"] == OWNER_ANCHOR
            and original["claim_marker"] == policy["original_claim_marker"]
            and len(old_catalog["sources"]) == 2 and old_catalog["source_count"] == 2,
            "original frozen source and runtime boundary changed")
    require(same(PROVIDERS, old_providers) and same(M["provider_catalog"], pins["original_provider_catalog"])
            and same(policy["current_copy_base"], pins["original_provider_catalog"])
            and PROVIDERS["count"] == 4 and len(PROVIDERS["accepted_pairs"]) == 4
            and PROVIDERS["compiled_proof_providers"] == []
            and PROVIDERS["native_inline_providers"] == [] and PROVIDERS["donors"] == []
            and same(M["source_catalog"], policy["current_source_catalog"])
            and CATALOG["copied_context_count"] == 4 and CATALOG["actual_selected_required_union"] == 4
            and CATALOG["retained_unused_providers"] == 0 and CATALOG["audit_vector"] == [4, 3]
            and same(CATALOG["selected_target_dependencies"], policy["current_same_run_edges"])
            and len(policy["current_same_run_edges"]) == 1
            and policy["current_same_run_edges"][0]["consumer_index"] == 2
            and policy["current_same_run_edges"][0]["provider_index"] == 1
            and policy["current_same_run_edges"][0]["source"]["git_blob"] == source_ids[0]
            and policy["current_same_run_edges"][0]["required_status"] == "REQUIRE_FULL_PASS",
            "literal four copied providers or current source scope changed")
    raw_controller = ZERO_ENTRY_CONTROLLER_BYTES
    require(set(policy["original_entry_invariant_functions"]) == {
        "main", "run_cohort", "check_target", "reserve_original", "record_unentered", "finish_unentered",
        "await_root_bindings"}, "original control-flow witness set changed")
    for name, span in policy["original_entry_invariant_functions"].items():
        start, end = span["start_utf8"], span["end_utf8"]
        require(type(start) is int and type(end) is int and 0 <= start < end <= len(raw_controller),
                "original function span changed")
        fragment = raw_controller[start:end]
        checked(fragment, span["identity"], "Original source-entry control " + name)
        require(fragment.startswith(("def " + name + "(").encode()), "original function name changed")
    text = raw_controller.decode("utf-8")
    require(text.count("        check_target(index, target, lean, checker, env)\n") == 1
            and text.count("        run_cohort(lean, checker, env)\n") == 1
            and text.count("        await_root_bindings()\n") == 1
            and text.index("        await_root_bindings()\n") < text.index("        run_cohort(lean, checker, env)\n"),
            "original synchronous entry order changed")
    run, jobs, artifacts = terminal["run"], terminal["jobs"], terminal["artifacts"]
    require(run["id"] == int(old_run) and type(run["id"]) is int and run["run_attempt"] == 1
            and run["head_sha"] == old_head and run["head_branch"] == BRANCH and run["event"] == "push"
            and run["status"] == "completed" and run["conclusion"] == "failure"
            and run["workflow_id"] == policy["original_workflow_id"] and run["path"] == policy["original_workflow_path"]
            and jobs["total_count"] == len(jobs["jobs"]) == 1,
            "completed original run metadata changed")
    job = jobs["jobs"][0]
    require(job["id"] == old_job and job["run_id"] == int(old_run) and job["head_sha"] == old_head
            and job["name"] == policy["original_job_name"] and job["status"] == "completed"
            and job["conclusion"] == "failure" and artifacts["total_count"] == len(artifacts["artifacts"]) == 4
            and all(a["workflow_run"]["id"] == int(old_run) and a["workflow_run"]["head_sha"] == old_head
                    and "-target001-" not in a["name"] and "-target002-" not in a["name"] for a in artifacts["artifacts"]),
            "completed original job or no-target-artifact boundary changed")
    capture = values["original_endpoint"]
    require(capture.get("isError") is False and isinstance(capture.get("structuredContent"), dict)
            and isinstance(capture["structuredContent"].get("content"), str), "original collected log capture changed")
    log = capture["structuredContent"]["content"]
    open_frames, complete = {}, {}
    for line in log.splitlines():
        match = re.search(r"FFBA_EVIDENCE_(FRAME|CHUNK|END) (\{.*\})\s*$", line)
        if match is None:
            continue
        kind, record = match.group(1), json.loads(match.group(2))
        label = record["label"]
        if kind == "FRAME":
            require(label not in open_frames and label not in complete and record["status"] == "BEGIN"
                    and record["exact"] is True and record["redactions"] == 0 and record["encoding"] == "base64"
                    and same(record["original"], record["published"]), "nonexact original evidence frame")
            open_frames[label] = (record, bytearray())
        else:
            require(label in open_frames, "unknown original evidence frame")
            descriptor, payload = open_frames[label]
            if kind == "CHUNK":
                require(type(record["offset"]) is int and record["offset"] == len(payload),
                        "original evidence chunk offset changed")
                payload.extend(base64.b64decode(record["base64"], validate=True))
            else:
                checked(bytes(payload), descriptor["published"], "Original complete frame " + label)
                checked(bytes(payload), record["published"], "Original final frame " + label)
                complete[label] = bytes(payload)
                del open_frames[label]
    require(not open_frames and len(complete) == 9
            and "cohort/final-summary.json" in complete
            and complete["cohort/final-summary.json"] == raw_values["terminal_summary"]
            and all(not label.startswith("source-entry/") and not label.startswith("target001") and not label.startswith("target002") for label in complete)
            and "FFBA_ORIGINAL_TARGET_OUTCOME " not in log and "FFBA_ROOT_BINDINGS_VALIDATED " not in log,
            "original final-summary transport or zero-entry boundary changed")
    require(summary["run_id"] == old_run and summary["head"] == old_head and summary["status"] == "INCOMPLETE"
            and summary["exception_stage"] == "WAIT_FOR_ROOT_EXACT_ORIGINAL_RUN_BINDINGS"
            and summary["exception"]["type"] == "RuntimeError"
            and summary["exception"]["message"] == policy["original_admission_failure"]
            and summary["root_bindings"] == {} and summary["accepted_provider_compiles"] == 0
            and summary["accepted_provider_replays"] == 0 and summary["verified_public_theorem_audits"] == 0
            and len(summary["targets"]) == 2, "original terminal zero-entry result changed")
    require(type(adoption["run_id"]) is int and adoption["run_id"] == int(old_run)
            and type(adoption["job_id"]) is int and adoption["job_id"] == old_job and adoption["head"] == old_head
            and adoption["native_invocations"] == 0 and adoption["source_claims_created"] == 2
            and adoption["root_bindings_accepted_by_runner"] == 0
            and adoption["source_entry_frames"] == adoption["target_outcome_frames"] == 0
            and adoption["accepted_provider_compiles"] == adoption["accepted_provider_replays"] == 0
            and adoption["original_source_code_changed"] is False and adoption["original_claims_remain_held"] is True
            and adoption["continuation_authority"] is False
            and same(adoption["summary"], pins["terminal_summary"])
            and same(adoption["endpoint"], pins["original_endpoint"])
            and same(adoption["terminal_metadata"], pins["terminal_metadata"])
            and same(adoption["original_raw_admission"], pins["original_raw_admission"])
            and adoption["exception_stage"] == summary["exception_stage"]
            and same(adoption["exception"], summary["exception"]) and len(adoption["targets"]) == 2,
            "Root original zero-entry adoption changed")
    raw_admission = raw_values["original_raw_admission"].decode("utf-8")
    begin = "<!-- FFBA_ROOT_LITERAL_INITIALIZATION4_FIRST_ENTRY_ADMISSIONS_V1 -->"
    end = "<!-- /FFBA_ROOT_LITERAL_INITIALIZATION4_FIRST_ENTRY_ADMISSIONS_V1 -->"
    require(raw_admission.count(begin) == raw_admission.count(end) == 1
            and raw_admission.index(begin) < raw_admission.index(end), "original admission delimiters changed")
    inner = raw_admission[raw_admission.index(begin) + len(begin):raw_admission.index(end)].strip()
    require(same(json.loads(inner), attempted)
            and set(attempted) == {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "entries"}
            and attempted["schema"] == "FFBA_ROOT_LITERAL_INITIALIZATION4_FIRST_ENTRY_ADMISSIONS_V1"
            and attempted["repository"] == REPO and type(attempted["run_id"]) is str
            and attempted["run_id"] == old_run and type(attempted["run_attempt"]) is int
            and attempted["run_attempt"] == 1 and attempted["head"] == old_head
            and same(attempted["manifest"], pins["original_manifest"])
            and isinstance(attempted["entries"], list)
            and [entry["source_git_blob"] for entry in attempted["entries"]] == list(source_ids)
            and 'if len(ids) > 1 or len(ids) != len(set(ids))' in text,
            "exact rejected historical two-success admission changed")
    validated = {}
    for index, (source_id, contract, target, old_target) in enumerate(zip(
            source_ids, policy["source_contracts"], TARGETS, old_catalog["sources"]), 1):
        binding_name, custody_name = contract["original_binding_pin"], contract["original_creation_custody_pin"]
        require(binding_name == "original_binding_" + str(index)
                and custody_name == "original_creation_custody_" + str(index), "original per-source pin names changed")
        binding, custody = values[binding_name], values[custody_name]
        row, adopted = summary["targets"][index - 1], adoption["targets"][index - 1]
        require(contract["source"]["git_blob"] == source_id and same(contract["source"], target["source"])
                and same(target["source"], old_target["source_identity"])
                and target["module"] == old_target["module"] == contract["module"]
                and target["source_utf8"] == old_target["full_source_utf8"]
                and target["imports"] == old_target["imports"]
                and target["audits"] == old_target["exact_ordered_audit_names"] == contract["ordered_audits"]
                and target["imported_audits"] == old_target["exact_ordered_imported_audit_names"]
                and target["verification_scope"] == old_target["verification_scope"]
                and target["proof_claim"] == old_target["proof_claim"]
                and same(target["predecessor"], old_target["predecessor"])
                and same(target["source_review"], old_target["source_review"])
                and target["entry_kind"] == "ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"
                and target["native_entries_at_preparation"] == 0
                and contract["original_target_index"] == contract["current_target_index"] == index,
                "the unchanged source, public scope, or original proof review changed")
        checked(target["source_utf8"].encode(), contract["source"], "Unchanged literal source")
        require(row["module"] == target["module"] and same(row["source"], target["source"])
                and row["status"] == contract["original_status"] == policy["original_terminal_statuses"][index - 1] and row["verification_status"] is None
                and type(row["invocations"]) is int and row["invocations"] == 0
                and row["original_entry"] is None and row["blocked_by"] == contract["original_blocked_by"]
                and same(row, contract["original_summary_row"])
                and same(adopted, contract["original_adoption_record"])
                and adopted["status"] == row["status"] and adopted["invocations"] == 0
                and adopted["original_entry"] is None
                and same(adopted["source"], row["source"]) and adopted["module"] == row["module"]
                and adopted["original_create_commit"] == contract["original_binding_commit"]
                and adopted["original_global_binding_path"] == contract["original_global_path"]
                and same(adopted["original_binding_identity"], pins[binding_name])
                and same(adopted["full_creation_custody"], pins[custody_name]),
                "zero-entry source row changed")
        args, response, commit = custody["arguments"], custody["original_response"], custody["full_creation_commit"]
        readback = custody["full_file_readback"]
        require(custody["tool"] == "mcp__codex_apps__github_create_file" and custody["source_git_blob"] == source_id
                and set(args) == {"repository_full_name", "branch", "path", "message", "content"}
                and args["repository_full_name"] == REPO and args["branch"] == BRANCH
                and args["path"] == contract["original_global_path"]
                and args["content"] == contract["original_binding_full_utf8"] == raw_values[binding_name].decode("utf-8")
                and same(custody["binding"], binding) and same(custody["binding_identity"], pins[binding_name])
                and same(contract["original_binding_identity"], pins[binding_name]),
                "supported original create-only arguments or full binding bytes changed")
        require(response.get("isError") is False and set(response["structuredContent"]) == {"commit_sha"}
                and response["structuredContent"]["commit_sha"] == contract["original_binding_commit"] == commit["sha"]
                and len(commit["parents"]) == 1 and commit["parents"][0]["sha"] == contract["original_binding_parent"]
                and custody["absence_head"] == contract["original_binding_parent"]
                and len(commit["files"]) == 1 and commit["files"][0]["filename"] == contract["original_global_path"]
                and commit["files"][0]["status"] == "added" and commit["files"][0]["sha"] == pins[binding_name]["git_blob"]
                and readback.get("isError") is False and readback["structuredContent"]["content"] == args["content"]
                and readback["structuredContent"]["sha"] == pins[binding_name]["git_blob"]
                and custody["full_commit_response"].get("isError") is False
                and same(json.loads(custody["full_commit_response"]["structuredContent"]["content"]), commit),
                "supported original success, single-added commit or complete readback changed")
        require(binding["schema"] == policy["original_binding_schema"] and type(binding["run_id"]) is str
                and binding["run_id"] == old_run and type(binding["run_attempt"]) is int and binding["run_attempt"] == 1
                and binding["head"] == old_head and binding["job_id"] == old_job
                and binding["workflow_id"] == policy["original_workflow_id"]
                and binding["workflow_path"] == policy["original_workflow_path"]
                and same(binding["manifest"], pins["original_manifest"])
                and same(binding["controller"], pins["original_controller"])
                and same(binding["source_catalog"], pins["original_source_catalog"])
                and same(binding["provider_catalog"], pins["original_provider_catalog"])
                and same(binding["source"], target["source"]) and binding["module"] == target["module"]
                and binding["ordered_audits"] == target["audits"]
                and binding["global_entry_path"] == contract["original_global_path"]
                and binding["probe_artifact"] == policy["original_probe_artifact"] == summary["audit_probe"]["carrier"]["artifact_id"]
                and binding["initial_context_artifact"] == policy["original_context_artifact"] == summary["initial_context_carrier"]["artifact_id"],
                "original run/source/probe binding changed")
        entry = attempted["entries"][index - 1]
        require(set(entry) == {"source_git_blob", "tool", "request", "response_disposition", "response"}
                and entry["source_git_blob"] == source_id and entry["tool"] == custody["tool"]
                and same(entry["request"], {"repository_full_name": REPO, "branch": BRANCH,
                    "path": contract["original_global_path"], "content_identity": pins[binding_name],
                    "sha_argument_supplied": False})
                and entry["response_disposition"] == "ORIGINAL_SUCCESS_RESULT_COLLECTED"
                and same(entry["response"], response["structuredContent"]),
                "the matching original success entry changed")
        current_plan = direct_dependency_plan(target)
        require(same(current_plan, contract["current_dependency_plan"])
                and same(current_plan, binding["direct_project_dependency_plan"])
                and len(current_plan) == 1, "literal original direct dependency plan changed")
        if index == 1:
            require(current_plan[0]["kind"] == "COPIED_EXACT_PROVIDER"
                    and current_plan[0]["module"] == "P196.Agent107FoldedTransducer.Agent107TransducerOutput",
                    "original accepted Output prerequisite changed")
        else:
            parent = current_plan[0]
            require(parent["kind"] == "PLANNED_EARLIER_FRESH_TARGET"
                    and parent["module"] == TARGETS[0]["module"] and same(parent["source"], TARGETS[0]["source"])
                    and parent["target_index"] == 1 and parent["ordered_audits"] == TARGETS[0]["audits"]
                    and parent["required_status"] == "REQUIRE_FULL_PASS"
                    and parent["object_resolution"] == "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY",
                    "same-run prerequisite must pass before child local entry")
        authority = {
            "schema": "FFBA_PRESERVED_INFRASTRUCTURE_ZERO_ENTRY_AUTHORITY_V1",
            "source": target["source"], "module": target["module"], "ordered_audits": target["audits"],
            "original_run_id": old_run, "original_job_id": old_job, "original_head": old_head,
            "original_binding_path": contract["original_global_path"],
            "original_binding_identity": pins[binding_name], "original_binding_commit": contract["original_binding_commit"],
            "original_binding": binding, "original_create_file_arguments": args, "original_create_file_response": response,
            "original_single_added_file_commit": {
                "sha": commit["sha"], "parents": [p["sha"] for p in commit["parents"]],
                "file": {k: commit["files"][0][k] for k in ("filename", "status", "sha")}},
            "original_commit_verification_provenance": {
                "kind": "ORIGINAL_COMPLETE_CREATE_FILE_COMMIT_CAPTURE", "container": pins[custody_name],
                "original_create_file_success_container": pins[custody_name]},
            "original_owner_admission": {"status": "ATTEMPTED_RAW_BLOCK_NOT_ACCEPTED_BY_ORIGINAL_RUN",
                                         "parsed_raw_block": attempted, "failure": policy["original_admission_failure"]},
            "original_summary_record": contract["original_summary_record"], "original_summary_row": row,
            "original_native_entries": 0, "zero_entry_evidence": pins,
            "zero_entry_control_flow": "EXACT_ORIGINAL_AWAIT_BINDINGS_FAILURE_PRECEDES_SOLE_RUN_COHORT_CALL",
            "original_binding_run_id_preserved_as_string": True, "original_failure_status_preserved": True,
            "current_dependency_plan": current_plan, "recursive_continuation": False}
        require(len(authority) == 25, "continuation authority shape changed")
        validated[source_id] = authority
    require(set(validated) == set(source_ids), "complete two-source authority map changed")
    ZERO_ENTRY_AUTHORITIES.clear()
    ZERO_ENTRY_AUTHORITIES.update(validated)
    write_json("original_zero_entry/validated_authorities.json", validated)
    return validated
