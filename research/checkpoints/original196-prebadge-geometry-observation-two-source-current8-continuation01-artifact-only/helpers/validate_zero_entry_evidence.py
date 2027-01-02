def validate_zero_entry_evidence():
    global ZERO_ENTRY_CONTROLLER_BYTES
    def same(a, b):
        return json.dumps(a, sort_keys=True, separators=(",", ":")) == json.dumps(b, sort_keys=True, separators=(",", ":"))
    def require(value, message):
        if not value:
            raise RuntimeError("Prebadge Observation held-zero continuation: " + message)
    def value(response):
        require(isinstance(response, dict) and response.get("isError") is False
                and isinstance(response.get("structuredContent"), dict), "original connector wrapper changed")
        item = response["structuredContent"]
        return json.loads(item["content"]) if isinstance(item.get("content"), str) else item
    policy = ZERO_ENTRY_POLICY
    require(same(policy, EXPECTED_ZERO_ENTRY_POLICY) and same(policy, M["zero_entry_continuation_policy"]),
            "complete reviewed policy changed")
    pins = policy["pins"]
    require(set(pins) == {"original_controller", "original_manifest", "original_source_catalog",
                         "original_provider_catalog", "terminal_summary", "terminal_metadata", "adoption",
                         "original_creation_custody_3", "original_binding_3", "original_actual_authority",
                         "original_raw_admission", "original_admission_parsed", "original_endpoint",
                         "original_parent_receipt"}, "original evidence input set changed")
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
            item, raw = pinned_json(pin, "Prebadge original zero-entry " + name)
            values[name] = item
        raw_values[name] = raw
        path = EVIDENCE / "original_zero_entry" / (name + (".py" if name == "original_controller" else ".txt" if name == "original_raw_admission" else ".json"))
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
    old_run, old_job, old_head = "53246815478", 164894691723, "3fa127e42fb29965f5264de7ce8846713d6770dc"
    source_ids = ("4cb534806f1a87b85b8fdaadb65d73cf547875f7", "e24bac79d6c5a973ea760bbc2f8d4bd9e4ac4b71")
    old_ids = ("fd1088211e103ef6515b33f4a6dbf776a8517bca", "b1541ba84c30f9b2231fa7801b059e185fb31495", source_ids[1])
    require(type(policy["original_run_id"]) is str and policy["original_run_id"] == old_run
            and type(policy["original_job_id"]) is int and policy["original_job_id"] == old_job
            and policy["original_head"] == old_head and RUN != old_run and HEAD != old_head
            and tuple(TARGET_SOURCES) == source_ids and tuple(CONTINUED_SOURCES) == (source_ids[1],)
            and len(TARGETS) == len(TARGET_SPECS) == 2 and len(policy["source_contracts"]) == 1,
            "exact original and current cohort changed")
    require(policy["maximum_continuation_claims_per_source"] == 1
            and policy["maximum_total_compiler_entries_per_source"] == 1
            and policy["recursive_continuation"] is False and policy["old_run_retry"] is False
            and policy["old_global_file_overwrites"] == 0
            and policy["original_terminal_statuses"] == ["UNENTERED_BLOCKED"]
            and policy["original_admission_accepted"] is True and policy["original_admission_failure"] is None
            and policy["fresh_target_indices"] == [1] and policy["continued_target_indices"] == [2],
            "zero-entry status, source count, or no-replay policy changed")
    original, old_catalog = values["original_manifest"], values["original_source_catalog"]
    old_providers, summary = values["original_provider_catalog"], values["terminal_summary"]
    terminal, adoption = values["terminal_metadata"], values["adoption"]
    actual, admitted = values["original_actual_authority"], values["original_admission_parsed"]
    parent_receipt = values["original_parent_receipt"]
    require(original["status"] == "ROOT_FROZEN_FOR_ONE_EXECUTION"
            and same(original["controller_identity"], pins["original_controller"])
            and same(original["source_catalog"], pins["original_source_catalog"])
            and same(original["provider_catalog"], pins["original_provider_catalog"])
            and same(original["runtime"], PINNED_RUNTIME) and same(original["checker"], PINNED_CHECKER)
            and same(original["limits"], PINNED_LIMITS)
            and same(original["standard_object_catalog"], M["standard_object_catalog"])
            and original["workflow_path"] == policy["original_workflow_path"]
            and original["workflow_job_name"] == policy["original_job_name"]
            and type(original["owner_anchor"]) is int and original["owner_anchor"] == policy["original_owner_anchor"]
            and original["claim_marker"] == policy["original_claim_marker"]
            and len(old_catalog["sources"]) == old_catalog["source_count"] == 3
            and tuple(t["source_identity"]["git_blob"] for t in old_catalog["sources"]) == old_ids,
            "original frozen source and runtime boundary changed")
    extension = policy["current_accepted_extension"]
    require(same(policy["current_copy_base"], pins["original_provider_catalog"])
            and old_providers["count"] == 7 and len(old_providers["accepted_pairs"]) == 6
            and len(old_providers["compiled_proof_providers"]) == 1
            and PROVIDERS["count"] == 8 and same(PROVIDERS["accepted_pairs"], old_providers["accepted_pairs"])
            and len(PROVIDERS["compiled_proof_providers"]) == 2
            and same(PROVIDERS["compiled_proof_providers"][0], old_providers["compiled_proof_providers"][0])
            and PROVIDERS["native_inline_providers"] == old_providers["native_inline_providers"] == []
            and PROVIDERS["donors"] == old_providers["donors"] == [],
            "literal original seven-provider prefix changed")
    support = PROVIDERS["compiled_proof_providers"][1]
    require(all(same(support[key], extension[key]) for key in ("module", "source", "object", "imports"))
            and same(support["qualification"]["original_receipt"], extension["original_receipt"])
            and same(support["qualification"]["Root_adoption"], extension["Root_adoption"])
            and same(extension["Root_adoption"], pins["adoption"])
            and extension["source"]["git_blob"] == old_ids[0]
            and same(M["source_catalog"], policy["current_source_catalog"])
            and CATALOG["source_count"] == 2 and CATALOG["copied_context_count"] == policy["current_context_count"] == 8
            and CATALOG["actual_selected_required_union"] == policy["current_required_count"] == 8
            and CATALOG["retained_unused_providers"] == policy["current_unused_count"] == 0
            and policy["current_donor_count"] == 0 and CATALOG["audit_vector"] == [11, 9]
            and same(CATALOG["selected_target_dependencies"], policy["current_same_run_edges"])
            and len(policy["current_same_run_edges"]) == 1
            and policy["current_same_run_edges"][0]["consumer_index"] == 2
            and policy["current_same_run_edges"][0]["provider_index"] == 1
            and policy["current_same_run_edges"][0]["source"]["git_blob"] == source_ids[0]
            and policy["current_same_run_edges"][0]["required_status"] == "REQUIRE_FULL_PASS",
            "current accepted extension or selected dependency scope changed")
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
            and text.index("        await_root_bindings()\n") < text.index("        run_cohort(lean, checker, env)\n")
            and '            record_unentered(index, target, "UNENTERED_BLOCKED", blockers)\n            continue\n' in text,
            "original synchronous entry and blocked-child order changed")
    run, jobs, artifacts = value(terminal["run"]), value(terminal["jobs"]), value(terminal["artifacts"])
    require(type(run["id"]) is int and run["id"] == int(old_run) and run["run_attempt"] == 1
            and run["head_sha"] == old_head and run["head_branch"] == BRANCH and run["event"] == "push"
            and run["status"] == "completed" and run["conclusion"] == "failure"
            and run["workflow_id"] == policy["original_workflow_id"] and run["path"] == policy["original_workflow_path"]
            and jobs["total_count"] == len(jobs["jobs"]) == 1,
            "completed original run metadata changed")
    job = jobs["jobs"][0]
    require(type(job["id"]) is int and job["id"] == old_job and job["run_id"] == int(old_run)
            and job["head_sha"] == old_head and job["name"] == policy["original_job_name"]
            and job["status"] == "completed" and job["conclusion"] == "failure"
            and artifacts["total_count"] == len(artifacts["artifacts"]) == policy["original_artifact_count"] == 8
            and all(a["workflow_run"]["id"] == int(old_run) and a["workflow_run"]["head_sha"] == old_head
                    and "-target003-" not in a["name"] for a in artifacts["artifacts"]),
            "completed original job or held-target artifact boundary changed")
    capture = values["original_endpoint"]
    require(capture.get("isError") is False and isinstance(capture.get("structuredContent"), dict)
            and isinstance(capture["structuredContent"].get("content"), str), "original collected log capture changed")
    log = capture["structuredContent"]["content"]
    open_frames, complete, outcome_rows, binding_rows = {}, {}, [], []
    for line in log.splitlines():
        outcome = re.search(r"FFBA_ORIGINAL_TARGET_OUTCOME (\{.*\})\s*$", line)
        if outcome is not None:
            outcome_rows.append(json.loads(outcome.group(1)))
        accepted_bindings = re.search(r"FFBA_ROOT_BINDINGS_VALIDATED (\{.*\})\s*$", line)
        if accepted_bindings is not None:
            binding_rows.append(json.loads(accepted_bindings.group(1)))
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
    require(not open_frames and len(complete) == 45
            and complete["cohort/final-summary.json"] == raw_values["terminal_summary"]
            and complete["target002-complete/receipt.json"] == raw_values["original_parent_receipt"]
            and all(not label.startswith("target003") for label in complete)
            and sorted(label for label in complete if label.startswith("source-entry/")) ==
                sorted("source-entry/" + source_id + ".json" for source_id in old_ids[:2]),
            "original complete transport or exact entered-source boundary changed")
    checked(complete["target001-complete/receipt.json"], extension["original_receipt"], "Original accepted CausalSupport receipt")
    accepted_receipt = json.loads(complete["target001-complete/receipt.json"])
    require(len(binding_rows) == 1 and same(binding_rows[0], {
                "run_id": old_run, "attempt": 1, "head": old_head, "source_commits": summary["root_bindings"]})
            and len(outcome_rows) == 2
            and [r["source"]["git_blob"] for r in outcome_rows] == list(old_ids[:2])
            and all(r["run_id"] == old_run and type(r["invocations"]) is int and r["invocations"] == 1 for r in outcome_rows)
            and outcome_rows[0]["verification_status"] == "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"
            and outcome_rows[1]["verification_status"] == "COMPILE_OR_INLINE_AUDIT_REJECTED",
            "original accepted admission or entered outcomes changed")
    require(summary["run_id"] == old_run and summary["head"] == old_head
            and summary["status"] == "COMPLETE_WITH_REJECTIONS_OR_UNENTERED"
            and summary["accepted_provider_compiles"] == summary["accepted_provider_replays"] == 0
            and summary["verified_public_theorem_audits"] == 17 and len(summary["targets"]) == 3
            and summary["source_entry_claims_for_blocked_targets"] == 0
            and summary["repository_api_mutations"] == summary["repository_checkpoint_operations"] == 0
            and summary["artifact_count"] == 7
            and set(summary["root_bindings"]) == set(old_ids),
            "original terminal result changed")
    for row, expected in zip(summary["targets"], policy["original_original_source_outcomes"]):
        require(row["module"] == expected["module"] and same(row["source"], expected["source"])
                and row["status"] == expected["status"] and row["verification_status"] == expected["verification_status"]
                and type(row["invocations"]) is int and row["invocations"] == expected["invocations"]
                and (row["original_entry"] is not None) == expected["original_entry_present"],
                "one original source outcome changed")
    require(type(adoption["run"]) is int and adoption["run"] == int(old_run)
            and type(adoption["job"]) is int and adoption["job"] == old_job and adoption["head"] == old_head
            and adoption["status"] == "ONE_FULL_PASS_GEOMETRY_REJECTED_OBSERVATION_UNENTERED"
            and same(adoption["frozen_manifest"], pins["original_manifest"])
            and same(adoption["controller"], pins["original_controller"])
            and same(adoption["original_endpoint"], pins["original_endpoint"])
            and same(adoption["final_summary"], pins["terminal_summary"])
            and same(adoption["actual_metadata"], pins["terminal_metadata"])
            and same(adoption["accepted"]["source"], extension["source"])
            and same(adoption["accepted"]["object"], extension["object"])
            and same(adoption["accepted"]["receipt"], extension["original_receipt"])
            and same(adoption["rejected"]["receipt"], pins["original_parent_receipt"])
            and adoption["rejected"]["invocations"] == 1,
            "Root original partial adoption changed")
    require(accepted_receipt["status"] == "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"
            and accepted_receipt["invocations"] == 1 and same(accepted_receipt["source"], extension["source"])
            and same(accepted_receipt["object"], extension["object"])
            and same(accepted_receipt["original_entry"], summary["targets"][0]["original_entry"])
            and parent_receipt["status"] == "COMPILE_OR_INLINE_AUDIT_REJECTED"
            and parent_receipt["invocations"] == 1 and parent_receipt["source"]["git_blob"] == old_ids[1]
            and same(parent_receipt["original_entry"], summary["targets"][1]["original_entry"])
            and set(parent_receipt["stages"]) == {"compile"}
            and parent_receipt["stages"]["compile"]["exit_code"] != 0,
            "the actual entered parent receipts changed")
    raw_admission = raw_values["original_raw_admission"].decode("utf-8")
    begin = "<!-- FFBA_ROOT_PREBADGE_FIXED_CORRELATION_THREE_CURRENT7_ADMISSIONS_V1 -->"
    end = "<!-- /FFBA_ROOT_PREBADGE_FIXED_CORRELATION_THREE_CURRENT7_ADMISSIONS_V1 -->"
    require(raw_admission.count(begin) == raw_admission.count(end) == 1
            and raw_admission.index(begin) < raw_admission.index(end), "original admission delimiters changed")
    inner = raw_admission[raw_admission.index(begin) + len(begin):raw_admission.index(end)].strip()
    require(same(json.loads(inner), admitted)
            and set(admitted) == {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "entries"}
            and admitted["schema"] == "FFBA_ROOT_PREBADGE_FIXED_CORRELATION_THREE_CURRENT7_ADMISSIONS_V1"
            and admitted["repository"] == REPO and type(admitted["run_id"]) is str
            and admitted["run_id"] == old_run and type(admitted["run_attempt"]) is int
            and admitted["run_attempt"] == 1 and admitted["head"] == old_head
            and same(admitted["manifest"], pins["original_manifest"])
            and [entry["source_git_blob"] for entry in admitted["entries"]] == list(old_ids),
            "complete accepted historical three-success admission changed")
    owner_update, owner = value(actual["owner_original_update"]), value(actual["owner_full_readback"])
    require(actual["schema"] == "ROOT361_PREBADGE_CURRENT7_ACTUAL_ORIGINAL_AUTHORITY_V1"
            and same(actual["frozen_manifest"], pins["original_manifest"]) and actual["activation"] == old_head
            and same(actual["admission"], admitted) and actual["raw_admission"] == raw_admission
            and owner_update["id"] == owner["id"] == original["owner_anchor"]
            and owner["body"].count(begin) == owner["body"].count(end) == 1
            and owner["body"][owner["body"].index(begin):owner["body"].index(end) + len(end)] == raw_admission.strip()
            and len(actual["bindings"]) == len(actual["original_creation_custodies"]) == 3,
            "complete original owner and binding authority changed")
    original_run = value(actual["run_metadata"])
    original_jobs = value(actual["jobs_metadata"])
    require(original_run["id"] == int(old_run) and original_run["run_attempt"] == 1
            and original_run["head_sha"] == old_head
            and original_jobs["jobs"][0]["id"] == old_job,
            "original live binding metadata changed")
    for index, (authority_row, admitted_row, old_target) in enumerate(zip(
            actual["bindings"], admitted["entries"], old_catalog["sources"]), 1):
        source_id = old_ids[index - 1]
        original_binding = authority_row["binding"]
        raw_binding = authority_row["content_utf8"].encode()
        checked(raw_binding, authority_row["content_identity"], "Original complete admitted binding " + str(index))
        require(authority_row["target_index"] == index
                and same(json.loads(raw_binding), original_binding) and len(original_binding) == 31
                and original_binding["source"]["git_blob"] == source_id
                and same(original_binding["source"], old_target["source_identity"])
                and original_binding["module"] == old_target["module"]
                and original_binding["run_id"] == old_run and original_binding["head"] == old_head
                and original_binding["owner_anchor"] == original["owner_anchor"]
                and original_binding["global_entry_path"] == authority_row["path"]
                and same(original_binding["manifest"], pins["original_manifest"])
                and same(admitted_row["request"], {"repository_full_name": REPO, "branch": BRANCH,
                    "path": authority_row["path"], "content_identity": authority_row["content_identity"],
                    "sha_argument_supplied": False})
                and set(admitted_row) == {"source_git_blob", "tool", "request", "response_disposition", "response"}
                and admitted_row["source_git_blob"] == source_id
                and admitted_row["tool"] == "mcp__codex_apps__github_create_file"
                and admitted_row["response_disposition"] == "ORIGINAL_SUCCESS_RESULT_COLLECTED"
                and set(admitted_row["response"]) == {"commit_sha"}
                and admitted_row["response"]["commit_sha"] == summary["root_bindings"][source_id],
                "an original admitted source binding or success changed")
        if index < 3:
            old_entry = summary["targets"][index - 1]["original_entry"]
            require(same(old_entry["binding"], original_binding)
                    and same(old_entry["binding_identity"], authority_row["content_identity"])
                    and same(old_entry["creation_authority"]["original_connector_record"], admitted_row),
                    "an earlier actual source lost its original authority")
    contract, target, old_target = policy["source_contracts"][0], TARGETS[1], old_catalog["sources"][2]
    binding_name, custody_name = contract["original_binding_pin"], contract["original_creation_custody_pin"]
    require(binding_name == "original_binding_3" and custody_name == "original_creation_custody_3"
            and contract["original_target_index"] == 3 and contract["current_target_index"] == 2,
            "original-to-current held index changed")
    binding, custody = values[binding_name], values[custody_name]
    row, adopted = summary["targets"][2], adoption["unentered"]
    require(contract["source"]["git_blob"] == source_ids[1] and same(contract["source"], target["source"])
            and same(target["source"], old_target["source_identity"])
            and target["module"] == old_target["module"] == contract["module"]
            and target["source_utf8"] == old_target["full_source_utf8"]
            and target["imports"] == old_target["imports"]
            and target["audits"] == old_target["exact_ordered_audit_names"] == contract["ordered_audits"]
            and target["imported_audits"] == old_target["exact_ordered_imported_audit_names"]
            and target["verification_scope"] == old_target["verification_scope"]
            and target["proof_claim"] == old_target["proof_claim"]
            and same(target["predecessor"]["historical_source_basis"], old_target["predecessor"])
            and target["predecessor"]["disposition"] == "EXACT_ORIGINAL_UNCHANGED_SOURCE_ZERO_ENTRY_CONTINUATION"
            and target["predecessor"]["original_run_id"] == old_run
            and target["predecessor"]["original_target_index"] == 3
            and target["predecessor"]["original_source_native_entries"] == 0
            and target["predecessor"]["original_entry"] is None
            and target["predecessor"]["source_bytes_unchanged"] is True
            and target["predecessor"]["original_global_file_must_remain_held"] is True
            and target["predecessor"]["recursive_continuation"] is False
            and same(target["source_review"], old_target["source_review"])
            and target["entry_kind"] == "ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"
            and target["native_entries_at_preparation"] == 0,
            "unchanged Observation source, public scope, or proof review changed")
    checked(target["source_utf8"].encode(), contract["source"], "Unchanged Observation source")
    require(row["module"] == target["module"] and same(row["source"], target["source"])
            and row["status"] == contract["original_status"] == "UNENTERED_BLOCKED"
            and row["verification_status"] is None and type(row["invocations"]) is int and row["invocations"] == 0
            and row["original_entry"] is None and row["blocked_by"] == contract["original_blocked_by"]
            and same(row, contract["original_summary_row"]) and same(adopted, contract["original_adoption_record"])
            and adopted["status"] == row["status"] and type(adopted["invocations"]) is int and adopted["invocations"] == 0
            and same(adopted["source"], row["source"]) and adopted["module"] == row["module"]
            and adopted["binding_remains_held"] is True
            and same(adopted["original_binding_custody"], pins[custody_name]),
            "exact held summary and distinct adoption record changed")
    args, response, commit = custody["arguments"], custody["original_response"], custody["full_creation_commit"]
    readback = custody["full_file_readback"]
    require(custody["tool"] == "mcp__codex_apps__github_create_file" and custody["source_git_blob"] == source_ids[1]
            and set(args) == {"repository_full_name", "branch", "path", "message", "content"}
            and args["repository_full_name"] == REPO and args["branch"] == BRANCH
            and args["path"] == contract["original_global_path"]
            and args["content"] == contract["original_binding_full_utf8"] == raw_values[binding_name].decode("utf-8")
            and same(custody["binding"], binding) and same(custody["binding_identity"], pins[binding_name])
            and same(contract["original_binding_identity"], pins[binding_name])
            and same(actual["bindings"][2]["content_identity"], pins[binding_name])
            and same(actual["bindings"][2]["binding"], binding)
            and same(actual["original_creation_custodies"][2], pins[custody_name]),
            "supported original create-only arguments or complete binding bytes changed")
    require(set(value(response)) == {"commit_sha"} and value(response)["commit_sha"] == contract["original_binding_commit"] == commit["sha"]
            and len(commit["parents"]) == 1 and commit["parents"][0]["sha"] == contract["original_binding_parent"]
            and custody["absence_head"] == contract["original_binding_parent"]
            and len(commit["files"]) == 1 and commit["files"][0]["filename"] == contract["original_global_path"]
            and commit["files"][0]["status"] == "added" and commit["files"][0]["sha"] == pins[binding_name]["git_blob"]
            and same(value(readback), binding) and readback["structuredContent"]["content"] == args["content"]
            and readback["structuredContent"]["sha"] == pins[binding_name]["git_blob"]
            and same(value(custody["full_commit_response"]), commit),
            "original success, single-added commit, or complete readback changed")
    expected_binding = {
        "schema": policy["original_binding_schema"], "status": "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",
        "repository": REPO, "branch": BRANCH, "run_id": old_run, "run_attempt": 1, "head": old_head,
        "workflow_id": policy["original_workflow_id"], "workflow_path": policy["original_workflow_path"],
        "job_id": old_job, "job_name": policy["original_job_name"], "owner_anchor": original["owner_anchor"],
        "claim_marker": original["claim_marker"], "manifest": pins["original_manifest"],
        "controller": pins["original_controller"], "source_catalog": pins["original_source_catalog"],
        "provider_catalog": pins["original_provider_catalog"], "module": target["module"], "source": target["source"],
        "ordered_audits": target["audits"], "verification_scope": old_target["verification_scope"],
        "proof_claim": old_target["proof_claim"], "max_original_compiler_entries": 1,
        "probe_artifact": policy["original_probe_artifact"], "initial_context_artifact": policy["original_context_artifact"],
        "direct_project_dependency_plan": contract["original_dependency_plan"],
        "fresh_dependency_policy": original["fresh_dependency_policy"],
        "excluded_prior_sources": original["excluded_prior_source_ids"], "prior_http403_not_resolved_or_retried": True,
        "root_create_only_file_required": True, "global_entry_path": contract["original_global_path"]}
    require(len(binding) == len(expected_binding) == 31 and same(binding, expected_binding)
            and type(binding["run_id"]) is str and type(binding["run_attempt"]) is int
            and binding["probe_artifact"] == summary["audit_probe"]["carrier"]["artifact_id"]
            and binding["initial_context_artifact"] == summary["initial_context_carrier"]["artifact_id"]
            and summary["audit_probe"]["status"] == "PROBE_PASS_NO_P196_CREDIT",
            "whole original31-field run/source/probe binding changed")
    require(same(admitted["entries"][2]["response"], value(response))
            and admitted["entries"][2]["response"]["commit_sha"] == contract["original_binding_commit"],
            "matching original successful create record changed")
    current_plan = direct_dependency_plan(target)
    require(same(current_plan, contract["current_dependency_plan"])
            and same(binding["direct_project_dependency_plan"], contract["original_dependency_plan"])
            and len(current_plan) == len(contract["original_dependency_plan"]) == 1
            and not same(current_plan, contract["original_dependency_plan"]),
            "distinct old and current parent plans changed")
    parent, old_parent = current_plan[0], contract["original_dependency_plan"][0]
    require(parent["kind"] == old_parent["kind"] == "PLANNED_EARLIER_FRESH_TARGET"
            and parent["module"] == old_parent["module"] == TARGETS[0]["module"]
            and same(parent["source"], TARGETS[0]["source"]) and parent["source"]["git_blob"] == source_ids[0]
            and parent["target_index"] == 1 and old_parent["target_index"] == 2
            and old_parent["source"]["git_blob"] == old_ids[1]
            and parent["ordered_audits"] == TARGETS[0]["audits"] == old_parent["ordered_audits"]
            and parent["required_status"] == "REQUIRE_FULL_PASS"
            and parent["object_resolution"] == "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"
            and same(contract["parent_repair"]["source"], parent["source"])
            and same(contract["parent_repair"]["old_rejected_source"], old_parent["source"])
            and same(contract["parent_repair"]["original_failed_receipt"], pins["original_parent_receipt"])
            and contract["parent_repair"]["same_public_headers_imports_audits"] is True,
            "same-run repaired Geometry must pass before Observation local entry")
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
        "original_owner_admission": {
            "status": "ACCEPTED_BY_ORIGINAL_RUN", "complete_original_admission": admitted,
            "original_authority_container": pins["original_actual_authority"],
            "original_raw_admission": pins["original_raw_admission"],
            "original_owner_anchor": original["owner_anchor"], "accepted_root_bindings": summary["root_bindings"]},
        "original_summary_record": contract["original_summary_record"], "original_summary_row": row,
        "original_native_entries": 0, "zero_entry_evidence": pins,
        "zero_entry_control_flow": "EXACT_ORIGINAL_SEQUENTIAL_RUN_COHORT_BLOCKED_TARGET3_AFTER_TARGET2_REJECTION",
        "original_binding_run_id_preserved_as_string": True, "original_failure_status_preserved": True,
        "current_dependency_plan": current_plan, "recursive_continuation": False}
    require(len(authority) == 25, "continuation authority shape changed")
    validated = {source_ids[1]: authority}
    require(set(validated) == set(CONTINUED_SOURCES), "sole held-source authority map changed")
    ZERO_ENTRY_AUTHORITIES.clear()
    ZERO_ENTRY_AUTHORITIES.update(validated)
    write_json("original_zero_entry/validated_authorities.json", validated)
    return validated


