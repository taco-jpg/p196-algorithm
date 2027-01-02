def validate_zero_entry_evidence():
    global ZERO_ENTRY_CONTROLLER_BYTES
    def same(a, b):
        return json.dumps(a, sort_keys=True, separators=(",", ":")) == json.dumps(b, sort_keys=True, separators=(",", ":"))
    def require(value, message):
        if not value:
            raise RuntimeError("History FOUR held attachment: " + message)
    policy = ZERO_ENTRY_POLICY
    require(ZERO_ENTRY_POLICY_PIN == {"bytes": 91125, "sha256": "d6cd8d642f569bf108280ba748f5ab202d82515e15231b95e7884598c381dfe1", "git_blob": "578963c9f260ad28c4ee9e72454efb728b37a827"},
            "selected policy identity changed")
    reviewed, _ = pinned_json(ZERO_ENTRY_POLICY_PIN, "Reviewed held attachment policy")
    require(same(policy, reviewed) and same(policy, M["zero_entry_continuation_policy"]),
            "complete reviewed policy changed")
    pins = policy["pins"]
    require(set(pins) == {"original_controller", "original_manifest", "original_source_catalog",
        "original_provider_catalog", "terminal_summary", "adoption", "terminal_metadata",
        "original_actual_authority", "original_gap_receipt", "original_parent_receipt",
        "original_safe_receipt", "original_creation_custody_4", "original_binding_4",
        "original_raw_admission", "original_admission_parsed", "parent_repair_delta",
        "gap_repair_delta", "parent_repair_peer", "gap_repair_peer"},
        "all nineteen original inputs are mandatory")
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
            value, raw = pinned_json(pin, "Original held attachment " + name)
            values[name] = value
        raw_values[name] = raw
    old_run, old_job, old_head = "53272308018", 164975615276, "88ef18c4f8116e131a5104be00f0c0854aeef00a"
    source_ids = ("08a08efcb18dd68cc75d03d783bac603433e2f53",
        "f66276ad5134aef8292251d85c426f079b8e161d",
        "b832173d2245d747840f2706c2589c1295170d18",
        "b87bf2295d6699bb25c02b38ec8797bf7e65a0c7")
    old_ids = ("8caeee1750a4a215143583713f785010618b5e02",
        "8cc71805ad7009bd698a8f78d9960bd8eceff325",
        "ee5198cc2dae7b14bb2b6075bf717bf83cae8238", source_ids[2])
    require(type(policy["original_run_id"]) is str and policy["original_run_id"] == old_run
        and type(policy["original_job_id"]) is int and policy["original_job_id"] == old_job
        and policy["original_head"] == old_head
        and tuple(TARGET_SOURCES) == source_ids
        and tuple(CONTINUED_SOURCES) == (source_ids[2],)
        and len(TARGETS) == len(TARGET_SPECS) == len(CATALOG["sources"]) == 4
        and len(policy["source_contracts"]) == 1, "exact four-target selection changed")
    require(policy["maximum_continuation_claims_per_source"] == 1
        and policy["maximum_total_compiler_entries_per_source"] == 1
        and policy["recursive_continuation"] is False and policy["old_run_retry"] is False
        and policy["old_global_file_overwrites"] == 0
        and policy["original_admission_accepted"] is True
        and policy["original_admission_failure"] is None
        and policy["fresh_target_indices"] == [1, 2, 4]
        and policy["continued_target_indices"] == [3]
        and policy["no_new_native_authority"] is True, "one-time continuation boundary changed")
    require(GLOBAL_ENTRY_PREFIX == policy["global_entry_prefix"]
        and CONTINUATION_PREFIX == CONTINUATION_ENTRY_PREFIX == policy["continuation_entry_prefix"],
        "global or continuation path prefix changed")
    original, old_catalog = values["original_manifest"], values["original_source_catalog"]
    old_providers, summary = values["original_provider_catalog"], values["terminal_summary"]
    terminal, adoption = values["terminal_metadata"], values["adoption"]
    actual, admission = values["original_actual_authority"], values["original_admission_parsed"]
    require(original["status"] == "ROOT_FROZEN_FOR_ONE_EXECUTION"
        and same(original["controller_identity"], pins["original_controller"])
        and same(original["source_catalog"], pins["original_source_catalog"])
        and same(original["provider_catalog"], pins["original_provider_catalog"])
        and same(original["runtime"], M["runtime"])
        and same(original["checker"], M["checker"])
        and same(original["limits"], PINNED_LIMITS) and same(PINNED_LIMITS, M["limits"])
        and same(PINNED_LIMITS, {"address_space_bytes": 8589934592, "per_process_seconds": 1200, "threads": 1})
        and same(original["standard_object_catalog"], M["standard_object_catalog"])
        and original["workflow_path"] == policy["original_workflow_path"]
        and original["workflow_job_name"] == policy["original_job_name"]
        and original["owner_anchor"] == policy["original_owner_anchor"] == 8297535583
        and M["owner_anchor"] == 8302706624
        and original["claim_marker"] == policy["original_claim_marker"]
        and old_catalog["source_count"] == len(old_catalog["sources"]) == 4,
        "original frozen runtime or historical owner changed")
    require(same(M["source_catalog"], policy["current_source_catalog"])
        and same(M["provider_catalog"], policy["current_copy_base"])
        and CATALOG["source_count"] == 4 and CATALOG["copied_context_count"] == 24
        and CATALOG["actual_selected_required_union"] == 24
        and CATALOG["retained_unused_providers"] == 0
        and CATALOG["audit_vector"] == [1, 11, 2, 5]
        and policy["current_context_count"] == policy["current_required_count"] == 24
        and policy["current_unused_count"] == policy["current_donor_count"] == 0
        and same(CATALOG["selected_target_dependencies"], policy["current_same_run_edges"])
        and [(e["consumer_index"], e["provider_index"]) for e in policy["current_same_run_edges"]] == [(3, 2), (4, 2)]
        and all(e["source"]["git_blob"] == source_ids[1] and e["required_status"] == "REQUIRE_FULL_PASS"
                for e in policy["current_same_run_edges"]), "current four-source graph changed")
    old_rows = old_providers["accepted_pairs"] + old_providers["compiled_proof_providers"] + old_providers["native_inline_providers"]
    rows = PROVIDERS["accepted_pairs"] + PROVIDERS["compiled_proof_providers"] + PROVIDERS["native_inline_providers"]
    contract = policy["source_contracts"][0]
    safe = rows[-1]
    require(SAFE_COPY_VALIDATED is True and old_providers["count"] == len(old_rows) == 23
        and PROVIDERS["count"] == len(rows) == 24 and same(rows[:23], old_rows)
        and PROVIDERS["donors"] == [] and PROVIDERS["native_inline_providers"] == []
        and safe["module"] == "P196.OriginalCountObserver.HistoryTenBadSafeAncestry"
        and same(safe["source"], contract["copied_safe_parent"]["source"])
        and same(safe["qualified_receipt"], pins["original_safe_receipt"])
        and same(safe["root_adoption"], pins["adoption"])
        and same(safe["source"], values["original_safe_receipt"]["source"])
        and same(safe["object"], values["original_safe_receipt"]["object"])
        and same(safe["imports"], values["original_safe_receipt"]["imports"]),
        "copied Safe parent must already pass its separate exact qualification")
    for index, (target, row) in enumerate(zip(TARGETS, CATALOG["sources"]), 1):
        require(target["module"] == row["module"]
            and same(target["source"], row["source_identity"])
            and target["source"]["git_blob"] == source_ids[index - 1]
            and target["source_utf8"] == row["full_source_utf8"]
            and target["imports"] == row["imports"] and target["audits"] == row["exact_ordered_audit_names"]
            and target["imported_audits"] == row["exact_ordered_imported_audit_names"]
            and target["imported_type_check_names"] == row["imported_type_check_names"]
            and target["entry_kind"] == row["entry_kind"]
            and target["entry_kind"] == ("ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION" if index == 3 else "FRESH_ORIGINAL_FIRST_COMPILATION"),
            "current target/catalogue join changed")
        checked(target["source_utf8"].encode(), target["source"], "Current exact source")
        checked(row["imported_audit_source_utf8"].encode(), row["imported_audit_source_identity"], "Current exact typed driver")
    text = ZERO_ENTRY_CONTROLLER_BYTES.decode("utf-8")
    require(set(policy["original_entry_invariant_functions"]) == {
        "main", "run_cohort", "check_target", "reserve_original", "record_unentered",
        "finish_unentered", "await_root_bindings"}, "original control witness set changed")
    for name, witness in policy["original_entry_invariant_functions"].items():
        fragment = witness["text"]
        checked(fragment.encode(), witness["identity"], "Original source entry control " + name)
        require(fragment.startswith("def " + name + "(") and text.count(fragment) == 1,
            "original complete function witness changed")
    require(text.count("        check_target(index, target, lean, checker, env)\n") == 1
        and text.count("        run_cohort(lean, checker, env)\n") == 1
        and text.count("        await_root_bindings()\n") == 1
        and text.index("        await_root_bindings()\n") < text.index("        run_cohort(lean, checker, env)\n")
        and 'record_unentered(index, target, "UNENTERED_BLOCKED", blockers)\n            continue\n        check_target(' in text,
        "original blocker precedes every source entry")
    unwrapped = {}
    for name in ("run", "jobs", "artifacts"):
        wrapped = terminal[name]
        require(wrapped.get("isError") is False and isinstance(wrapped.get("structuredContent"), dict)
            and isinstance(wrapped["structuredContent"].get("content"), str),
            "original terminal metadata wrapper changed")
        unwrapped[name] = json.loads(wrapped["structuredContent"]["content"])
    run, jobs, artifacts = unwrapped["run"], unwrapped["jobs"], unwrapped["artifacts"]
    require(type(run["id"]) is int and run["id"] == int(old_run) and run["run_attempt"] == 1
        and run["head_sha"] == old_head and run["head_branch"] == "main" and run["event"] == "push"
        and run["status"] == "completed" and run["conclusion"] == "failure"
        and run["workflow_id"] == policy["original_workflow_id"]
        and run["path"] == policy["original_workflow_path"]
        and jobs["total_count"] == len(jobs["jobs"]) == 1,
        "completed original run changed")
    job = jobs["jobs"][0]
    require(job["id"] == old_job and job["run_id"] == int(old_run) and job["head_sha"] == old_head
        and job["name"] == policy["original_job_name"] and job["status"] == "completed"
        and job["conclusion"] == "failure"
        and artifacts["total_count"] == len(artifacts["artifacts"]) == 10
        and all(a["workflow_run"]["id"] == int(old_run) and a["workflow_run"]["head_sha"] == old_head
                and "-target004-" not in a["name"] for a in artifacts["artifacts"]),
        "original job or absent held-source artifact boundary changed")
    statuses = ["COMPILE_OR_INLINE_AUDIT_REJECTED", "COMPILE_OR_INLINE_AUDIT_REJECTED",
        "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS", "UNENTERED_BLOCKED"]
    require(summary["run_id"] == old_run and summary["head"] == old_head
        and summary["status"] == "COMPLETE_WITH_REJECTIONS_OR_UNENTERED"
        and summary["accepted_provider_compiles"] == summary["accepted_provider_replays"] == 0
        and len(summary["targets"]) == 4
        and [r["source"]["git_blob"] for r in summary["targets"]] == list(old_ids)
        and [r["status"] for r in summary["targets"]] == statuses == policy["original_terminal_statuses"]
        and [r["invocations"] for r in summary["targets"]] == [1, 1, 1, 0]
        and same([{k: r[k] for k in ("module", "source", "status", "invocations", "original_entry")}
                  for r in summary["targets"]], policy["original_original_source_outcomes"]),
        "exact original per-source outcomes changed")
    require(type(adoption["run"]) is int and adoption["run"] == int(old_run)
        and adoption["job"] == old_job and adoption["head"] == old_head
        and adoption["status"] == "ONE_FULL_NATIVE_PASS_TWO_REJECTIONS_ONE_UNENTERED"
        and same(adoption["frozen_manifest"], pins["original_manifest"])
        and same(adoption["controller"], pins["original_controller"])
        and same(adoption["actual_authority"], pins["original_actual_authority"])
        and same(adoption["terminal_metadata"], pins["terminal_metadata"])
        and same(adoption["original_summary"], pins["terminal_summary"])
        and len(adoption["accepted_targets"]) == 1
        and [x["index"] for x in adoption["rejected_targets"]] == [1, 2]
        and adoption["accepted_targets"][0]["index"] == 3
        and same(adoption["accepted_targets"][0]["receipt"], pins["original_safe_receipt"])
        and same(adoption["held_target"], contract["Root_adoption_outcome"]),
        "Root mixed result and held-target adoption changed")
    for i, name in enumerate(("original_gap_receipt", "original_parent_receipt", "original_safe_receipt")):
        receipt, row = values[name], summary["targets"][i]
        require(receipt["module"] == row["module"] and same(receipt["source"], row["source"])
            and receipt["status"] == receipt["verification_status"] == row["status"]
            and receipt["invocations"] == row["invocations"] == 1
            and same(receipt["original_entry"], row["original_entry"])
            and same(receipt["input_manifest"], pins["original_manifest"])
            and same(receipt["source_catalog"], pins["original_source_catalog"])
            and receipt["source_commit"] == old_head
            and receipt["accepted_provider_compiles"] == receipt["accepted_provider_replays"] == 0,
            "original entered receipt and summary must match exactly")
    require(same(adoption["rejected_targets"][0]["receipt"], pins["original_gap_receipt"])
        and same(adoption["rejected_targets"][1]["receipt"], pins["original_parent_receipt"])
        and same(adoption["accepted_targets"][0]["source"], safe["source"])
        and same(adoption["accepted_targets"][0]["object"], safe["object"]),
        "original accepted/rejected receipt identities changed")
    raw_admission = raw_values["original_raw_admission"].decode("utf-8")
    begin, end = policy["original_admission_begin"], policy["original_admission_end"]
    require(raw_admission.count(begin) == raw_admission.count(end) == 1
        and raw_admission.index(begin) < raw_admission.index(end), "original admission delimiters changed")
    inner = raw_admission[raw_admission.index(begin) + len(begin):raw_admission.index(end)].strip()
    require(same(json.loads(inner), admission)
        and set(admission) == {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "entries"}
        and admission["schema"] == policy["original_admission_schema"]
        and admission["repository"] == "taco-jpg/p196-algorithm"
        and type(admission["run_id"]) is str and admission["run_id"] == old_run
        and type(admission["run_attempt"]) is int and admission["run_attempt"] == 1
        and admission["head"] == old_head and same(admission["manifest"], pins["original_manifest"])
        and [e["source_git_blob"] for e in admission["entries"]] == list(old_ids),
        "complete accepted original four-success admission changed")
    render = actual["render_input"]
    require(same(actual["manifest"], pins["original_manifest"])
        and same(actual["controller"], pins["original_controller"])
        and same(render["manifest"], original) and same(render["manifest_identity"], pins["original_manifest"])
        and render["manifest_utf8"] == raw_values["original_manifest"].decode("utf-8")
        and same(render["catalog"], old_catalog)
        and render["catalog_utf8"] == raw_values["original_source_catalog"].decode("utf-8")
        and same(render["providers"], old_providers)
        and render["provider_catalog_utf8"] == raw_values["original_provider_catalog"].decode("utf-8")
        and same(render["original_successes"], actual["original_successes"])
        and same(actual["rendered"]["admission"], admission)
        and actual["rendered"]["raw_admission"] == raw_admission
        and actual["rendered"]["repository_mutations_performed"] == 0
        and actual["rendered"]["native_processes_performed"] == 0
        and len(actual["original_successes"]) == len(actual["rendered"]["files"]) == 4,
        "complete original render/create custody changed")
    require(actual["run"]["id"] == render["run"]["id"] == int(old_run)
        and actual["run"]["head_sha"] == render["run"]["head_sha"] == old_head
        and actual["jobs"]["jobs"][0]["id"] == render["jobs"]["jobs"][0]["id"] == old_job
        and render["probe"]["id"] == policy["original_probe_artifact"] == summary["audit_probe"]["carrier"]["artifact_id"]
        and render["context"]["id"] == policy["original_context_artifact"] == summary["initial_context_carrier"]["artifact_id"],
        "original activation/probe/context identity changed")
    for i, (success, file, entry, old_target) in enumerate(zip(actual["original_successes"],
            actual["rendered"]["files"], admission["entries"], old_catalog["sources"]), 1):
        args, response, commit = success["arguments"], success["original_response"], success["full_creation_commit"]
        binding = file["binding"]
        require(success["tool"] == "mcp__codex_apps__github_create_file"
            and success["source_git_blob"] == old_ids[i - 1]
            and set(args) == {"repository_full_name", "branch", "path", "message", "content"}
            and args["repository_full_name"] == "taco-jpg/p196-algorithm" and args["branch"] == "main"
            and file["target_index"] == i
            and args["path"] == file["path"] == GLOBAL_ENTRY_PREFIX + "/" + old_ids[i - 1] + ".json"
            and args["content"] == file["content_utf8"] and same(json.loads(args["content"]), binding)
            and len(binding) == 31 and same(binding["source"], old_target["source_identity"])
            and binding["module"] == old_target["module"]
            and binding["ordered_audits"] == old_target["exact_ordered_audit_names"],
            "original complete create-only source binding changed")
        checked(args["content"].encode(), file["content_identity"], "Original full binding bytes")
        require(response.get("isError") is False and set(response["structuredContent"]) == {"commit_sha"}
            and response["structuredContent"]["commit_sha"] == commit["sha"]
            and len(commit["parents"]) == 1 and len(commit["files"]) == 1
            and commit["files"][0]["filename"] == file["path"] and commit["files"][0]["status"] == "added"
            and commit["files"][0]["sha"] == file["content_identity"]["git_blob"]
            and summary["root_bindings"][old_ids[i - 1]] == commit["sha"]
            and entry["source_git_blob"] == old_ids[i - 1] and entry["tool"] == success["tool"]
            and same(entry["request"], {"repository_full_name": "taco-jpg/p196-algorithm", "branch": "main",
                "path": file["path"], "content_identity": file["content_identity"], "sha_argument_supplied": False})
            and entry["response_disposition"] == "ORIGINAL_SUCCESS_RESULT_COLLECTED"
            and same(entry["response"], response["structuredContent"]),
            "original supported success/single-added commit/admission changed")
        require(binding["schema"] == policy["original_binding_schema"]
            and binding["status"] == "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT"
            and binding["repository"] == "taco-jpg/p196-algorithm" and binding["branch"] == "main"
            and type(binding["run_id"]) is str and binding["run_id"] == old_run
            and type(binding["run_attempt"]) is int and binding["run_attempt"] == 1
            and binding["head"] == old_head and binding["job_id"] == old_job
            and binding["workflow_id"] == policy["original_workflow_id"]
            and binding["workflow_path"] == policy["original_workflow_path"]
            and binding["job_name"] == policy["original_job_name"]
            and binding["owner_anchor"] == policy["original_owner_anchor"]
            and binding["claim_marker"] == policy["original_claim_marker"]
            and same(binding["manifest"], pins["original_manifest"])
            and same(binding["controller"], pins["original_controller"])
            and same(binding["source_catalog"], pins["original_source_catalog"])
            and same(binding["provider_catalog"], pins["original_provider_catalog"])
            and binding["verification_scope"] == old_target["verification_scope"]
            and binding["proof_claim"] == old_target["proof_claim"]
            and binding["max_original_compiler_entries"] == 1
            and binding["probe_artifact"] == policy["original_probe_artifact"]
            and binding["initial_context_artifact"] == policy["original_context_artifact"]
            and binding["fresh_dependency_policy"] == original["fresh_dependency_policy"]
            and binding["excluded_prior_sources"] == original["excluded_prior_source_ids"]
            and binding["prior_http403_not_resolved_or_retried"] is True
            and binding["root_create_only_file_required"] is True
            and binding["global_entry_path"] == file["path"], "all original binding fields must retain old authority")
    target, current = TARGETS[2], CATALOG["sources"][2]
    old_target, row = old_catalog["sources"][3], summary["targets"][3]
    binding, custody = values["original_binding_4"], values["original_creation_custody_4"]
    adopted = adoption["held_target"]
    require(contract["source"]["git_blob"] == source_ids[2]
        and contract["original_target_index"] == 4 and contract["current_target_index"] == 3
        and contract["original_status"] == row["status"] == "UNENTERED_BLOCKED"
        and contract["original_native_entries"] == row["invocations"] == 0
        and type(row["invocations"]) is int and row["original_entry"] is None
        and contract["original_entry"] is None and row["verification_status"] is None
        and row["blocked_by"] == contract["original_blocked_by"] == [TARGETS[1]["module"]]
        and same(row, contract["original_summary_record"])
        and same(adopted, contract["Root_adoption_outcome"])
        and adopted["status"] == row["status"] and adopted["invocations"] == 0
        and adopted["original_entry"] is None
        and same(adopted["global_binding"], pins["original_binding_4"])
        and adopted["global_binding_commit"] == contract["original_binding_commit"]
        and same(adopted["global_binding_custody"], pins["original_creation_custody_4"]),
        "held-target zero row and distinct Root ledger record changed")
    for key in ("module", "full_source_utf8", "imports", "exact_ordered_audit_names",
        "imported_type_check_names", "imported_audit_source_utf8",
        "imported_audit_source_identity", "verification_scope", "proof_claim", "source_review"):
        require(same(current[key], old_target[key]), "unchanged held source scope/driver/review changed: " + key)
    require(current["exact_ordered_imported_audit_names"] ==
        [name.rsplit(".", 1)[-1] for name in old_target["exact_ordered_imported_audit_names"]],
        "held imported audit name normalization changed")
    require(same(current["source_identity"], old_target["source_identity"])
        and same(current["source_identity"], contract["source"])
        and current["native_entries_at_preparation"] == 0
        and contract["ordered_audits"] == target["audits"]
        and contract["imported_type_names"] == [x["name"] for x in current["full_imported_type_assertions"]]
        and same(contract["imported_type_driver"], current["imported_audit_source_identity"]),
        "held source identity or full typed driver changed")
    args, response, commit = custody["arguments"], custody["original_response"], custody["full_creation_commit"]
    readback = custody["full_file_readback"]
    require(custody["tool"] == "mcp__codex_apps__github_create_file"
        and custody["source_git_blob"] == source_ids[2]
        and same(custody["binding"], binding)
        and same(custody["binding_identity"], pins["original_binding_4"])
        and args["content"] == raw_values["original_binding_4"].decode("utf-8")
        and same(custody["binding_identity"], contract["original_binding_identity"])
        and same(actual["original_successes"][3], {k: custody[k] for k in
            ("tool", "source_git_blob", "arguments", "original_response", "full_creation_commit")})
        and same(actual["rendered"]["files"][3]["binding"], binding)
        and response["structuredContent"]["commit_sha"] == contract["original_binding_commit"] == commit["sha"]
        and commit["parents"][0]["sha"] == custody["absence_head"]
        and readback.get("isError") is False
        and readback["structuredContent"]["content"] == args["content"]
        and readback["structuredContent"]["sha"] == pins["original_binding_4"]["git_blob"]
        and custody["full_commit_response"].get("isError") is False
        and same(json.loads(custody["full_commit_response"]["structuredContent"]["content"]), commit),
        "whole held creation/readback custody changed")
    require(binding["global_entry_path"] == contract["original_global_path"]
        and contract["current_continuation_path"] == CONTINUATION_PREFIX + "/" + source_ids[2] + ".json"
        and same(binding["direct_project_dependency_plan"], contract["original_dependency_plan"])
        and len(contract["original_dependency_plan"]) == 2
        and [p["source"]["git_blob"] for p in contract["original_dependency_plan"]] == [old_ids[2], old_ids[1]]
        and [p["target_index"] for p in contract["original_dependency_plan"]] == [3, 2]
        and all(p["kind"] == "PLANNED_EARLIER_FRESH_TARGET" for p in contract["original_dependency_plan"]),
        "original Safe/Bad selected-parent plan changed")
    current_plan = direct_dependency_plan(target)
    require(same(current_plan, contract["current_dependency_plan"]) and len(current_plan) == 2
        and current_plan[0]["kind"] == "COPIED_EXACT_PROVIDER"
        and current_plan[0]["module"] == safe["module"]
        and same(current_plan[0]["source"], safe["source"]) and same(current_plan[0]["object"], safe["object"])
        and current_plan[1]["kind"] == "PLANNED_EARLIER_FRESH_TARGET"
        and current_plan[1]["module"] == TARGETS[1]["module"]
        and same(current_plan[1]["source"], TARGETS[1]["source"])
        and current_plan[1]["target_index"] == 2
        and current_plan[1]["ordered_audits"] == TARGETS[1]["audits"]
        and current_plan[1]["required_status"] == "REQUIRE_FULL_PASS"
        and current_plan[1]["object_resolution"] == "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY",
        "current copied-Safe then same-run-fresh-Bad plan changed")
    repair = contract["ancestor_repair"]
    pd, gd = values["parent_repair_delta"], values["gap_repair_delta"]
    pp, gp = values["parent_repair_peer"], values["gap_repair_peer"]
    require(same(repair["source"], TARGETS[1]["source"])
        and same(repair["old_rejected_source"], old_catalog["sources"][1]["source_identity"])
        and same(repair["original_failed_receipt"], pins["original_parent_receipt"])
        and same(repair["delta"], pins["parent_repair_delta"])
        and same(repair["repair_peer"], pins["parent_repair_peer"])
        and same(pd["old_identity"], repair["old_rejected_source"])
        and same(pd["new_identity"], repair["source"])
        and same(pp["source"], repair["source"]) and same(pp["delta"], pins["parent_repair_delta"])
        and pp["status"] == "CLOSED_DISTINCT_SOURCE_REVIEW_NATIVE_PENDING"
        and same(gd["old_source"], old_catalog["sources"][0]["source_identity"])
        and same(gd["new_source"], TARGETS[0]["source"])
        and same(gp["source"], TARGETS[0]["source"]) and same(gp["delta"], pins["gap_repair_delta"])
        and gp["status"] == "CLOSED_NARROW_DISTINCT_SOURCE_REVIEW_NATIVE_PENDING",
        "exact fresh-repair lineage changed")
    require(repair["retained_original_public_audits"] == old_catalog["sources"][1]["exact_ordered_audit_names"]
        and TARGETS[1]["audits"] == repair["retained_original_public_audits"] + repair["added_public_audits"]
        and len(TARGETS[1]["audits"]) == 11
        and same(repair["original_driver"], old_catalog["sources"][1]["imported_audit_source_identity"])
        and same(repair["current_driver"], CATALOG["sources"][1]["imported_audit_source_identity"])
        and same(pd["driver"]["new_identity"], repair["current_driver"])
        and same(pp["driver"], repair["current_driver"])
        and CATALOG["sources"][1]["imports"] == old_catalog["sources"][1]["imports"],
        "Bad retains ten original types and adds exactly the selected eleventh type")
    for old_source, new_source, operations, position, sequential in (
        (old_catalog["sources"][1]["full_source_utf8"], CATALOG["sources"][1]["full_source_utf8"], pd["spans"], "old_start", False),
        (old_catalog["sources"][0]["full_source_utf8"], CATALOG["sources"][0]["full_source_utf8"], gd["operations"], "start_utf16", True)):
        # Bad offsets refer to the original source; Gap offsets refer to each successive text.
        # Both records use UTF16 code units, not Python code-point offsets.
        raw = old_source.encode("utf-16-le")
        ordered = operations if sequential else sorted(operations, key=lambda x: x[position], reverse=True)
        for edit in ordered:
            start = 2 * edit[position]
            before, after = edit["before"].encode("utf-16-le"), edit["after"].encode("utf-16-le")
            require(raw[start:start + len(before)] == before, "exact repair old span changed")
            raw = raw[:start] + after + raw[start + len(before):]
        require(raw.decode("utf-16-le") == new_source, "complete exact repaired source changed")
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
    validated = {source_ids[2]: authority}
    ZERO_ENTRY_AUTHORITIES.clear()
    ZERO_ENTRY_AUTHORITIES.update(validated)
    write_json("original_zero_entry/validated_authorities.json", validated)
    return validated
