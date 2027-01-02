def validate_zero_entry_evidence():
    global ZERO_ENTRY_CONTROLLER_BYTES

    def same(left, right):
        return json.dumps(left, sort_keys=True, separators=(",", ":")) == json.dumps(right, sort_keys=True, separators=(",", ":"))

    def require(condition, label):
        if not condition:
            raise RuntimeError("Original stage33 SIX four-held continuation: " + label)

    def captured_text(response, label):
        require(isinstance(response, dict) and response.get("isError") is False
                and isinstance(response.get("structuredContent"), dict)
                and isinstance(response["structuredContent"].get("content"), str),
                label + " complete connector capture")
        return response["structuredContent"]["content"]

    policy = ZERO_ENTRY_POLICY
    require(same(M["zero_entry_continuation_policy"], policy),
            "the complete reviewed and frozen continuation policies differ")
    pins, values, raw_values = policy["pins"], {}, {}
    require(len(pins) == 15, "the fifteen exact original text inputs differ")
    for name, pin in pins.items():
        if name in ("original_controller", "original_admission"):
            if name not in ZERO_ENTRY_RAW_CACHE:
                ZERO_ENTRY_RAW_CACHE[name] = blob(pin["git_blob"])
            raw = ZERO_ENTRY_RAW_CACHE[name]
            checked(raw, pin, "Original stage33 " + name)
            if name == "original_controller":
                ZERO_ENTRY_CONTROLLER_BYTES = raw
        else:
            value, raw = pinned_json(pin, "Original stage33 zero-entry " + name)
            values[name] = value
        raw_values[name] = raw
        suffix = ".py" if name == "original_controller" else ".txt" if name == "original_admission" else ".json"
        path = EVIDENCE / "original_zero_entry" / (name + suffix)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)

    original, old_catalog = values["original_manifest"], values["original_source_catalog"]
    old_providers, summary = values["original_provider_catalog"], values["terminal_summary"]
    adoption = values["adoption"]
    old_run, old_job, old_head = "53228515945", 164835776800, "8ce9698eedb8a38fe71c62635aa89ae305c6bd5f"
    old_indices, current_indices = [2, 4, 5, 6], [2, 3, 4, 5]
    old_ids = [
        "0090cae452815e673d5cae15f407dfadf7060fd1",
        "deefa852a33bb36b3453898fae41bbe482581f65",
        "544a3eaefcee1d7be43e7379253c783bea3f09a0",
        "81c24ad8b1b0c5de670a61e5593f8c045ab45866",
        "eb6427cbfece9037750ae3695212b676c13b1303",
        "d144cb12e030ff07054a1e98d8aeba520c99434f",
    ]
    selected_ids = ["994a7e69a80cafe30ba2e1c873d86e76fa3ee70b"] + [old_ids[i - 1] for i in old_indices]
    require(type(policy["original_run_id"]) is str and policy["original_run_id"] == old_run
            and type(policy["original_job_id"]) is int and policy["original_job_id"] == old_job
            and policy["original_head"] == old_head and RUN != old_run and HEAD != old_head
            and len(TARGETS) == 5 and len(TARGET_SPECS) == 5
            and list(TARGET_SOURCES) == selected_ids
            and list(CONTINUED_SOURCES) == selected_ids[1:]
            and policy["original_continued_target_indices"] == old_indices
            and policy["continued_target_indices"] == current_indices and policy["fresh_target_indices"] == [1]
            and policy["maximum_continuation_claims_per_source"] == 1
            and policy["maximum_total_compiler_entries_per_source"] == 1
            and policy["recursive_continuation"] is False and policy["old_run_retry"] is False
            and policy["old_global_file_overwrites"] == 0,
            "only fresh994a and original2/4/5/6 to current2/3/4/5 are permitted")
    require(policy["original_binding_schema"] == "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2"
            and policy["current_binding_schema"] == "FFBA_ROOT_CONNECTOR_ACTUAL17_ZERO_ENTRY_CONTINUATION_FILE_V1"
            and policy["current_admission_schema"] == "FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1"
            and policy["continuation_entry_schema"] == "FFBA_ROOT_CREATE_FILE_ACTUAL17_CONTINUATION_READBACK_V1"
            and policy["continuation_receipt_schema"] == "FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1"
            and GLOBAL_ENTRY_PREFIX == policy["global_entry_prefix"]
            and CONTINUATION_PREFIX == policy["continuation_entry_prefix"],
            "the established continuation schemas or paths changed")
    contracts = policy["source_contracts"]
    require(len(contracts) == 4 and [c["source"]["git_blob"] for c in contracts] == selected_ids[1:]
            and all(type(c["original_target_index"]) is int and type(c["current_target_index"]) is int for c in contracts)
            and [c["original_target_index"] for c in contracts] == old_indices
            and [c["current_target_index"] for c in contracts] == current_indices,
            "the exact noncontiguous original index mapping differs")
    require(original["status"] == "ROOT_FROZEN_FOR_ONE_EXECUTION"
            and same(original["controller_identity"], pins["original_controller"])
            and same(original["source_catalog"], pins["original_source_catalog"])
            and same(original["provider_catalog"], pins["original_provider_catalog"])
            and same(original["runtime"], PINNED_RUNTIME) and same(original["checker"], PINNED_CHECKER)
            and same(original["limits"], PINNED_LIMITS)
            and same(original["standard_object_catalog"], M["standard_object_catalog"])
            and original["workflow_path"] == policy["original_workflow_path"]
            and original["workflow_job_name"] == policy["original_job_name"]
            and original["owner_anchor"] == policy["original_owner_anchor"]
            and original["claim_marker"] == policy["original_claim_marker"]
            and original["source_selection"]["source_count"] == 6 and len(old_catalog["sources"]) == 6
            and [t["source_identity"]["git_blob"] for t in old_catalog["sources"]] == old_ids
            and original["provider_policy"]["count"] == 22,
            "the original frozen runtime, six-source order or copied context differs")
    old_rows = old_providers["accepted_pairs"] + old_providers["compiled_proof_providers"]
    current_rows = PROVIDERS["accepted_pairs"] + PROVIDERS["compiled_proof_providers"]
    require(same(current_rows[:22], old_rows) and same(current_rows[-1], WORDS_PROVIDER_SPEC)
            and len(current_rows) == 23 and old_providers["count"] == 22
            and len(old_providers["accepted_pairs"]) == 12 and len(old_providers["compiled_proof_providers"]) == 10
            and old_providers["native_inline_providers"] == [] and old_providers["donors"] == []
            and PROVIDERS["accepted_pairs"] == old_providers["accepted_pairs"]
            and PROVIDERS["native_inline_providers"] == [] and PROVIDERS["donors"] == []
            and old_providers["topological_order"] == [v["module"] for v in old_rows]
            and PROVIDERS["topological_order"] == [v["module"] for v in current_rows]
            and len({v["module"] for v in current_rows}) == 23
            and PROVIDERS["required_union"] == 23 and PROVIDERS["unused_providers"] == 0
            and same(policy["current_copy_base"], pins["original_provider_catalog"])
            and same(M["source_catalog"], policy["current_source_catalog"])
            and policy["current_context_count"] == 23 and policy["current_donor_count"] == 0
            and policy["current_required_count"] == 23 and policy["current_unused_count"] == 0
            and WORDS_COPY_VALIDATED is True,
            "the original22 copies plus the separately qualified accepted Words copy differ")
    require(CATALOG["schema"] == "FFBA_PADDED_ARTIFACT_ONLY_SOURCE_CATALOG_V1"
            and CATALOG["source_count"] == 5 and CATALOG["copied_context_count"] == 23
            and CATALOG["actual_selected_required_union"] == 23 and CATALOG["retained_unused_providers"] == 0
            and CATALOG["total_union_after_all_selected_PASS"] == 28
            and CATALOG["audit_vector"] == [13, 6, 7, 6, 0]
            and [t["source"]["git_blob"] for t in TARGETS] == selected_ids,
            "the current five-source catalog scope differs")

    overlays = policy["selected_parent_overlays"]
    require(len(overlays) == 1, "only the measured failed CompactMachine repair is permitted")
    overlay, parent, parent_spec, old_parent = overlays[0], TARGETS[0], TARGET_SPECS[0], old_catalog["sources"][0]
    require(overlay["all_public_statements_imports_and_audits_literal"] is True
            and overlay["original_source_reentry"] is False
            and overlay["current_parent_must_pass_before_child_entry"] is True
            and overlay["copied_parent_assumption"] is False
            and same(overlay["original_source"], old_parent["source_identity"])
            and same(overlay["selected_source"], parent["source"])
            and same(parent_spec["source"], parent["source"])
            and parent["module"] == old_parent["module"] == overlay["module"]
            and parent["imports"] == old_parent["imports"]
            and parent["audits"] == old_parent["exact_ordered_audit_names"]
            and parent["imported_audits"] == old_parent["exact_ordered_imported_audit_names"]
            and parent["verification_scope"] == old_parent["verification_scope"]
            and parent["proof_claim"] == old_parent["proof_claim"]
            and parent["entry_kind"] == "FRESH_ORIGINAL_FIRST_COMPILATION"
            and parent["module"] not in {v["module"] for v in current_rows}
            and old_ids[0] in EXCLUDED_PRIOR_SOURCES and selected_ids[0] not in EXCLUDED_PRIOR_SOURCES
            and same(parent["source_review"]["PEER"], overlay["current_source_peer"])
            and same(parent["source_review"]["exact_delta"], overlay["delta"])
            and same(parent_spec["predecessor"], parent["predecessor"])
            and same(parent["predecessor"]["source"], old_parent["source_identity"])
            and same(parent["predecessor"]["complete_receipt"], pins["original_failed_parent_receipt"])
            and same(parent["predecessor"]["Root_adoption"], pins["adoption"]),
            "the fresh repair or original consumed-source authority differs")
    checked(parent["source_utf8"].encode(), overlay["selected_source"], "Selected compact repair source")
    delta = values["selected_parent_delta"]
    require(overlay["delta_pin_key"] == "selected_parent_delta"
            and same(overlay["delta"], pins["selected_parent_delta"])
            and same(delta["original"], overlay["original_source"])
            and same(delta["selected"], overlay["selected_source"])
            and [s["declaration"] for s in delta["spans"]] == [
                "stepNode_live_factor", "decoded_step", "run_map_initial", "compact_run_exact"]
            and all(delta[k] is False for k in (
                "public_statements_changed", "data_changed", "imports_changed", "options_changed", "audit_lines_changed"))
            and delta["forward_exact"] is True and delta["inverse_exact"] is True,
            "the measured four-body repair differs")
    old_text, new_text = old_parent["full_source_utf8"], parent["source_utf8"]
    require(all(ord(c) <= 0xffff for c in old_text + new_text),
            "the recorded UTF16 offsets cannot be used as Python indices")
    spans, shift = [], 0
    for span in delta["spans"]:
        start, before, after = span["original_start"], span["before"], span["after"]
        require(type(start) is int and span["original_end"] == start + len(before)
                and span["selected_start"] == start + shift
                and span["selected_end"] == start + shift + len(after),
                "a complete changed proof span differs")
        spans.append((start, before, after, start + shift))
        shift += len(after) - len(before)
    require(spans == sorted(spans, key=lambda s: s[0])
            and all(old_text[s:s + len(b)] == b and new_text[n:n + len(a)] == a for s, b, a, n in spans)
            and all(spans[i][0] + len(spans[i][1]) <= spans[i + 1][0]
                    and spans[i][3] + len(spans[i][2]) <= spans[i + 1][3] for i in range(3)),
            "the four exact nonoverlapping proof spans differ")
    rebuilt, restored = old_text, new_text
    for start, before, after, new_start in reversed(spans):
        rebuilt = rebuilt[:start] + after + rebuilt[start + len(before):]
        restored = restored[:new_start] + before + restored[new_start + len(after):]
    require(rebuilt == new_text and restored == old_text,
            "the complete original and repaired sources do not reconstruct exactly")

    current_plans, actual_edges = {}, []
    for index, target in enumerate(TARGETS, 1):
        plan = direct_dependency_plan(target)
        current_plans[index] = plan
        for item in plan:
            if item["kind"] == "PLANNED_EARLIER_FRESH_TARGET":
                require(type(item["target_index"]) is int and item["target_index"] < index
                        and item["required_status"] == "REQUIRE_FULL_PASS"
                        and item["object_resolution"] == "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"
                        and "object" not in item,
                        "a planned same-run parent received premature object credit")
                actual_edges.append({"consumer_index": index, "provider_index": item["target_index"],
                                     "module": item["module"], "source": item["source"],
                                     "required_status": "REQUIRE_FULL_PASS"})
            else:
                require(item["kind"] == "COPIED_EXACT_PROVIDER", "an unexpected dependency kind appeared")
    require(same(actual_edges, policy["current_same_run_edges"])
            and same(CATALOG["selected_target_dependencies"], actual_edges)
            and [(e["consumer_index"], e["provider_index"]) for e in actual_edges] == [(2, 1), (3, 2), (4, 3), (5, 4)]
            and all(same(current_plans[c["current_target_index"]], c["current_dependency_plan"]) for c in contracts),
            "the complete current plans or same-run selected edges differ")

    raw_controller = ZERO_ENTRY_CONTROLLER_BYTES
    require(set(policy["original_entry_invariant_functions"]) == {
        "run_cohort", "record_unentered", "finish_unentered", "check_target", "reserve_original", "main"},
        "the six original control-flow witnesses differ")
    for name, span in policy["original_entry_invariant_functions"].items():
        start, end = span["start_utf8"], span["end_utf8"]
        require(type(start) is int and type(end) is int and 0 <= start < end <= len(raw_controller),
                "an original control-flow byte span is invalid")
        fragment = raw_controller[start:end]
        checked(fragment, span["identity"], "Original stage33 entry invariant " + name)
        require(fragment.startswith(("def " + name + "(").encode()),
                "an original control-flow span does not start at its named function")
    text = raw_controller.decode("utf-8")
    require(text.count("        check_target(index, target, lean, checker, env)\n") == 1
            and text.count("        run_cohort(lean, checker, env)\n") == 1
            and text.count("        await_root_bindings()\n") == 1,
            "the original synchronous sole-entry path differs")

    raw_admission = raw_values["original_admission"].decode("utf-8")
    begin, end = policy["original_admission_begin"], policy["original_admission_end"]
    require(begin == "<!-- FFBA_ROOT_STAGE33_SIX22_REPAIR02_FILE_ADMISSIONS_V1 -->"
            and end == "<!-- /FFBA_ROOT_STAGE33_SIX22_REPAIR02_FILE_ADMISSIONS_V1 -->"
            and raw_admission.count(begin) == raw_admission.count(end) == 1
            and raw_admission.index(begin) < raw_admission.index(end)
            and not raw_admission[:raw_admission.index(begin)].strip()
            and not raw_admission[raw_admission.index(end) + len(end):].strip(),
            "the exact original delimited admission differs")
    payload = raw_admission[raw_admission.index(begin) + len(begin):raw_admission.index(end)].strip()
    require("\x60\x60\x60" not in payload, "the original admission must be raw JSON")
    admission = json.loads(payload)
    require(set(admission) == {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "entries"}
            and admission["schema"] == policy["original_admission_schema"] == "FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1"
            and admission["repository"] == REPO and type(admission["run_id"]) is str
            and admission["run_id"] == old_run and type(admission["run_attempt"]) is int
            and admission["run_attempt"] == 1 and admission["head"] == old_head
            and same(admission["manifest"], pins["original_manifest"]) and len(admission["entries"]) == 6
            and [a["source_git_blob"] for a in admission["entries"]] == old_ids,
            "the complete original seven-field admission differs")
    statuses = ["COMPILE_OR_INLINE_AUDIT_REJECTED", "UNENTERED_BLOCKED",
                PASS, "UNENTERED_BLOCKED", "UNENTERED_BLOCKED", "UNENTERED_BLOCKED"]
    require(summary["schema"] == "FFBA_PADDED_ARTIFACT_ONLY_RESULT_V1"
            and type(summary["run_id"]) is str and summary["run_id"] == old_run
            and summary["head"] == old_head and summary["branch"] == BRANCH
            and summary["status"] == "COMPLETE_WITH_REJECTIONS_OR_UNENTERED"
            and len(summary["targets"]) == 6
            and [r["status"] for r in summary["targets"]] == statuses
            and [r["invocations"] for r in summary["targets"]] == [1, 0, 1, 0, 0, 0]
            and all(type(r["invocations"]) is int for r in summary["targets"])
            and [r["source"]["git_blob"] for r in summary["targets"]] == old_ids
            and summary["accepted_provider_compiles"] == summary["accepted_provider_replays"] == 0
            and summary["source_entry_claims_for_blocked_targets"] == 0
            and summary["repository_api_mutations"] == summary["repository_checkpoint_operations"] == 0
            and summary["artifact_count"] == policy["original_artifact_count"] == 7
            and summary["verified_public_theorem_audits"] == policy["original_verified_audits"] == 2
            and summary["usable_provider_count"] == 23
            and summary["audit_probe"]["status"] == "PROBE_PASS_NO_P196_CREDIT"
            and summary["audit_probe"]["carrier"]["artifact_id"] == policy["original_probe_artifact"] == 18437136966
            and summary["initial_context_carrier"]["artifact_id"] == policy["original_context_artifact"] == 18437196383,
            "the original complete terminal summary or zero-entry counters differ")
    require(same(policy["original_terminal_disposition"], [
                {"source": r["source"], "status": r["status"], "invocations": r["invocations"],
                 "original_entry_is_null": r["original_entry"] is None} for r in summary["targets"]])
            and adoption["schema"] == "ROOT_SIX_REPAIR02_TERMINAL_DISPOSITION_V1"
            and adoption["status"] == "ONE_ACCEPTED_ONE_REJECTED_FOUR_UNENTERED"
            and type(adoption["run_id"]) is int and adoption["run_id"] == int(old_run)
            and type(adoption["job_id"]) is int and adoption["job_id"] == old_job and adoption["head"] == old_head
            and same(adoption["summary"], pins["terminal_summary"])
            and same(adoption["original_raw_admission"], pins["original_admission"])
            and same(adoption["accepted"], pins["accepted_words_adoption"])
            and same(adoption["rejected"]["source"], old_parent["source_identity"])
            and same(adoption["rejected"]["receipt"], pins["original_failed_parent_receipt"])
            and adoption["rejected"]["invocations"] == 1 and adoption["rejected"]["no_accepted_object"] is True
            and len(adoption["unentered"]) == 4 and len(adoption["original_creation_custodies"]) == 6,
            "the exact Root terminal disposition differs")
    require(set(summary["root_bindings"]) == set(old_ids)
            and all(a["response"] == {"commit_sha": summary["root_bindings"][a["source_git_blob"]]}
                    for a in admission["entries"]),
            "the six original admission commits and terminal binding inventory differ")

    initial = {p["module"]: p for p in old_rows}
    selected = {t["module"]: (i + 1, t) for i, t in enumerate(old_catalog["sources"])}
    validated = {}
    for contract, disposition_row in zip(contracts, adoption["unentered"]):
        old_index, current_index = contract["original_target_index"], contract["current_target_index"]
        old_target, row = old_catalog["sources"][old_index - 1], summary["targets"][old_index - 1]
        target, spec = TARGETS[current_index - 1], TARGET_SPECS[current_index - 1]
        source, module = contract["source"], contract["module"]
        creation_key = contract["original_creation_pin_key"]
        require(creation_key == "original_target_" + str(old_index) + "_custody"
                and same(pins[creation_key], adoption["original_creation_custodies"][old_index - 1]),
                "the noncontiguous original creation-custody mapping differs")
        created = values[creation_key]
        args, response_capture = created["arguments"], created["original_response"]
        require(created["tool"] == "mcp__codex_apps__github_create_file"
                and created["source_git_blob"] == source["git_blob"]
                and set(args) == {"repository_full_name", "branch", "path", "content", "message"}
                and args["repository_full_name"] == REPO and args["branch"] == BRANCH
                and isinstance(args["content"], str) and isinstance(args["message"], str)
                and response_capture.get("isError") is False
                and isinstance(response_capture.get("structuredContent"), dict),
                "the exact original supported create-only call or success differs")
        response = response_capture["structuredContent"]
        require(set(response) == {"commit_sha"} and re.fullmatch(r"[0-9a-f]{40}", response["commit_sha"]),
                "the original create_file success has no exact commit_sha")
        path = GLOBAL_ENTRY_PREFIX + "/" + source["git_blob"] + ".json"
        binding_raw = args["content"].encode()
        binding_identity = checked(binding_raw, contract["original_binding_identity"], "Original held binding")
        binding = json.loads(binding_raw)
        require(args["path"] == path and same(created["binding_identity"], binding_identity)
                and same(created["binding"], binding)
                and captured_text(created["full_file_readback"], "Original binding readback") == args["content"]
                and created["full_file_readback"]["structuredContent"]["sha"] == binding_identity["git_blob"],
                "the original held binding bytes or full readback differ")
        commit = created["full_creation_commit"]
        require(same(json.loads(captured_text(created["full_commit_response"], "Original creation commit")), commit)
                and commit["sha"] == response["commit_sha"] == contract["original_binding_commit"]
                and len(commit["parents"]) == 1 and commit["parents"][0]["sha"] == contract["original_binding_parent"]
                and created["absence_head"] == contract["original_binding_parent"]
                and len(commit["files"]) == 1 and commit["files"][0]["filename"] == path
                and commit["files"][0]["status"] == "added" and commit["files"][0]["sha"] == binding_identity["git_blob"],
                "the original supported success is not the exact sole-added commit")
        old_plan = []
        for imported in old_target["imports"]:
            if not imported.startswith("P196."):
                continue
            if imported in initial:
                provider = initial[imported]
                old_plan.append({"kind": "COPIED_EXACT_PROVIDER", "module": imported,
                                 "source": provider["source"], "object": provider["object"]})
            else:
                require(imported in selected and selected[imported][0] < old_index,
                        "an original planned parent is not earlier in the original source order")
                parent_index, parent_target = selected[imported]
                old_plan.append({"kind": "PLANNED_EARLIER_FRESH_TARGET", "module": imported,
                                 "source": parent_target["source_identity"], "target_index": parent_index,
                                 "ordered_audits": parent_target["exact_ordered_audit_names"],
                                 "verification_scope": parent_target["verification_scope"], "required_status": "REQUIRE_FULL_PASS",
                                 "object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"})
        expected_binding = {
            "schema": policy["original_binding_schema"], "status": "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",
            "repository": REPO, "branch": BRANCH, "run_id": old_run, "run_attempt": 1, "head": old_head,
            "workflow_id": policy["original_workflow_id"], "workflow_path": policy["original_workflow_path"],
            "job_id": old_job, "job_name": policy["original_job_name"], "owner_anchor": policy["original_owner_anchor"],
            "claim_marker": policy["original_claim_marker"], "manifest": pins["original_manifest"],
            "controller": pins["original_controller"], "source_catalog": pins["original_source_catalog"],
            "provider_catalog": pins["original_provider_catalog"], "module": module, "source": source,
            "ordered_audits": old_target["exact_ordered_audit_names"],
            "verification_scope": old_target["verification_scope"], "proof_claim": old_target["proof_claim"],
            "max_original_compiler_entries": 1, "probe_artifact": policy["original_probe_artifact"],
            "initial_context_artifact": policy["original_context_artifact"], "direct_project_dependency_plan": old_plan,
            "fresh_dependency_policy": "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",
            "excluded_prior_sources": original["excluded_prior_source_ids"],
            "prior_http403_not_resolved_or_retried": True, "root_create_only_file_required": True,
            "global_entry_path": path,
        }
        require(len(binding) == 31 and type(binding["run_id"]) is str and type(binding["run_attempt"]) is int
                and type(binding["job_id"]) is int and type(binding["workflow_id"]) is int
                and same(binding, expected_binding) and same(binding, contract["original_binding"]),
                "the complete original31-field typed binding differs")
        admitted = {"source_git_blob": source["git_blob"], "tool": "mcp__codex_apps__github_create_file",
                    "request": {"repository_full_name": REPO, "branch": BRANCH, "path": path,
                                "content_identity": binding_identity, "sha_argument_supplied": False},
                    "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED", "response": response}
        require(same(admission["entries"][old_index - 1], admitted)
                and same(contract["original_admission_entry"], admitted)
                and summary["root_bindings"][source["git_blob"]] == commit["sha"],
                "the original owner admission differs from its actual supported success")
        expected_blocked = [p["module"] for p in old_plan if p["kind"] == "PLANNED_EARLIER_FRESH_TARGET"
                            and summary["targets"][p["target_index"] - 1]["status"] != PASS]
        require(same(row, contract["original_summary_row"]) and len(row) == 13
                and type(row["invocations"]) is int and row["invocations"] == 0
                and row["status"] == "UNENTERED_BLOCKED" and row["verification_status"] is None
                and row["original_entry"] is None
                and not any(k in row for k in ("stages", "object", "object_versions", "compile_carrier", "final_carrier"))
                and row["blocked_by"] == expected_blocked and len(expected_blocked) > 0
                and same(row["source"], source) and row["module"] == module
                and contract["original_native_entries"] == 0 and contract["maximum_total_source_native_entries"] == 1
                and contract["recursive_continuation"] is False,
                "a held source is not its exact original zero-entry summary row")
        require(same(disposition_row, contract["original_disposition_row"]) and len(disposition_row) == 6
                and same(disposition_row["source"], source) and disposition_row["module"] == module
                and disposition_row["status"] == "UNENTERED_BLOCKED"
                and type(disposition_row["invocations"]) is int and disposition_row["invocations"] == 0
                and disposition_row["blocked_by"] == expected_blocked
                and disposition_row["original_root_binding_remains_held"] is True,
                "the independent six-field Root disposition row differs")
        require(same(target["source"], source) and same(spec["source"], source)
                and same(old_target["source_identity"], source) and target["module"] == module == old_target["module"]
                and target["imports"] == contract["imports"] == old_target["imports"]
                and target["source_utf8"] == old_target["full_source_utf8"]
                and target["audits"] == contract["ordered_audits"] == old_target["exact_ordered_audit_names"]
                and target["imported_audits"] == old_target["exact_ordered_imported_audit_names"]
                and target["verification_scope"] == contract["verification_scope"] == old_target["verification_scope"]
                and target["proof_claim"] == contract["proof_claim"] == old_target["proof_claim"]
                and target["entry_kind"] == "ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"
                and row["expected_public_theorem_audits"] == len(target["audits"])
                and row["expected_imported_axiom_reports"] == len(target["imported_audits"])
                and source["git_blob"] not in EXCLUDED_PRIOR_SOURCES,
                "a continued Lean source, imports, audits or entry kind changed")
        checked(target["source_utf8"].encode(), source, "Unchanged original continuation source")
        current_plan = current_plans[current_index]
        require(contract["original_global_path"] == path
                and contract["proposed_once_only_continuation_path"] == CONTINUATION_PREFIX + "/" + source["git_blob"] + ".json"
                and same(contract["original_summary_record"], {
                    "container": pins["terminal_summary"], "json_pointer": "/targets/" + str(old_index - 1),
                    "kind": "EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT"})
                and contract["original_binding_full_utf8"] == args["content"]
                and same(contract["original_dependency_plan"], old_plan)
                and same(contract["current_dependency_plan"], current_plan),
                "the exact held path, original binding or current dependency overlay differs")
        files = commit["files"]
        validated[source["git_blob"]] = {
            "schema": "FFBA_PRESERVED_ACTUAL17_BLOCKED_ZERO_ENTRY_AUTHORITY_V1",
            "source": source, "module": module, "ordered_audits": target["audits"],
            "original_run_id": old_run, "original_job_id": old_job, "original_head": old_head,
            "original_binding_path": contract["original_global_path"],
            "original_binding_identity": contract["original_binding_identity"],
            "original_binding_commit": contract["original_binding_commit"], "original_binding": binding,
            "original_create_file_arguments": args, "original_create_file_response": response_capture,
            "original_single_added_file_commit": {
                "sha": commit["sha"], "parents": [p["sha"] for p in commit["parents"]],
                "file": {"filename": files[0]["filename"], "status": files[0]["status"], "sha": files[0]["sha"]}},
            "original_commit_verification_provenance": {
                "kind": "ORIGINAL_COMPLETE_CREATE_FILE_COMMIT_CAPTURE", "container": pins[creation_key],
                "original_create_file_success_container": pins[creation_key]},
            "original_owner_admission": admission,
            "original_summary_record": contract["original_summary_record"], "original_summary_row": row,
            "original_native_entries": 0, "zero_entry_evidence": pins,
            "zero_entry_control_flow": "EXACT_PINNED_BLOCKER_BRANCH_SKIPS_SOLE_CHECK_TARGET_CALL_AND_NEVER_OVERWRITES_ENTERED_OUTCOMES",
            "original_binding_run_id_preserved_as_string": True, "original_failure_status_preserved": True,
            "current_dependency_plan": current_plan, "recursive_continuation": False,
        }

    failed, failed_row = values["original_failed_parent_receipt"], summary["targets"][0]
    require(same(failed["source"], old_parent["source_identity"]) and failed["module"] == old_parent["module"]
            and failed["exact_source_utf8"] == old_parent["full_source_utf8"] and failed["source_catalog_index"] == 0
            and failed["source_commit"] == old_head and same(failed["input_manifest"], pins["original_manifest"])
            and same(failed["source_catalog"], pins["original_source_catalog"])
            and type(failed["invocations"]) is int and failed["invocations"] == 1
            and failed["status"] == failed_row["status"] == "COMPILE_OR_INLINE_AUDIT_REJECTED"
            and same(failed["original_entry"], failed_row["original_entry"])
            and failed["original_entry"]["commit"] == summary["root_bindings"][old_ids[0]]
            and set(failed["stages"]) == {"compile"} and "object" not in failed and "object_versions" not in failed
            and failed["inline_axiom_audit"]["passed"] is False
            and failed["stages"]["compile"]["exit_code"] == 1
            and failed["stages"]["compile"]["wall_timeout"] is False
            and same(failed["stages"]["compile"]["stdout_identity"], adoption["rejected"]["stdout"])
            and failed["accepted_provider_compiles"] == failed["accepted_provider_replays"] == 0,
            "the consumed CompactMachine source must remain the original one-entry rejection")
    words, words_adoption = values["accepted_words_receipt"], values["accepted_words_adoption"]
    word_overlay = policy["original_accepted_parent_overlays"]
    require(len(word_overlay) == 1 and word_overlay[0]["original_target_index"] == 3
            and word_overlay[0]["current_copied_provider_index"] == 23
            and same(word_overlay[0]["source"], WORDS_PROVIDER_SPEC["source"])
            and same(word_overlay[0]["object"], WORDS_PROVIDER_SPEC["object"])
            and word_overlay[0]["imports"] == WORDS_PROVIDER_SPEC["imports"]
            and same(word_overlay[0]["original_receipt"], pins["accepted_words_receipt"])
            and same(word_overlay[0]["Root_adoption"], pins["accepted_words_adoption"])
            and word_overlay[0]["source_replay"] is False
            and words["status"] == words["verification_status"] == PASS
            and words["source_catalog_index"] == 2 and type(words["invocations"]) is int and words["invocations"] == 1
            and same(words["source"], old_catalog["sources"][2]["source_identity"])
            and same(words["object"], WORDS_PROVIDER_SPEC["object"])
            and same(words["original_entry"], summary["targets"][2]["original_entry"])
            and words["original_entry"]["commit"] == summary["root_bindings"][old_ids[2]]
            and same(words_adoption["receipt"], pins["accepted_words_receipt"])
            and same(words_adoption["summary"], pins["terminal_summary"])
            and words_adoption["run_id"] == int(old_run) and words_adoption["job_id"] == old_job
            and words_adoption["head"] == old_head and old_ids[2] not in selected_ids,
            "the accepted original Words result cannot be converted into a selected recompile")
    require(set(validated) == set(CONTINUED_SOURCES) and len(validated) == 4
            and all(len(v) == 25 for v in validated.values()),
            "the established continuation source set or25-field authority shape differs")
    ZERO_ENTRY_AUTHORITIES.clear()
    ZERO_ENTRY_AUTHORITIES.update(validated)
    write_json("original_zero_entry/validated_authorities.json", validated)
    return validated


