def validate_mod11_original_pass():
    global MOD11_COPY_VALIDATED
    policy = MOD11_COPY_POLICY
    pins = policy["pins"]
    if (M["original_full_pass_copy_authority"] != MOD11_COPY_POLICY_PIN
            or PROVIDERS["original_FULL_PASS_authority"] != MOD11_COPY_POLICY_PIN
            or PROVIDERS["compiled_proof_providers"] != [MOD11_PROVIDER_SPEC]
            or policy["expected_provider"] != {k: MOD11_PROVIDER_SPEC[k] for k in
                                              ("module", "source", "object", "imports", "transport")}):
        raise RuntimeError("Exact accepted mod11 copied-provider authority differs")
    values, raw_inputs = {}, {}
    for name, pin in pins.items():
        if name == "original_controller":
            if pin["git_blob"] not in RECEIPT_CACHE:
                raw = blob(pin["git_blob"])
                checked(raw, pin, "Accepted mod11 complete original controller")
                RECEIPT_CACHE[pin["git_blob"]] = (None, raw)
            raw = RECEIPT_CACHE[pin["git_blob"]][1]
            checked(raw, pin, "Accepted mod11 complete original controller")
            raw_inputs[name] = raw
        else:
            values[name], raw_inputs[name] = pinned_json(pin, "Accepted mod11 original " + name)
    provider = MOD11_PROVIDER_SPEC
    old_m, catalog = values["original_manifest"], values["original_source_catalog"]
    old_p, receipt = values["original_provider_catalog"], values["original_receipt"]
    adoption, terminal, summary = values["Root_adoption"], values["terminal_metadata"], values["terminal_summary"]
    frames, creation, admission = values["frame_index"], values["original_creation_custody"], values["original_admission_custody"]
    transport, reconstruction, physical = values["transport_receipt"], values["transport_reconstruction"], values["physical_readback"]
    def need(condition, message):
        if not condition:
            raise RuntimeError("Accepted mod11 original copy: " + message)
    def value(response):
        need(isinstance(response, dict) and response.get("isError") is not True,
             "original connector did not expose a successful response")
        structured = response.get("structuredContent")
        need(isinstance(structured, dict), "complete structured original response is absent")
        if isinstance(structured.get("content"), str):
            return json.loads(structured["content"])
        return structured
    need(old_m["status"] == "ROOT_FROZEN_FOR_ONE_EXECUTION"
         and old_m["controller_identity"] == pins["original_controller"]
         and old_m["source_catalog"] == pins["original_source_catalog"]
         and old_m["provider_catalog"] == pins["original_provider_catalog"]
         and old_m["runtime"] == PINNED_RUNTIME and old_m["checker"] == PINNED_CHECKER
         and old_m["limits"] == PINNED_LIMITS
         and old_m["allowed_axioms"] == M["allowed_axioms"]
         and old_m["standard_object_catalog"] == COPY_RUNTIME["standard_object_catalog"],
         "original frozen manifest/runtime identities differ")
    need(old_p["schema"] == "ORIGINAL196_EXACT_LEGACY_COPY_CATALOG_V1"
         and old_p["count"] == 2 and old_p["accepted_pairs"] == PROVIDER_SPECS
         and old_p["compiled_proof_providers"] == [] and old_p["native_inline_providers"] == []
         and old_p["donors"] == [] and old_p["authorities"] == COPY_AUTHORITIES
         and old_p["runtime"] == COPY_RUNTIME,
         "original two-provider context differs")
    old_target = catalog["sources"][0]
    need(len(catalog["sources"]) == 2 and old_target["module"] == provider["module"]
         and old_target["source_identity"] == provider["source"]
         and old_target["imports"] == provider["imports"]
         and old_target["exact_ordered_audit_names"] == policy["ordered_audits"]
         and old_target["exact_ordered_imported_audit_names"] == policy["ordered_audits"]
         and old_target["expected_audit_count"] == 6 and old_target["expected_imported_audit_count"] == 6
         and old_target["verification_scope"] == policy["verification_scope"]
         and old_target["proof_claim"] == policy["proof_claim"],
         "complete original source/audit contract differs")
    checked(old_target["full_source_utf8"].encode(), provider["source"], "Accepted mod11 complete original source")
    need(re.findall(r"^import\s+(\S+)\s*$", old_target["full_source_utf8"], re.M) == provider["imports"],
         "original literal imports differ")
    need(receipt["module"] == provider["module"] and receipt["source"] == provider["source"]
         and receipt["exact_source_utf8"] == old_target["full_source_utf8"]
         and receipt["source_after"] == provider["source"] and receipt["object"] == provider["object"]
         and receipt["source_catalog"] == pins["original_source_catalog"]
         and receipt["source_catalog_index"] == 0 and receipt["input_manifest"] == pins["original_manifest"]
         and receipt["source_commit"] == policy["original_head"]
         and receipt["imports"] == provider["imports"] and receipt["status"] == PASS
         and receipt["verification_status"] == PASS and type(receipt["invocations"]) is int
         and receipt["invocations"] == 1 and receipt["expected_public_theorem_audits"] == 6
         and receipt["expected_imported_axiom_reports"] == 6
         and receipt["expected_existing_api_type_checks"] == []
         and receipt["verification_scope"] == policy["verification_scope"]
         and receipt["proof_claim"] == policy["proof_claim"]
         and receipt["accepted_provider_compiles"] == 0 and receipt["accepted_provider_replays"] == 0
         and receipt["provider_source_objects_unchanged"] is True
         and receipt["transport_status"] == "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED",
         "complete original strict PASS receipt differs")
    need(receipt["source_entry_claim_created"] is True and receipt["root_original_binding_exists"] is True
         and receipt["source_entry_claim_created_by_runner"] is False
         and receipt["root_original_binding_validated"] is True and receipt["local_exclusive_intent_created"] is True
         and receipt["source_entry_claim_creation_authority"] ==
             "ROOT_ORIGINAL_CREATE_FILE_RESPONSE_AND_SINGLE_ADDED_FILE_COMMIT",
         "original source-entry authority differs")
    need(receipt["runtime_integrity_before"] == receipt["runtime_integrity_after"]
         and receipt["runtime_integrity_before"]["status"] == "EXACT"
         and receipt["runtime_integrity_before"]["standard_object_count"] == 1471
         and receipt["runtime_integrity_before"]["standard_catalog"] == COPY_RUNTIME["standard_object_catalog"]
         and receipt["runtime_integrity_before"]["lean_sha256"] == COPY_RUNTIME["compiler_sha256"]
         and receipt["runtime_integrity_before"]["checker_identity"]["sha256"] == COPY_RUNTIME["checker_sha256"],
         "original runtime or same-object checker differs")
    need(len(receipt["object_versions"]) == 1
         and receipt["object_versions"][0]["stage"] == "compile"
         and receipt["object_versions"][0]["identity"] == provider["object"]
         and receipt["compile_preserved_before_checker"] is True,
         "original emitted-object preservation differs")
    need(set(receipt["stages"]) == set(policy["required_stage_names"]), "original stage set differs")
    old_root = "/home/runner/work/_temp/" + old_m["prefix"].rsplit("/", 1)[1] + "-" + policy["original_run_id"]
    expected_argv = {
        "compile": [old_root + "/lean-4.19.0-linux/bin/lean", "-j1", "-o",
                    old_root + "/context/" + provider["module"].replace(".", "/") + ".olean",
                    provider["module"].replace(".", "/") + ".lean"],
        "official_checker": [old_root + "/lean4checker/.lake/build/bin/lean4checker", "-v", provider["module"]],
        "imported_axiom_audit": [old_root + "/lean-4.19.0-linux/bin/lean", "-j1", old_root + "/Audit1.lean"]}
    for stage_name in policy["required_stage_names"]:
        stage = receipt["stages"][stage_name]
        need(stage["status"] == "COLLECTED" and stage["process_created"] is True
             and type(stage["exit_code"]) is int and stage["exit_code"] == 0
             and stage["wall_timeout"] is False and stage["argv"] == expected_argv[stage_name],
             "original compiler/checker/imported process differs")
        for stream in ("stdout", "stderr"):
            checked(stage[stream].encode(), stage[stream + "_identity"], "Accepted mod11 original " + stage_name + " " + stream)
    need(audit_output(receipt["stages"]["compile"], policy["ordered_audits"]) == receipt["inline_axiom_audit"]
         and audit_output(receipt["stages"]["imported_axiom_audit"], policy["ordered_audits"]) == receipt["imported_axiom_audit"]
         and receipt["inline_axiom_audit"]["passed"] is True
         and receipt["imported_axiom_audit"]["passed"] is True
         and len(receipt["inline_axiom_audit"]["reports"]) == 6
         and len(receipt["imported_axiom_audit"]["reports"]) == 6
         and receipt["imported_api_type_checks"]["names"] == []
         and receipt["imported_api_type_checks"]["passed"] is True
         and receipt["imported_audit_source_utf8"] == old_target["imported_audit_source_utf8"],
         "original ordered public reports differ")
    run = terminal["run"]
    jobs = terminal["jobs"]["jobs"]
    need(type(run["id"]) is int and run["id"] == int(policy["original_run_id"])
         and run["head_sha"] == policy["original_head"] and run["run_attempt"] == 1
         and run["head_branch"] == BRANCH and run["event"] == "push"
         and run["status"] == "completed" and run["conclusion"] == "success"
         and len(jobs) == 1 and jobs[0]["id"] == policy["original_job_id"]
         and jobs[0]["run_id"] == run["id"] and jobs[0]["head_sha"] == run["head_sha"]
         and jobs[0]["status"] == "completed" and jobs[0]["conclusion"] == "success",
         "original terminal run/job differs")
    need(summary["run_id"] == policy["original_run_id"] and summary["head"] == policy["original_head"]
         and summary["status"] == "PASS" and len(summary["targets"]) == 2
         and [r["source"]["git_blob"] for r in summary["targets"]] ==
             [r["source_identity"]["git_blob"] for r in catalog["sources"]]
         and all(r["status"] == PASS and r["invocations"] == 1 for r in summary["targets"])
         and summary["usable_provider_count"] == 4 and summary["verified_public_theorem_audits"] == 10
         and summary["accepted_provider_compiles"] == 0 and summary["accepted_provider_replays"] == 0
         and summary["repository_api_mutations"] == 0,
         "original complete two-PASS outcome differs")
    need(adoption["repository"] == REPO and type(adoption["run_id"]) is int
         and adoption["run_id"] == int(policy["original_run_id"])
         and adoption["job_id"] == policy["original_job_id"] and adoption["attempt"] == 1
         and adoption["head"] == policy["original_head"] and adoption["original_log_reads"] == 1
         and adoption["terminal"] == pins["terminal_metadata"]
         and adoption["summary"] == pins["terminal_summary"] and adoption["frames"] == pins["frame_index"]
         and len(adoption["results"]) == 2,
         "complete original Root adoption differs")
    adopted = [r for r in adoption["results"] if r["source"] == provider["source"]]
    need(len(adopted) == 1 and adopted[0]["object"] == provider["object"]
         and adopted[0]["receipt"] == pins["original_receipt"] and adopted[0]["status"] == PASS
         and adopted[0]["original_source_invocations"] == 1
         and adopted[0]["inline_axiom_audit"] == receipt["inline_axiom_audit"]
         and adopted[0]["imported_axiom_audit"] == receipt["imported_axiom_audit"],
         "accepted target adoption differs")
    for field in ("compile_carrier", "final_carrier"):
        carrier = receipt[field]
        expected = policy["original_compile_carrier" if field == "compile_carrier" else "original_result_carrier"]
        need(carrier == expected and adopted[0][field] == carrier
             and carrier["run"] == policy["original_run_id"] and carrier["head"] == policy["original_head"]
             and carrier["immutable_overwrite"] is False
             and carrier["transport"]["exit_code"] == 0 and carrier["transport"]["wall_timeout"] is False
             and carrier["transport"]["package"] == carrier["package"],
             "original immutable carrier differs")
        matches = [a for a in terminal["artifacts"]["artifacts"] if a["id"] == carrier["artifact_id"]]
        need(len(matches) == 1 and matches[0]["name"] == carrier["artifact_name"]
             and matches[0]["workflow_run"]["id"] == int(policy["original_run_id"])
             and matches[0]["workflow_run"]["head_sha"] == policy["original_head"]
             and matches[0]["digest"] == "sha256:" + carrier["outer_archive"]["sha256"]
             and matches[0]["size_in_bytes"] == carrier["outer_archive"]["bytes"]
             and matches[0]["expired"] is False,
             "original carrier metadata differs")
    need(frames["run_id"] == int(policy["original_run_id"]) and frames["job_id"] == policy["original_job_id"]
         and frames["frame_count"] == 53 and len(frames["frames"]) == 53 and frames["unique_count"] == 30
         and adoption["original_log"] == frames["log"],
         "complete original frame inventory differs")
    for frame in frames["frames"]:
        need(frame["header"]["published"] == frame["identity"] and frame["end"]["published"] == frame["identity"]
             and frame["header"]["label"] == frame["label"] and frame["end"]["label"] == frame["label"],
             "original frame exact closure differs")
    required_frames = {"target001-complete/receipt.json": pins["original_receipt"]}
    for stage_name, stem in (("compile", "compile"), ("official_checker", "official-checker"), ("imported_axiom_audit", "imported-audit")):
        for stream in ("stdout", "stderr"):
            required_frames["target001-complete/target001-" + stem + "." + stream + ".txt"] = receipt["stages"][stage_name][stream + "_identity"]
    for label, expected in required_frames.items():
        matches = [f for f in frames["frames"] if f["label"] == label]
        need(len(matches) == 1 and matches[0]["identity"] == expected, "original complete receipt or native stream frame differs")
    arguments = creation["arguments"]
    need(creation["tool"] == "mcp__codex_apps__github_create_file"
         and creation["source_git_blob"] == provider["source"]["git_blob"]
         and set(arguments) == {"repository_full_name", "branch", "path", "message", "content"}
         and arguments["repository_full_name"] == REPO and arguments["branch"] == BRANCH
         and arguments["path"] == GLOBAL_ENTRY_PREFIX + "/" + provider["source"]["git_blob"] + ".json",
         "original create-only request differs")
    binding_raw = arguments["content"].encode()
    binding = json.loads(binding_raw)
    binding_id = ident(binding_raw)
    entry = receipt["original_entry"]
    need(len(binding) == 31 and binding["schema"] == policy["original_binding_schema"]
         and binding["run_id"] == policy["original_run_id"] and binding["run_attempt"] == 1
         and binding["head"] == policy["original_head"] and binding["job_id"] == policy["original_job_id"]
         and binding["repository"] == REPO and binding["branch"] == BRANCH
         and binding["manifest"] == pins["original_manifest"] and binding["controller"] == pins["original_controller"]
         and binding["source_catalog"] == pins["original_source_catalog"]
         and binding["provider_catalog"] == pins["original_provider_catalog"]
         and binding["module"] == provider["module"] and binding["source"] == provider["source"]
         and binding["ordered_audits"] == policy["ordered_audits"]
         and binding["max_original_compiler_entries"] == 1 and binding["root_create_only_file_required"] is True
         and binding["global_entry_path"] == arguments["path"] and binding["owner_anchor"] == OWNER_ANCHOR,
         "complete original 31-field binding differs")
    expected_dependency = [{"kind": "COPIED_EXACT_PROVIDER", "module": PROVIDER_SPECS[1]["module"],
                            "source": PROVIDER_SPECS[1]["source"], "object": PROVIDER_SPECS[1]["object"]}]
    need(binding["direct_project_dependency_plan"] == expected_dependency
         and binding["verification_scope"] == policy["verification_scope"]
         and binding["proof_claim"] == policy["proof_claim"]
         and binding["fresh_dependency_policy"] == old_m["fresh_dependency_policy"]
         and binding["excluded_prior_sources"] == old_m["excluded_prior_source_ids"]
         and binding["claim_marker"] == old_m["claim_marker"]
         and binding["workflow_id"] == run["workflow_id"] and binding["workflow_path"] == run["path"]
         and binding["job_name"] == jobs[0]["name"]
         and binding["prior_http403_not_resolved_or_retried"] is True,
         "original bound dependency/scope differs")
    created = value(creation["original_response"])
    commit = creation["full_creation_commit"]
    need(set(created) == {"commit_sha"} and created["commit_sha"] == commit["sha"]
         and value(creation["full_creation_commit_response"]) == commit
         and len(commit["parents"]) == 1 and commit["parents"][0]["sha"] == creation["absence_head"]
         and len(commit["files"]) == 1 and commit["files"][0]["filename"] == arguments["path"]
         and commit["files"][0]["status"] == "added" and commit["files"][0]["sha"] == binding_id["git_blob"],
         "original successful sole-added commit differs")
    file_response = creation["file_readback"]
    need(value(file_response) == binding and file_response["structuredContent"]["content"] == arguments["content"]
         and file_response["structuredContent"]["sha"] == binding_id["git_blob"]
         and entry["commit"] == commit["sha"] and entry["binding_path"] == arguments["path"]
         and entry["binding_identity"] == binding_id and entry["binding"] == binding
         and entry["created_by_this_controller"] is False and entry["readback_complete"] is True
         and entry["observed_ref"] == BRANCH and entry["source_invocations"] == 0
         and entry["repository_write_by_runner"] is False
         and entry["local_status"] == "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
         and entry["once_only_claim_remains_held_on_any_failure"] is True,
         "original binding readback and local intent differ")
    actual = admission["actual_input"]
    need(actual["manifest"] == old_m and actual["manifest_utf8"].encode() == raw_inputs["original_manifest"]
         and actual["manifest_identity"] == pins["original_manifest"]
         and actual["catalog"] == catalog and actual["catalog_utf8"].encode() == raw_inputs["original_source_catalog"]
         and actual["providers"] == old_p and actual["provider_catalog_utf8"].encode() == raw_inputs["original_provider_catalog"]
         and len(actual["original_successes"]) == 2
         and actual["original_successes"][0] == creation,
         "original admission inputs differ")
    raw_admission = admission["rendered"]["raw_admission"]
    admitted = admission["rendered"]["admission"]
    begin, end = policy["original_admission_begin"], policy["original_admission_end"]
    need(raw_admission.startswith(begin + "\n") and raw_admission.endswith("\n" + end)
         and raw_admission.count(begin) == 1 and raw_admission.count(end) == 1,
         "original rendered admission block differs")
    rendered_inner = raw_admission.split(begin, 1)[1].split(end, 1)[0].strip()
    need(set(admitted) == {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "entries"}
         and admitted["schema"] == policy["original_admission_schema"] and admitted["repository"] == REPO
         and admitted["run_id"] == policy["original_run_id"] and admitted["run_attempt"] == 1
         and admitted["head"] == policy["original_head"] and admitted["manifest"] == pins["original_manifest"]
         and len(admitted["entries"]) == 2 and json.loads(rendered_inner) == admitted,
         "complete original seven-field admission differs")
    expected_entry = {"source_git_blob": provider["source"]["git_blob"],
        "tool": "mcp__codex_apps__github_create_file",
        "request": {"repository_full_name": REPO, "branch": BRANCH, "path": arguments["path"],
                    "content_identity": binding_id, "sha_argument_supplied": False},
        "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED", "response": created}
    need(admitted["entries"][0] == expected_entry
         and entry["creation_authority"]["original_connector_record"] == expected_entry
         and entry["creation_authority"]["commit"] == commit["sha"]
         and entry["creation_authority"]["single_added_file_commit_verified"] is True
         and entry["creation_authority"]["HTTP_status_not_exposed_by_connector"] is True
         and summary["root_bindings"][provider["source"]["git_blob"]] == commit["sha"]
         and summary["targets"][0]["original_entry"] == entry,
         "original admission success authority differs")
    owner = value(admission["readback"])
    owner_body = owner["body"]
    begin, end = policy["original_admission_begin"], policy["original_admission_end"]
    need(admission["arguments"]["repo_full_name"] == REPO
         and admission["arguments"]["comment_id"] == OWNER_ANCHOR
         and value(admission["original_response"])["id"] == OWNER_ANCHOR
         and owner["id"] == OWNER_ANCHOR and owner_body == admission["arguments"]["comment"]
         and owner_body.count(begin) == 1 and owner_body.count(end) == 1,
         "original complete owner readback differs")
    owner_raw = owner_body.split(begin, 1)[1].split(end, 1)[0].strip()
    owner_block = begin + owner_body.split(begin, 1)[1].split(end, 1)[0] + end
    need(owner_block == raw_admission and owner_raw == rendered_inner and json.loads(owner_raw) == admitted,
         "original raw admission body differs")
    need(binding["probe_artifact"] == summary["audit_probe"]["carrier"]["artifact_id"]
         and binding["initial_context_artifact"] == summary["initial_context_carrier"]["artifact_id"]
         and summary["audit_probe"]["status"] == "PROBE_PASS_NO_P196_CREDIT",
         "original probe/context binding differs")
    need(transport["status"] == "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION"
         and transport["source"] == provider["source"] and transport["object"] == provider["object"]
         and transport["original_run"] == int(policy["original_run_id"])
         and transport["original_head"] == policy["original_head"]
         and transport["original_full_PASS_receipt"] == pins["original_receipt"]
         and transport["Root_adoption"] == pins["Root_adoption"]
         and transport["artifact_id"] == receipt["compile_carrier"]["artifact_id"]
         and transport["outer_archive"] == receipt["compile_carrier"]["outer_archive"]
         and transport["package"] == receipt["compile_carrier"]["package"]
         and transport["package_member"] == receipt["compile_carrier"]["package_member"]
         and transport["extracted_member"] == "object/" + provider["module"].replace(".", "/") + ".olean"
         and transport["current_run"] == policy["transport_run_id"]
         and transport["current_head"] == policy["transport_head"] and transport["current_attempt"] == 1,
         "exact later transport receipt differs")
    for field in ("compiler_invocations", "checker_invocations", "source_entries", "provider_rebuilds",
                  "original_job_log_endpoint_reads", "archive_extractions_to_filesystem",
                  "non_object_tar_file_contents_read", "request_retries"):
        need(type(transport[field]) is int and transport[field] == 0, "later transport gained a proof/replay action")
    need(transport["signed_redirect_authorization_forwarded"] is False
         and [q["status"] for q in transport["requests"]] == [200, 200, 302, 200]
         and transport["requests"][-1]["authorization_attached"] is False,
         "bounded transport request/redirect policy differs")
    need(reconstruction["status"] == "EXACT_HASH_AND_ORIGINAL_CREATE_SUCCESS"
         and reconstruction["object"] == provider["object"] and reconstruction["receipt"] == pins["transport_receipt"]
         and reconstruction["original_proof_receipt"] == pins["original_receipt"]
         and reconstruction["original_transport_log_reads"] == 1
         and len(reconstruction["chunk_checks"]) == transport["chunk_count"] == 62
         and sum(v["bytes"] for v in reconstruction["chunk_checks"]) == provider["object"]["bytes"],
         "complete later transport reconstruction differs")
    offset = 0
    for index, chunk in enumerate(reconstruction["chunk_checks"], 1):
        need(chunk["index"] == index and chunk["offset"] == offset
             and 0 < chunk["bytes"] <= transport["chunk_bytes"]
             and re.fullmatch(r"[0-9a-f]{64}", chunk["sha256"]) is not None,
             "later transport chunk accounting differs")
        offset += chunk["bytes"]
    need(physical["repository"] == REPO and physical["ref"] == policy["physical_object_commit"]
         and physical["path"] == policy["physical_object_path"] and physical["encoding"] == "base64"
         and physical["object"] == provider["object"] and physical["full_exact"] is True
         and physical["complete_base64_characters"] == 4 * ((provider["object"]["bytes"] + 2) // 3)
         and physical["transport_receipt"] == pins["transport_receipt"]
         and physical["reconstruction"] == pins["transport_reconstruction"]
         and physical["source"] == provider["source"]["git_blob"]
         and physical["source_qualification"] == pins["original_receipt"]
         and physical["proof_replays"] == 0 and physical["original_proof_log_reads"] == 0
         and physical["new_transport_log_reads"] == 1
         and value(physical["original_create_response"])["sha"] == provider["object"]["git_blob"]
         and value(reconstruction["original_create_response"])["sha"] == provider["object"]["git_blob"],
         "exact physical Git object readback differs")
    MOD11_COPY_VALIDATED = True
    return {"kind": "EXACT_ORIGINAL_FULL_PASS_COPY",
            "original_receipt": pins["original_receipt"], "Root_adoption": pins["Root_adoption"],
            "physical_readback": pins["physical_readback"], "retained_transport": provider["transport"],
            "no_compile": True, "no_replay": True}

