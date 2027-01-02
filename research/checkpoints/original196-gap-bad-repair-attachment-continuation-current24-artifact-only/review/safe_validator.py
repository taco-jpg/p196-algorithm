def validate_safe_ancestry_original_pass():
    """Original selected target3 is now one exact copied provider; no proof replay."""
    global SAFE_COPY_VALIDATED
    SAFE_COPY_VALIDATED = False
    def need(ok, label):
        if not ok:
            raise RuntimeError("Accepted SafeAncestry original copy: " + label)
    need(PART02_COPY_VALIDATED is True, "accepted Part02 qualification precedes Safe")
    p, pins = SAFE_PROVIDER_SPEC, SAFE_EVIDENCE_PINS
    d = {}
    for name, pin in pins.items():
        d[name], _ = pinned_json(pin, "SafeAncestry complete " + name)
    r, a = d["original_receipt"], d["adoption"]
    om, oc, op = d["original_manifest"], d["original_source_catalog"], d["original_provider_catalog"]
    auth, summary, terminal = d["original_actual_authority"], d["terminal_summary"], d["terminal_metadata"]
    t, tm, reconstruction, physical = d["transport"], d["transport_manifest"], d["reconstruction"], d["physical"]
    need(all(terminal[name]["isError"] is False and isinstance(terminal[name]["structuredContent"]["content"], str)
             for name in ("run", "jobs", "artifacts")), "supported terminal metadata wrappers")
    terminal = {name: json.loads(terminal[name]["structuredContent"]["content"]) for name in ("run", "jobs", "artifacts")}
    need(PROVIDERS["count"] == 24 and PROVIDERS["required_union"] == 24 and PROVIDERS["unused_providers"] == 0
         and PROVIDERS["compiled_proof_providers"] == COMPILED_PROVIDER_SPECS
         and COMPILED_PROVIDER_SPECS[-1] == p
         and PROVIDERS["accepted_pairs"] == op["accepted_pairs"]
         and COMPILED_PROVIDER_SPECS[:-1] == op["compiled_proof_providers"]
         and op["count"] == op["required_union"] == 23 and op["unused_providers"] == 0,
         "literal original23 plus sole appended Safe row")
    need(p["status"] == "EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY"
         and p["transport"] == {"kind": "RAW_GIT", "payload": p["object"]}
         and p["imports"] == [PART02_PROVIDER_SPEC["module"]]
         and p["qualified_receipt"] == pins["original_receipt"]
         and p["root_adoption"] == pins["adoption"]
         and p["compiler_invocations_in_current_context"] == p["checker_replays_in_current_context"] == 0,
         "exact copied source/object/import/receipt")
    original = oc["sources"][2]
    need(len(oc["sources"]) == 4 and original["module"] == p["module"] and original["source_identity"] == p["source"]
         and original["imports"] == p["imports"] and original["entry_kind"] == "FRESH_ORIGINAL_FIRST_COMPILATION"
         and original["exact_ordered_audit_names"] == p["ordered_audits"]
         and len(p["ordered_audits"]) == 7 and len(original["full_imported_type_assertions"]) == 7
         and original["imported_audit_source_identity"] == p["imported_full_type_driver"],
         "exact original selected source and seven complete public drivers")
    checked(original["full_source_utf8"].encode("utf-8"), p["source"], "Safe original source bytes")
    checked(original["imported_audit_source_utf8"].encode("utf-8"), p["imported_full_type_driver"], "Safe original full type driver")
    need(r["status"] == r["verification_status"] == PASS and r["invocations"] == 1
         and r["module"] == p["module"] and r["source"] == r["source_after"] == p["source"]
         and r["object"] == p["object"] and r["imports"] == p["imports"]
         and r["exact_source_utf8"] == original["full_source_utf8"]
         and r["expected_public_theorem_audits"] == r["expected_imported_axiom_reports"] == 7
         and r["expected_existing_api_type_checks"] == [] and r["canonical_new_mathematics_credit"] == 0
         and r["accepted_provider_compiles"] == r["accepted_provider_replays"] == 0
         and r["input_manifest"] == pins["original_manifest"] and r["source_catalog"] == pins["original_source_catalog"]
         and r["source_commit"] == p["original_head"] and r["source_catalog_index"] == 2,
         "one original compiler entry with exact three-gate PASS")
    need(om["runtime"] == PINNED_RUNTIME and om["checker"] == PINNED_CHECKER
         and om["source_catalog"] == pins["original_source_catalog"]
         and om["provider_catalog"] == pins["original_provider_catalog"]
         and om["owner_anchor"] == 8297535583
         and r["runtime_integrity_before"] == r["runtime_integrity_after"],
         "historical owner and exact runtime remain literal")
    root = r["stages"]["compile"]["argv"][0].rsplit("/lean-4.19.0-linux/bin/lean", 1)[0]
    expected_argv = {
        "compile": [root + "/lean-4.19.0-linux/bin/lean", "-j1", "-o",
                    root + "/context/" + p["module"].replace(".", "/") + ".olean",
                    p["module"].replace(".", "/") + ".lean"],
        "official_checker": [root + "/lean4checker/.lake/build/bin/lean4checker", "-v", p["module"]],
        "imported_axiom_audit": [root + "/lean-4.19.0-linux/bin/lean", "-j1", root + "/Audit3.lean"]}
    need(root.endswith("/original196-history-obstructions-four-source-current23-artifact-only-" + p["original_run"])
         and set(r["stages"]) == set(expected_argv), "original three-stage invocation set")
    for name, expected in expected_argv.items():
        stage = r["stages"][name]
        need(stage["argv"] == expected and stage["exit_code"] == 0 and stage["wall_timeout"] is False,
             "original successful process " + name)
        checked(stage["stdout"].encode("utf-8"), stage["stdout_identity"], "Safe original stdout " + name)
        checked(stage["stderr"].encode("utf-8"), stage["stderr_identity"], "Safe original stderr " + name)
    need(r["stages"]["official_checker"]["stdout"] == "replaying " + p["module"] + "\n"
         and r["compile_preserved_before_checker"] is True
         and r["provider_source_objects_unchanged"] is True
         and r["object_versions"] and all(v["identity"] == p["object"] for v in r["object_versions"]),
         "same original object through all gates")
    for label, names in (("inline_axiom_audit", original["exact_ordered_audit_names"]),
                         ("imported_axiom_audit", original["exact_ordered_imported_audit_names"])):
        audit = r[label]
        need(audit["passed"] is True and audit["expected"] == names
             and [x["name"] for x in audit["reports"]] == names
             and all(set(x["axioms"]) <= set(M["allowed_axioms"]) for x in audit["reports"]),
             "complete ordered allowed axioms " + label)
    need(r["imported_audit_source_utf8"] == original["imported_audit_source_utf8"]
         and r["imported_api_type_checks"]["passed"] is True
         and r["imported_api_type_checks"]["names"] == []
         and r["imported_api_type_checks"]["source"] == p["imported_full_type_driver"],
         "same literal seven-type imported driver")
    entry, binding = r["original_entry"], r["original_entry"]["binding"]
    files = auth["rendered"]["files"]
    need(len(files) == 4 and files[2]["binding"] == binding and len(binding) == 31
         and files[2]["content_identity"] == entry["binding_identity"] == p["original_binding"]
         and files[2]["path"] == entry["binding_path"] == binding["global_entry_path"],
         "complete original31-field binding and full emitted bytes")
    checked(files[2]["content_utf8"].encode("utf-8"), entry["binding_identity"], "Safe original binding UTF8")
    need(json.loads(files[2]["content_utf8"]) == binding and entry["readback_complete"] is True
         and entry["created_by_this_controller"] is False and entry["source_invocations"] == 0
         and entry["repository_write_by_runner"] is False and entry["commit"] == p["original_binding_commit"],
         "original first-entry creation/readback with no runner write")
    initial = {q["module"]: q for q in op["accepted_pairs"] + op["compiled_proof_providers"]}
    dependency = [{"kind": "COPIED_EXACT_PROVIDER", "module": name,
                   "source": initial[name]["source"], "object": initial[name]["object"]} for name in p["imports"]]
    need(binding["schema"] == "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2"
         and binding["status"] == "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT"
         and binding["repository"] == REPO and binding["branch"] == "main"
         and binding["run_id"] == p["original_run"] and binding["run_attempt"] == 1
         and binding["head"] == p["original_head"] and binding["job_id"] == p["original_job"]
         and binding["owner_anchor"] == om["owner_anchor"] and binding["claim_marker"] == om["claim_marker"]
         and binding["manifest"] == pins["original_manifest"] and binding["controller"] == om["controller_identity"]
         and binding["source_catalog"] == pins["original_source_catalog"]
         and binding["provider_catalog"] == pins["original_provider_catalog"]
         and binding["source"] == p["source"] and binding["module"] == p["module"]
         and binding["ordered_audits"] == p["ordered_audits"]
         and binding["direct_project_dependency_plan"] == dependency
         and binding["max_original_compiler_entries"] == 1
         and binding["global_entry_path"] == GLOBAL_ENTRY_PREFIX + "/" + p["source"]["git_blob"] + ".json",
         "historical authority fields and exact copied parent")
    created = auth["original_successes"][2]
    need(created["tool"] == "mcp__codex_apps__github_create_file"
         and created["source_git_blob"] == p["source"]["git_blob"]
         and created["arguments"]["repository_full_name"] == REPO and created["arguments"]["branch"] == "main"
         and created["arguments"]["path"] == binding["global_entry_path"]
         and created["arguments"]["content"] == files[2]["content_utf8"]
         and "sha" not in created["arguments"]
         and created["original_response"]["structuredContent"] == {"commit_sha": entry["commit"]},
         "original supported create-only response")
    commit = created["full_creation_commit"]
    need(commit["sha"] == entry["commit"] and len(commit["parents"]) == len(commit["files"]) == 1
         and commit["files"][0]["filename"] == binding["global_entry_path"]
         and commit["files"][0]["status"] == "added"
         and commit["files"][0]["sha"] == entry["binding_identity"]["git_blob"],
         "sole-added original creation commit")
    admitted = auth["rendered"]["admission"]
    need(auth["manifest"] == pins["original_manifest"] and auth["controller"] == om["controller_identity"]
         and auth["run"]["id"] == int(p["original_run"]) and auth["run"]["head_sha"] == p["original_head"]
         and len(admitted) == 7 and admitted["schema"] == "FFBA_ROOT_HISTORY_OBSTRUCTIONS_FOUR_CURRENT23_ADMISSIONS_V1"
         and admitted["run_id"] == p["original_run"] and admitted["head"] == p["original_head"]
         and admitted["manifest"] == pins["original_manifest"] and len(admitted["entries"]) == 4
         and admitted["entries"][2] == entry["creation_authority"]["original_connector_record"],
         "complete original four-success admission")
    row = summary["targets"][2]
    need(str(summary["run_id"]) == p["original_run"] and summary["head"] == p["original_head"]
         and len(summary["targets"]) == 4 and row["module"] == p["module"] and row["source"] == p["source"]
         and row["status"] == row["verification_status"] == PASS and row["invocations"] == 1
         and row["original_entry"] == entry and summary["root_bindings"][p["source"]["git_blob"]] == entry["commit"],
         "independent original terminal target and root binding")
    accepted = a["accepted_targets"]
    need(a["schema"] == "P196_HISTORY_FOUR_NATIVE_OUTCOME_ROOT_ADOPTION_V1"
         and a["status"] == "ONE_FULL_NATIVE_PASS_TWO_REJECTIONS_ONE_UNENTERED"
         and str(a["run"]) == p["original_run"] and a["job"] == p["original_job"] and a["head"] == p["original_head"]
         and a["frozen_manifest"] == pins["original_manifest"] and a["original_summary"] == pins["terminal_summary"]
         and len(accepted) == 1 and accepted[0]["index"] == 3 and accepted[0]["module"] == p["module"]
         and accepted[0]["source"] == p["source"] and accepted[0]["object"] == p["object"]
         and accepted[0]["receipt"] == pins["original_receipt"]
         and accepted[0]["compiler_entries"] == accepted[0]["official_checker_entries"] == accepted[0]["imported_driver_entries"] == 1,
         "Root original partial adoption credits only this accepted target")
    need(terminal["run"]["id"] == int(p["original_run"]) and terminal["run"]["head_sha"] == p["original_head"]
         and terminal["run"]["status"] == "completed"
         and any(j["id"] == p["original_job"] and j["status"] == "completed" for j in terminal["jobs"]["jobs"]),
         "saved original terminal run and job")
    artifacts = terminal["artifacts"]["artifacts"]
    for key in ("compile_carrier", "final_carrier"):
        carrier = r[key]
        found = [x for x in artifacts if x["id"] == carrier["artifact_id"]]
        need(len(found) == 1 and found[0]["name"] == carrier["artifact_name"]
             and found[0]["size_in_bytes"] == carrier["outer_archive"]["bytes"]
             and found[0]["digest"] == "sha256:" + carrier["outer_archive"]["sha256"]
             and found[0]["workflow_run"]["id"] == int(p["original_run"])
             and found[0]["workflow_run"]["head_sha"] == p["original_head"]
             and carrier["immutable_overwrite"] is False,
             "original complete carrier " + key)
    need(tm["status"] == "ROOT_FROZEN_FOR_ONE_TRANSPORT" and tm["repository"] == REPO
         and tm["original_run"] == int(p["original_run"]) and tm["original_head"] == p["original_head"]
         and tm["source"] == p["source"] and tm["object"] == p["object"]
         and tm["original_receipt"] == pins["original_receipt"] and tm["root_adoption"] == pins["adoption"]
         and tm["artifact_id"] == r["compile_carrier"]["artifact_id"]
         and tm["outer_archive"] == r["compile_carrier"]["outer_archive"]
         and tm["package"] == r["compile_carrier"]["package"]
         and tm["package_member"] == "target003-compile.tar.gz"
         and tm["object_member"] == "object/" + p["module"].replace(".", "/") + ".olean"
         and tm["no_proof_execution"] is True and tm["distinct_root_review"] is not None,
         "exact reviewed original-object transport manifest")
    need(t["schema"] == "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1"
         and t["status"] == "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION"
         and t["source"] == p["source"] and t["object"] == p["object"]
         and t["original_run"] == int(p["original_run"]) and t["original_head"] == p["original_head"]
         and t["original_full_PASS_receipt"] == pins["original_receipt"] and t["Root_adoption"] == pins["adoption"]
         and t["manifest"] == pins["transport_manifest"] and t["controller"] == tm["controller"]
         and t["artifact_id"] == tm["artifact_id"] and t["outer_archive"] == tm["outer_archive"]
         and t["package"] == tm["package"] and t["package_member"] == tm["package_member"]
         and t["extracted_member"] == tm["object_member"] and t["limits"] == tm["limits"]
         and t["chunk_bytes"] == 16384 and t["chunk_count"] == 49,
         "actual exact single-object transport result")
    need(all(t[k] == 0 for k in ("compiler_invocations", "checker_invocations", "source_entries",
               "original_job_log_endpoint_reads", "repository_mutations", "provider_rebuilds",
               "archive_extractions_to_filesystem", "request_retries"))
         and t["signed_redirect_authorization_forwarded"] is False and len(t["requests"]) == 4
         and all(x["method"] == "GET" and x["status"] == [200, 200, 302, 200][i]
                 and x["authorization_attached"] is (i != 3) for i, x in enumerate(t["requests"]))
         and t["elapsed_seconds"] <= 180, "transport zero-proof and exact four-request sequence")
    need(physical["schema"] == "ROOT361_EXACT_ORIGINAL_OBJECT_RAW_GIT_PHYSICAL_CUSTODY_V1"
         and physical["status"] == "FULL_PHYSICAL_READBACK_VERIFIED" and physical["mode"] == "RAW_GIT"
         and physical["source"] == p["source"] and physical["object"] == p["object"]
         and physical["full_decoded_identity"] == p["object"] and physical["all_bytes_exact"] is True
         and physical["original_receipt"] == pins["original_receipt"] and physical["root_adoption"] == pins["adoption"]
         and physical["transport_manifest"] == pins["transport_manifest"]
         and physical["transport_receipt"] == pins["transport"] and physical["reconstruction"] == pins["reconstruction"]
         and physical["physical_commit"] == p["physical_commit"] and physical["physical_path"] == p["physical_path"]
         and physical["new_proof_execution"] is False
         and str(physical["transport_run"]) == str(t["current_run"]) and physical["transport_head"] == t["current_head"],
         "complete original physical custody")
    value = physical["full_file_readback"]["structuredContent"]
    need(value["encoding"] == "base64" and value["sha"] == p["object"]["git_blob"]
         and value["display_url"] == "https://github.com/" + REPO + "/blob/" + p["physical_commit"] + "/" + p["physical_path"],
         "supported full physical readback exact commit/path")
    binary = base64.b64decode(re.sub(r"\s+", "", value["content"]), validate=True)
    checked(binary, p["object"], "Complete original SafeAncestry physical bytes")
    need(reconstruction["object"] == p["object"] and reconstruction["receipt"] == pins["transport"]
         and reconstruction["manifest"] == pins["transport_manifest"]
         and reconstruction["original_receipt"] == pins["original_receipt"]
         and reconstruction["root_adoption"] == pins["adoption"]
         and reconstruction["all_byte_hashes_exact"] is True
         and reconstruction["physical_readback_pending"] is True
         and physical["reconstruction_historical_pending_flag_preserved"] is True
         and reconstruction["no_new_mathematical_credit"] is True,
         "historical pending reconstruction retained with later actual physical completion")
    SAFE_COPY_VALIDATED = True
    return {"kind": "EXACT_ORIGINAL_SAFE_ANCESTRY_THREE_GATE_PASS_COPY",
            "module": p["module"], "source": p["source"], "object": p["object"],
            "original_evidence": pins, "original_source_compiler_invocations": 1,
            "current_source_compiler_invocations": 0, "current_checker_invocations": 0,
            "original_separate_official_checker": True, "physical_copy_verified": True,
            "no_compile": True, "no_replay": True}

