def validate_bad_singleton_original_pass():
    """Qualify the unchanged original object using the separate exact metadata adoption."""
    global BAD_COPY_VALIDATED
    BAD_COPY_VALIDATED = False
    def need(ok, label):
        if not ok:
            raise RuntimeError("Accepted BadSingleton original copy: " + label)
    need(PART02_COPY_VALIDATED is True, "accepted Part02 qualification precedes Bad")
    p, pins = BAD_PROVIDER_SPEC, BAD_EVIDENCE_PINS
    d = {name: pinned_json(pin, "BadSingleton complete " + name)[0] for name, pin in pins.items()}
    r, a, peer = d["original_receipt"], d["Root_adoption"], d["metadata_peer"]
    om, oc, op = d["original_manifest"], d["original_source_catalog"], d["original_provider_catalog"]
    auth, summary, terminal = d["original_actual_authority"], d["terminal_summary"], d["terminal_metadata"]
    need(set(pins) == {"original_receipt", "Root_adoption", "metadata_peer", "original_manifest",
         "original_source_catalog", "original_provider_catalog", "original_actual_authority",
         "terminal_summary", "terminal_metadata"}, "all nine complete original records")
    terminal_data = {}
    for name in ("run", "jobs", "artifacts"):
        response, data = terminal[name]["response"], terminal[name]["data"]
        need(response.get("isError") is False and isinstance(response["structuredContent"]["content"], str)
             and json.loads(response["structuredContent"]["content"]) == data,
             "supported terminal response and decoded data " + name)
        terminal_data[name] = data
    need(BAD_ORIGINAL24_AUTHORITY_CATALOG["count"] == BAD_ORIGINAL24_AUTHORITY_CATALOG["required_union"] == op["count"] == op["required_union"] == 24
         and BAD_ORIGINAL24_AUTHORITY_CATALOG["unused_providers"] == op["unused_providers"] == 0
         and BAD_ORIGINAL24_AUTHORITY_CATALOG["compiled_proof_providers"] == BAD_ORIGINAL24_SPECS
         and BAD_ORIGINAL24_SPECS[-1] == p and len(BAD_ORIGINAL24_SPECS) == 12
         and BAD_ORIGINAL24_AUTHORITY_CATALOG["accepted_pairs"] == op["accepted_pairs"]
         and BAD_ORIGINAL24_SPECS[:-1] == op["compiled_proof_providers"][:-1]
         and op["compiled_proof_providers"][-1]["module"] == "P196.OriginalCountObserver.HistoryTenBadSafeAncestry",
         "literal original23 plus Bad replaces only Safe")
    need(p["status"] == "EXACT_ORIGINAL_THREE_GATE_PASS_WITH_CORRECTED_AUDIT_METADATA_PHYSICAL_COPY"
         and p["imports"] == ["P196.OriginalCountObserver.FixedDepthTwoImageProjection", PART02_PROVIDER_SPEC["module"]]
         and p["qualified_receipt"] == pins["original_receipt"] and p["root_adoption"] == pins["Root_adoption"]
         and p["original_controller_status"] == "IMPORTED_AXIOM_AUDIT_REJECTED"
         and p["original_receipt_unchanged"] is True
         and p["compiler_invocations_in_current_context"] == p["checker_replays_in_current_context"] == 0,
         "exact copied tuple and truthful historical rejection")
    original = oc["sources"][1]
    need(len(oc["sources"]) == 4 and original["module"] == p["module"]
         and original["source_identity"] == p["source"] and original["imports"] == p["imports"]
         and original["entry_kind"] == "FRESH_ORIGINAL_FIRST_COMPILATION"
         and original["exact_ordered_audit_names"] == p["ordered_audits"]
         and len(p["ordered_audits"]) == len(original["full_imported_type_assertions"]) == 11
         and [x["name"] for x in original["full_imported_type_assertions"]] == p["imported_full_type_names"]
         and original["imported_audit_source_identity"] == p["imported_full_type_driver"],
         "original eleven public types and literal driver")
    checked(original["full_source_utf8"].encode("utf-8"), p["source"], "Bad original source")
    checked(original["imported_audit_source_utf8"].encode("utf-8"), p["imported_full_type_driver"], "Bad original driver")
    need(r["status"] == r["verification_status"] == p["original_controller_status"]
         and r["invocations"] == 1 and r["module"] == p["module"]
         and r["source"] == r["source_after"] == p["source"] and r["object"] == p["object"]
         and r["imports"] == p["imports"] and r["exact_source_utf8"] == original["full_source_utf8"]
         and r["expected_public_theorem_audits"] == r["expected_imported_axiom_reports"] == 11
         and r["expected_existing_api_type_checks"] == [] and r["canonical_new_mathematics_credit"] == 0
         and r["accepted_provider_compiles"] == r["accepted_provider_replays"] == 0
         and r["input_manifest"] == pins["original_manifest"] and r["source_catalog"] == pins["original_source_catalog"]
         and r["source_commit"] == p["original_head"] and r["source_catalog_index"] == 1,
         "unchanged original receipt and sole compiler entry")
    need(om["runtime"] == PINNED_RUNTIME and om["checker"] == PINNED_CHECKER and om["limits"] == PINNED_LIMITS
         and om["source_catalog"] == pins["original_source_catalog"] and om["provider_catalog"] == pins["original_provider_catalog"]
         and om["owner_anchor"] == 8302706624
         and r["runtime_integrity_before"] == r["runtime_integrity_after"],
         "exact historical runtime and owner")
    root = r["stages"]["compile"]["argv"][0].rsplit("/lean-4.19.0-linux/bin/lean", 1)[0]
    expected_argv = {
        "compile": [root + "/lean-4.19.0-linux/bin/lean", "-j1", "-o",
                    root + "/context/" + p["module"].replace(".", "/") + ".olean",
                    p["module"].replace(".", "/") + ".lean"],
        "official_checker": [root + "/lean4checker/.lake/build/bin/lean4checker", "-v", p["module"]],
        "imported_axiom_audit": [root + "/lean-4.19.0-linux/bin/lean", "-j1", root + "/Audit2.lean"]}
    need(root.endswith("/original196-gap-bad-repair-attachment-continuation-current24-artifact-only-" + p["original_run"])
         and set(r["stages"]) == set(expected_argv), "exact original process set")
    for name, expected in expected_argv.items():
        stage = r["stages"][name]
        need(stage["argv"] == expected and stage["exit_code"] == 0 and stage["wall_timeout"] is False,
             "original successful process " + name)
        checked(stage["stdout"].encode("utf-8"), stage["stdout_identity"], "Bad original stdout " + name)
        checked(stage["stderr"].encode("utf-8"), stage["stderr_identity"], "Bad original stderr " + name)
    need(r["stages"]["official_checker"]["stdout"] == "replaying " + p["module"] + "\n"
         and r["compile_preserved_before_checker"] is True and r["provider_source_objects_unchanged"] is True
         and len(r["object_versions"]) == 1 and r["object_versions"][0]["stage"] == "compile"
         and r["object_versions"][0]["identity"] == p["object"],
         "original recorded object version and same-object checker evidence")
    inline, rejected, corrected = r["inline_axiom_audit"], r["imported_axiom_audit"], a["exact_corrected_imported_audit"]
    need(inline["passed"] is True and inline["expected"] == p["ordered_audits"]
         and [x["name"] for x in inline["reports"]] == p["ordered_audits"]
         and all(set(x["axioms"]) <= set(M["allowed_axioms"]) for x in inline["reports"]),
         "eleven exact inline axiom reports")
    corrected_names = [p["module"] + "Audit." + n.rsplit(".", 1)[-1] for n in p["ordered_audits"]]
    need(rejected["passed"] is False and rejected["expected"] == original["exact_ordered_imported_audit_names"]
         and rejected["expected"] == [n.rsplit(".", 1)[-1] for n in corrected_names]
         and corrected_names == p["ordered_imported_audits"] == a["corrected_expected_names"]
         and corrected["passed"] is True and corrected["expected"] == corrected_names
         and corrected["reports"] == rejected["reports"]
         and [x["name"] for x in corrected["reports"]] == corrected_names
         and all(set(x["axioms"]) <= set(M["allowed_axioms"]) for x in corrected["reports"]),
         "only expected names are corrected; actual reports remain exact")
    need(re.findall(r"(?m)^#print axioms ([^\r\n]+)$", original["imported_audit_source_utf8"]) ==
         [n.rsplit(".", 1)[-1] for n in corrected_names]
         and ("namespace " + p["module"] + "Audit\n") in original["imported_audit_source_utf8"]
         and r["imported_audit_source_utf8"] == original["imported_audit_source_utf8"]
         and r["imported_api_type_checks"]["passed"] is True and r["imported_api_type_checks"]["names"] == []
         and r["imported_api_type_checks"]["source"] == p["imported_full_type_driver"]
         and a["full_type_assertions"] == 11 and a["full_typed_driver"] == p["imported_full_type_driver"],
         "complete eleven-type wrapper driver, not eleven nonexistent check entries")
    entry, binding = r["original_entry"], r["original_entry"]["binding"]
    files = auth["rendered"]["files"]
    need(len(files) == 4 and files[1]["binding"] == binding and len(binding) == 31
         and files[1]["content_identity"] == entry["binding_identity"] == p["original_binding"]
         and files[1]["path"] == entry["binding_path"] == binding["global_entry_path"],
         "complete original31-field binding")
    checked(files[1]["content_utf8"].encode("utf-8"), entry["binding_identity"], "Bad original binding bytes")
    need(json.loads(files[1]["content_utf8"]) == binding and entry["readback_complete"] is True
         and entry["created_by_this_controller"] is False and entry["source_invocations"] == 0
         and entry["repository_write_by_runner"] is False and entry["commit"] == p["original_binding_commit"],
         "original first-entry creation and readback")
    initial = {q["module"]: q for q in op["accepted_pairs"] + op["compiled_proof_providers"]}
    dependency = [{"kind":"COPIED_EXACT_PROVIDER","module":name,"source":initial[name]["source"],"object":initial[name]["object"]} for name in p["imports"]]
    expected_binding = {
        "schema":"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",
        "status":"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT","repository":REPO,"branch":"main",
        "run_id":p["original_run"],"run_attempt":1,"head":p["original_head"],
        "workflow_id":auth["run"]["workflow_id"],"workflow_path":om["workflow_path"],
        "job_id":p["original_job"],"job_name":om["workflow_job_name"],"owner_anchor":om["owner_anchor"],
        "claim_marker":om["claim_marker"],"manifest":pins["original_manifest"],"controller":om["controller_identity"],
        "source_catalog":pins["original_source_catalog"],"provider_catalog":pins["original_provider_catalog"],
        "module":p["module"],"source":p["source"],"ordered_audits":p["ordered_audits"],
        "verification_scope":original["verification_scope"],"proof_claim":original["proof_claim"],
        "max_original_compiler_entries":1,"probe_artifact":auth["render_input"]["probe"]["id"],
        "initial_context_artifact":auth["render_input"]["context"]["id"],
        "direct_project_dependency_plan":dependency,"fresh_dependency_policy":om["fresh_dependency_policy"],
        "excluded_prior_sources":om["excluded_prior_source_ids"],"prior_http403_not_resolved_or_retried":True,
        "root_create_only_file_required":True,"global_entry_path":GLOBAL_ENTRY_PREFIX + "/" + p["source"]["git_blob"] + ".json"}
    need(binding == expected_binding, "all31 original authority fields, with historical owner")
    created = auth["original_successes"][1]
    need(created["tool"] == "mcp__codex_apps__github_create_file" and created["source_git_blob"] == p["source"]["git_blob"]
         and created["arguments"]["repository_full_name"] == REPO and created["arguments"]["branch"] == "main"
         and created["arguments"]["path"] == binding["global_entry_path"]
         and created["arguments"]["content"] == files[1]["content_utf8"] and "sha" not in created["arguments"]
         and created["original_response"]["isError"] is False
         and created["original_response"]["structuredContent"] == {"commit_sha":entry["commit"]},
         "supported original create-only success")
    commit = created["full_creation_commit"]
    need(commit["sha"] == entry["commit"] and len(commit["parents"]) == len(commit["files"]) == 1
         and commit["files"][0]["filename"] == binding["global_entry_path"]
         and commit["files"][0]["status"] == "added" and commit["files"][0]["sha"] == entry["binding_identity"]["git_blob"],
         "sole-added original source commit")
    admitted = auth["rendered"]["admission"]
    need(auth["manifest"] == pins["original_manifest"] and auth["controller"] == om["controller_identity"]
         and auth["run"]["id"] == int(p["original_run"]) and auth["run"]["head_sha"] == p["original_head"]
         and len(admitted) == 8 and admitted["schema"] == "FFBA_ROOT_GAP_BAD_REPAIR_ATTACHMENT_CURRENT24_ADMISSIONS_V1"
         and admitted["run_id"] == p["original_run"] and admitted["head"] == p["original_head"]
         and admitted["manifest"] == pins["original_manifest"] and len(admitted["entries"]) == 4
         and admitted["zero_entry_adoption"] == om["zero_entry_continuation_policy"]["pins"]["adoption"]
         and admitted["entries"][1] == entry["creation_authority"]["original_connector_record"],
         "complete original mixed four-success eight-field admission")
    row = summary["targets"][1]
    need(summary["run_id"] == p["original_run"] and summary["head"] == p["original_head"]
         and len(summary["targets"]) == 4 and row["module"] == p["module"] and row["source"] == p["source"]
         and row["status"] == row["verification_status"] == r["status"] and row["invocations"] == 1
         and row["original_entry"] == entry and summary["root_bindings"][p["source"]["git_blob"]] == entry["commit"],
         "unchanged terminal expected-name rejection")
    need(a["schema"] == "ROOT361_ORIGINAL_FULL_TYPE_ALIAS_AUDIT_SEPARATE_ADOPTION_V1"
         and a["status"] == "ACCEPTED_ORIGINAL_COMPILE_KERNEL_AND_EXACT_TYPED_IMPORTED_AXIOMS_WITH_METADATA_CORRECTION"
         and a["source"] == p["source"] and a["object"] == p["object"] and a["module"] == p["module"]
         and a["run"] == int(p["original_run"]) and a["job"] == p["original_job"] and a["head"] == p["original_head"]
         and a["manifest"] == pins["original_manifest"] and a["controller"] == om["controller_identity"]
         and a["source_catalog"] == pins["original_source_catalog"] and a["original_receipt"] == pins["original_receipt"]
         and a["original_controller_status"] == r["status"] and a["original_receipt_unchanged"] is True
         and a["original_inline_axiom_audit"] == inline and a["original_imported_axiom_audit"] == rejected
         and a["source_invocations"] == 1 and a["source_recompilations"] == 0
         and a["all_original_process_exit_codes_zero"] is True and a["official_same_object_kernel_pass"] is True
         and a["provider_objects_and_runtime_unchanged"] is True
         and a["distinct_original_evidence_peer"] == pins["metadata_peer"]
         and a["compile_carrier"] == r["compile_carrier"] and a["result_carrier"] == r["final_carrier"]
         and a["held_dependent_native_entries"] == 0
         and a["physical_copy_transport_qualification"] == "PENDING_SEPARATELY_REVIEWED_ORIGINAL_OBJECT_TRANSPORT",
         "separate corrected-evidence acceptance, historical transport pending preserved")
    need(peer["status"] == "CLOSED_DISTINCT_ORIGINAL_EVIDENCE_METADATA_REVIEW_NO_SOURCE_REEXECUTION"
         and peer["original_receipt"] == pins["original_receipt"] and peer["source"] == p["source"]
         and peer["object"] == p["object"] and peer["driver"] == p["imported_full_type_driver"],
         "closed distinct metadata-only review")
    terminal = terminal_data
    need(terminal["run"]["id"] == int(p["original_run"]) and terminal["run"]["head_sha"] == p["original_head"]
         and terminal["run"]["status"] == "completed" and terminal["run"]["conclusion"] == "failure"
         and any(j["id"] == p["original_job"] and j["status"] == "completed" for j in terminal["jobs"]["jobs"]),
         "saved original terminal run and job")
    for key in ("compile_carrier", "final_carrier"):
        carrier = r[key]
        found = [x for x in terminal["artifacts"]["artifacts"] if x["id"] == carrier["artifact_id"]]
        need(len(found) == 1 and found[0]["name"] == carrier["artifact_name"]
             and found[0]["size_in_bytes"] == carrier["outer_archive"]["bytes"]
             and found[0]["digest"] == "sha256:" + carrier["outer_archive"]["sha256"]
             and found[0]["workflow_run"]["id"] == int(p["original_run"])
             and found[0]["workflow_run"]["head_sha"] == p["original_head"]
             and carrier["immutable_overwrite"] is False, "original immutable carrier " + key)
    BAD_COPY_VALIDATED = True
    return d

