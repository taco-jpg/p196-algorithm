def validate_family_original_pass(available):
    """Join the accepted original family evidence without any proof-stage replay."""
    def need(ok, label):
        if not ok:
            raise RuntimeError("Accepted quiet-gap family original copy: " + label)
    p, pins, original = FAMILY_PROVIDER_SPEC, FAMILY_EVIDENCE_PINS, FAMILY_COPY_POLICY["original"]
    need(SAFE_COPY_VALIDATED is True
         and available == {q["module"] for q in FAMILY_CURRENT_PROVIDER_SPECS[:-1]}
         and len(available) == 29 and p == FAMILY_CURRENT_PROVIDER_SPECS[-1]
         and p["module"] not in available and p["imports"] == [SAFE_PROVIDER_SPEC["module"]]
         and p["imports"][0] in available,
         "exact current29 prerequisites and accepted Safe parent")
    d = {name: pinned_json(pin, "Accepted family original " + name)[0]
         for name, pin in pins.items()}
    r, a = d["receipt"], d["adoption"]
    om, oc, op, b = d["original_manifest"], d["original_source_catalog"], d["original_provider_catalog"], d["original_binding"]
    need(om["status"] == "ROOT_FROZEN_FOR_ONE_EXECUTION"
         and om["repository"] == REPO and om["branch"] == BRANCH
         and om["controller_identity"] == original["controller"]
         and om["source_catalog"] == pins["original_source_catalog"]
         and om["provider_catalog"] == pins["original_provider_catalog"]
         and om["owner_anchor"] == original["owner_anchor"]
         and om["runtime"] == PINNED_RUNTIME and om["checker"] == PINNED_CHECKER
         and om["limits"] == PINNED_LIMITS and om["allowed_axioms"] == M["allowed_axioms"]
         and om["standard_object_catalog"] == COPY_RUNTIME["standard_object_catalog"],
         "complete original manifest and runtime")
    need(op["count"] == op["required_union"] == 16 and op["unused_providers"] == 0
         and len(op["accepted_pairs"]) == 10 and len(op["compiled_proof_providers"]) == 6
         and [{k: q[k] for k in ("module", "source", "object", "imports", "transport")}
              for q in op["accepted_pairs"] + op["compiled_proof_providers"]]
             == FAMILY_COPY_POLICY["original_provider_projection"],
         "literal original16 prerequisite evidence")
    current = {q["module"]: q for q in FAMILY_CURRENT_PROVIDER_SPECS[:-1]}
    for q in FAMILY_COPY_POLICY["original_provider_projection"]:
        need(q["module"] in current
             and {k: current[q["module"]][k] for k in q} == q,
             "original prerequisite maps to exact current copied tuple")
    need(oc["source_count"] == len(oc["sources"]) == 1, "one original selected source")
    target = oc["sources"][0]
    need(target["module"] == p["module"] and target["source_identity"] == p["source"]
         and target["imports"] == p["imports"] and target["entry_kind"] == p["original_entry_kind"] == "FRESH_ORIGINAL"
         and target["native_entries_at_preparation"] == 0
         and target["full_source_utf8"] == r["exact_source_utf8"]
         and target["expected_audit_count"] == target["expected_imported_audit_count"] == 5
         and target["exact_ordered_audit_names"] == p["ordered_audits"]
         and target["exact_ordered_imported_audit_names"] == p["imported_full_type_names"]
         and target["imported_audit_source_identity"] == p["imported_full_type_driver"]
         and target["imported_audit_source_utf8"] == r["imported_audit_source_utf8"],
         "exact original source, five audits and literal complete driver")
    checked(r["exact_source_utf8"].encode("utf-8"), p["source"], "Family original source")
    checked(r["imported_audit_source_utf8"].encode("utf-8"), p["imported_full_type_driver"], "Family original driver")
    need(re.findall(r"^import\s+(\S+)\s*$", r["exact_source_utf8"], re.M) == p["imports"],
         "original direct import")
    need(r["schema"] == "FFBA_ROOT361_ORIGINAL_TARGET_V1"
         and r["status"] == r["verification_status"] == PASS
         and type(r["invocations"]) is int and r["invocations"] == 1
         and r["module"] == p["module"] and r["source"] == r["source_after"] == p["source"]
         and r["object"] == p["object"] and r["imports"] == p["imports"]
         and r["source_catalog"] == pins["original_source_catalog"] and r["source_catalog_index"] == 0
         and r["input_manifest"] == pins["original_manifest"] and r["source_commit"] == original["head"]
         and r["accepted_provider_compiles"] == r["accepted_provider_replays"] == 0
         and r["provider_source_objects_unchanged"] is True and r["compile_preserved_before_checker"] is True
         and r["transport_status"] == "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED",
         "complete original accepted source/object receipt")
    runtime = r["runtime_integrity_before"]
    need(runtime == r["runtime_integrity_after"] and runtime["status"] == "EXACT"
         and runtime["standard_object_count"] == 1471
         and runtime["standard_catalog"] == COPY_RUNTIME["standard_object_catalog"]
         and runtime["lean_sha256"] == PINNED_RUNTIME["lean_binary_sha256"]
         and runtime["checker_identity"]["sha256"] == COPY_RUNTIME["checker_sha256"],
         "same original compiler/checker/standard objects")
    root = original["runtime_root"]
    context = root + "/context"
    relative = p["module"].replace(".", "/")
    expected_commands = {
        "compile": [root + "/lean-4.19.0-linux/bin/lean", "-j1", "-o", context + "/" + relative + ".olean", relative + ".lean"],
        "official_checker": [root + "/lean4checker/.lake/build/bin/lean4checker", "-v", p["module"]],
        "imported_axiom_audit": [root + "/lean-4.19.0-linux/bin/lean", "-j1", root + "/Audit1.lean"]}
    need(set(r["stages"]) == set(expected_commands), "exact original three native stages")
    for name, argv in expected_commands.items():
        stage = r["stages"][name]
        need(stage["argv"] == argv and stage["cwd"] == context
             and stage["exit_code"] == 0 and stage["wall_timeout"] is False
             and stage["process_created"] is True and stage["status"] == "COLLECTED"
             and 0 <= stage["elapsed_seconds"] <= PINNED_LIMITS["per_process_seconds"],
             "original native stage " + name)
        checked(stage["stdout"].encode("utf-8"), stage["stdout_identity"], "Family " + name + " stdout")
        checked(stage["stderr"].encode("utf-8"), stage["stderr_identity"], "Family " + name + " stderr")
    need(r["object_versions"] == [{"stage": "compile", "identity": p["object"],
                                  "path": root + "/quarantine/" + p["source"]["git_blob"] + "/compile.olean"}],
         "same preserved object for official replay")
    need(r["expected_public_theorem_audits"] == r["expected_imported_axiom_reports"] == 5
         and r["inline_axiom_audit"] == audit_output(r["stages"]["compile"], p["ordered_audits"])
         and r["imported_axiom_audit"] == audit_output(r["stages"]["imported_axiom_audit"], p["imported_full_type_names"])
         and r["inline_axiom_audit"]["passed"] is True and r["imported_axiom_audit"]["passed"] is True
         and r["imported_api_type_checks"] == a["full_types"]
         and r["imported_api_type_checks"]["passed"] is True
         and r["imported_api_type_checks"]["names"] == p["imported_full_type_names"]
         and r["imported_api_type_checks"]["source"] == p["imported_full_type_driver"],
         "literal inline and imported five-report qualification")
    expected_binding = {
        "schema": "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",
        "status": "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT", "repository": REPO, "branch": BRANCH,
        "run_id": str(original["run"]), "run_attempt": 1, "head": original["head"],
        "workflow_id": original["workflow_id"], "workflow_path": om["workflow_path"],
        "job_id": original["job"], "job_name": om["workflow_job_name"],
        "owner_anchor": om["owner_anchor"], "claim_marker": om["claim_marker"],
        "manifest": pins["original_manifest"], "controller": om["controller_identity"],
        "source_catalog": pins["original_source_catalog"], "provider_catalog": pins["original_provider_catalog"],
        "module": p["module"], "source": p["source"], "ordered_audits": p["ordered_audits"],
        "verification_scope": target["verification_scope"], "proof_claim": target["proof_claim"],
        "max_original_compiler_entries": 1, "probe_artifact": original["probe_artifact"],
        "initial_context_artifact": original["initial_context_artifact"],
        "direct_project_dependency_plan": [{"kind": "COPIED_EXACT_PROVIDER", "module": SAFE_PROVIDER_SPEC["module"],
             "source": SAFE_PROVIDER_SPEC["source"], "object": SAFE_PROVIDER_SPEC["object"]}],
        "fresh_dependency_policy": om["fresh_dependency_policy"], "excluded_prior_sources": om["excluded_prior_source_ids"],
        "prior_http403_not_resolved_or_retried": True, "root_create_only_file_required": True,
        "global_entry_path": om["global_source_entry_prefix"] + "/" + p["source"]["git_blob"] + ".json"}
    need(len(expected_binding) == len(b) == 31 and b == expected_binding,
         "complete historical31-field binding with original owner")
    entry = r["original_entry"]
    need(entry["binding"] == b and entry["binding_identity"] == pins["original_binding"]
         and entry["binding_path"] == b["global_entry_path"] and entry["commit"] == original["binding_commit"]
         and entry["created_by_this_controller"] is False and entry["repository_write_by_runner"] is False
         and entry["readback_complete"] is True and entry["source_invocations"] == 0
         and entry["local_status"] == "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
         and entry["once_only_claim_remains_held_on_any_failure"] is True,
         "original zero-to-one entry custody")
    creation = entry["creation_authority"]
    expected_create = {
        "source_git_blob": p["source"]["git_blob"], "tool": "mcp__codex_apps__github_create_file",
        "request": {"repository_full_name": REPO, "branch": BRANCH, "path": b["global_entry_path"],
                    "content_identity": pins["original_binding"], "sha_argument_supplied": False},
        "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED",
        "response": {"commit_sha": original["binding_commit"]}}
    need(creation["original_connector_record"] == expected_create
         and creation["commit"] == original["binding_commit"] and creation["single_added_file_commit_verified"] is True
         and creation["creation_method_authority"] == "ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE"
         and creation["HTTP_status_not_exposed_by_connector"] is True
         and r["source_entry_claim_created"] is True and r["root_original_binding_exists"] is True
         and r["source_entry_claim_created_by_runner"] is False and r["root_original_binding_validated"] is True
         and r["local_exclusive_intent_created"] is True
         and r["source_entry_claim_creation_authority"] == "ROOT_ORIGINAL_CREATE_FILE_RESPONSE_AND_SINGLE_ADDED_FILE_COMMIT",
         "supported original create-only authority")
    need(entry["resolved_project_providers_before_entry"] ==
         [dict(b["direct_project_dependency_plan"][0], resolution="EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED")],
         "same accepted Safe direct parent")
    for name, role in (("compile_carrier", "compile_carrier"), ("final_carrier", "result_carrier")):
        carrier = r[name]
        need(carrier == a[role] and carrier["run"] == str(original["run"]) and carrier["head"] == original["head"]
             and type(carrier["artifact_id"]) is int and carrier["artifact_id"] > 0
             and carrier["immutable_overwrite"] is False and carrier["transport"]["exit_code"] == 0
             and carrier["transport"]["wall_timeout"] is False
             and carrier["transport"]["package"] == carrier["package"],
             "exact original artifact carrier " + name)
    need(a["schema"] == "P196_QUIET_GAP_FAMILY_ORIGINAL_ADOPTION_V1"
         and a["status"] == "ACCEPTED_ORIGINAL_COMPILE_KERNEL_AND_TYPED_IMPORTED_AUDITS"
         and a["run"] == original["run"] and a["job"] == original["job"] and a["head"] == original["head"]
         and a["module"] == p["module"] and a["source"] == p["source"] and a["object"] == p["object"]
         and a["original_receipt"] == pins["receipt"] and a["source_invocations"] == 1
         and a["accepted_source_replays"] == 0 and a["public_theorems"] == 5
         and a["inline_audit"] == r["inline_axiom_audit"] and a["imported_audit"] == r["imported_axiom_audit"]
         and a["P196"] == "OPEN" and p["qualified_receipt"] == pins["receipt"] and p["root_adoption"] == pins["adoption"],
         "literal Root original-evidence adoption and retained scope")
    return d

