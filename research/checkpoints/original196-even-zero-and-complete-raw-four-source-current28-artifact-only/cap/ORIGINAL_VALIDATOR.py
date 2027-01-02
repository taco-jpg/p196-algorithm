def validate_cap_original_pass(available):
    """Qualify one exact accepted cap copy over the literal prior32 context."""
    def need(ok, label):
        if not ok:
            raise RuntimeError("Accepted complete cap original: " + label)
    pins, policy = CAP_ORIGINAL_PINS, CAP_COPY_POLICY
    need(REPAIR_PARENT_COPIES_VALIDATED is True
         and available == {p["module"] for p in CURRENT32_PROVIDER_SPECS}
         and len(available) == 32, "exact unchanged current32 qualification")
    saved_policy, _ = pinned_json(CAP_COPY_POLICY_PIN, "Exact accepted cap copy policy")
    need(saved_policy == policy and policy["provider"] == CAP_PROVIDER_SPEC,
         "exact cap policy and provider")
    d = {name: pinned_json(pin, "Cap accepted original " + name)[0]
         for name, pin in pins.items()}
    om, oc, op = (d["original_manifest"], d["original_source_catalog"], d["original_provider_catalog"])
    original = policy["original"]
    need(om["status"] == "ROOT_FROZEN_FOR_ONE_EXECUTION"
         and om["repository"] == REPO and om["branch"] == BRANCH
         and om["controller_identity"] == original["controller"]
         and om["source_catalog"] == pins["original_source_catalog"]
         and om["provider_catalog"] == pins["original_provider_catalog"]
         and om["runtime"] == PINNED_RUNTIME and om["checker"] == PINNED_CHECKER
         and om["limits"] == PINNED_LIMITS and om["allowed_axioms"] == ["propext", "Classical.choice", "Quot.sound"]
         and om["standard_object_catalog"] == COPY_RUNTIME["standard_object_catalog"],
         "complete original frozen runtime and copy context")
    need(op["count"] == op["required_union"] == 32 and op["unused_providers"] == 0
         and op["accepted_pairs"] + op["compiled_proof_providers"] == CURRENT32_PROVIDER_SPECS
         and oc["source_count"] == len(oc["sources"]) == 4,
         "literal original thirty-two-provider and four-source catalogues")
    current = {p["module"]: p for p in CURRENT32_PROVIDER_SPECS}
    case_index, role, p = 0, "cap", CAP_PROVIDER_SPEC
    r, a = d[role + "_receipt"], d[role + "_adoption"]
    target = oc["sources"][case_index]
    need(p["module"] not in available and p["module"] not in current
         and all(i in available for i in p["imports"])
         and p["original_target_index"] == case_index + 1
         and p["original_run"] == str(original["run"])
         and p["original_job"] == original["job"] and p["original_head"] == original["head"],
         role + " copied source and original run")
    need(target["module"] == p["module"] and target["source_identity"] == p["source"]
         and target["imports"] == p["imports"]
         and target["entry_kind"] == p["original_entry_kind"] == "FRESH_ORIGINAL_FIRST_COMPILATION"
         and target["native_entries_at_preparation"] == 0
         and target["full_source_utf8"] == r["exact_source_utf8"]
         and target["expected_audit_count"] == target["expected_imported_audit_count"] == 5
         and target["exact_ordered_audit_names"] == p["ordered_audits"]
         and target["exact_ordered_imported_audit_names"] == p["ordered_imported_audits"]
         and [x["name"] for x in target["full_imported_type_assertions"]] == p["imported_full_type_names"]
         and target["imported_audit_source_identity"] == p["imported_full_type_driver"]
         and target["imported_audit_source_utf8"] == r["imported_audit_source_utf8"],
         role + " literal original source and complete typed driver")
    checked(r["exact_source_utf8"].encode("utf-8"), p["source"], role + " source")
    checked(r["imported_audit_source_utf8"].encode("utf-8"), p["imported_full_type_driver"], role + " driver")
    need(re.findall(r"^import\s+(\S+)\s*$", r["exact_source_utf8"], re.M) == p["imports"],
         role + " exact imported modules")
    need(r["schema"] == "FFBA_ROOT361_ORIGINAL_TARGET_V1"
         and r["status"] == r["verification_status"] == PASS
         and type(r["invocations"]) is int and r["invocations"] == 1
         and r["module"] == p["module"] and r["source"] == r["source_after"] == p["source"]
         and r["object"] == p["object"] and r["imports"] == p["imports"]
         and r["source_catalog"] == pins["original_source_catalog"] and r["source_catalog_index"] == case_index
         and r["input_manifest"] == pins["original_manifest"] and r["source_commit"] == original["head"]
         and r["accepted_provider_compiles"] == r["accepted_provider_replays"] == 0
         and r["provider_source_objects_unchanged"] is True and r["compile_preserved_before_checker"] is True
         and r["transport_status"] == "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED",
         role + " complete original accepted receipt")
    runtime = r["runtime_integrity_before"]
    need(runtime == r["runtime_integrity_after"] and runtime["status"] == "EXACT"
         and runtime["standard_object_count"] == 1471
         and runtime["standard_catalog"] == COPY_RUNTIME["standard_object_catalog"]
         and runtime["lean_sha256"] == PINNED_RUNTIME["lean_binary_sha256"]
         and runtime["checker_identity"]["sha256"] == COPY_RUNTIME["checker_sha256"],
         role + " unchanged original runtime")
    root, relative = original["runtime_root"], p["module"].replace(".", "/")
    context = root + "/context"
    commands = {
        "compile": [root + "/lean-4.19.0-linux/bin/lean", "-j1", "-o",
                    context + "/" + relative + ".olean", relative + ".lean"],
        "official_checker": [root + "/lean4checker/.lake/build/bin/lean4checker", "-v", p["module"]],
        "imported_axiom_audit": [root + "/lean-4.19.0-linux/bin/lean", "-j1",
                                 root + "/Audit" + str(case_index + 1) + ".lean"]}
    need(set(r["stages"]) == set(commands), role + " exact three native stages")
    for name, argv in commands.items():
        stage = r["stages"][name]
        need(stage["argv"] == argv and stage["cwd"] == context
             and stage["exit_code"] == 0 and stage["wall_timeout"] is False
             and stage["process_created"] is True and stage["status"] == "COLLECTED"
             and type(stage["pid"]) is int and stage["pid"] > 0
             and 0 <= stage["elapsed_seconds"] <= PINNED_LIMITS["per_process_seconds"],
             role + " original native stage " + name)
        checked(stage["stdout"].encode("utf-8"), stage["stdout_identity"], role + " " + name + " stdout")
        checked(stage["stderr"].encode("utf-8"), stage["stderr_identity"], role + " " + name + " stderr")
        need(a["processes"][name] == {"argv": argv, "cwd": context, "pid": stage["pid"],
             "exit_code": 0, "wall_timeout": False,
             "elapsed_seconds": stage["elapsed_seconds"], "stdout": stage["stdout_identity"],
             "stderr": stage["stderr_identity"]}, role + " Root original process adoption " + name)
    need(r["object_versions"] == [{"stage": "compile", "identity": p["object"],
                                  "path": root + "/quarantine/" + p["source"]["git_blob"] + "/compile.olean"}],
         role + " same original object for checker and driver")
    need(r["expected_public_theorem_audits"] == r["expected_imported_axiom_reports"] == 5
         and r["inline_axiom_audit"] == audit_output(r["stages"]["compile"], p["ordered_audits"])
         and r["imported_axiom_audit"] == audit_output(r["stages"]["imported_axiom_audit"], p["ordered_imported_audits"])
         and r["inline_axiom_audit"]["passed"] is True and r["imported_axiom_audit"]["passed"] is True
         and r["imported_api_type_checks"] == a["imported_type_checks"]
         and r["imported_api_type_checks"]["passed"] is True
         and r["imported_api_type_checks"]["names"] == p["imported_full_type_names"]
         and len(p["imported_full_type_names"]) == 9
         and r["imported_api_type_checks"]["source"] == p["imported_full_type_driver"],
         role + " exact five reports and nine full imported types")
    plan = [{"kind": "COPIED_EXACT_PROVIDER", "module": i,
             "source": current[i]["source"], "object": current[i]["object"]} for i in p["imports"]]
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
        "direct_project_dependency_plan": plan, "fresh_dependency_policy": om["fresh_dependency_policy"],
        "excluded_prior_sources": om["excluded_prior_source_ids"], "prior_http403_not_resolved_or_retried": True,
        "root_create_only_file_required": True,
        "global_entry_path": om["global_source_entry_prefix"] + "/" + p["source"]["git_blob"] + ".json"}
    entry, b = r["original_entry"], r["original_entry"]["binding"]
    need(len(expected_binding) == len(b) == 31 and b == expected_binding,
         role + " complete original31-field binding with historical owner")
    need(entry["binding_identity"] == a["binding"] == p["original_binding"]
         and entry["binding_path"] == b["global_entry_path"] == p["original_binding_path"]
         and entry["commit"] == a["binding_commit"] == p["original_binding_commit"]
         and entry["created_by_this_controller"] is False and entry["repository_write_by_runner"] is False
         and entry["readback_complete"] is True and entry["source_invocations"] == 0
         and entry["local_status"] == "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
         and entry["once_only_claim_remains_held_on_any_failure"] is True,
         role + " original zero-to-one entry custody")
    creation = entry["creation_authority"]
    need(creation["original_connector_record"] == {
            "source_git_blob": p["source"]["git_blob"], "tool": "mcp__codex_apps__github_create_file",
            "request": {"repository_full_name": REPO, "branch": BRANCH, "path": b["global_entry_path"],
                        "content_identity": p["original_binding"], "sha_argument_supplied": False},
            "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED",
            "response": {"commit_sha": p["original_binding_commit"]}}
         and creation["commit"] == p["original_binding_commit"]
         and creation["single_added_file_commit_verified"] is True
         and creation["creation_method_authority"] == "ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE"
         and creation["HTTP_status_not_exposed_by_connector"] is True
         and r["source_entry_claim_created"] is True and r["root_original_binding_exists"] is True
         and r["source_entry_claim_created_by_runner"] is False and r["root_original_binding_validated"] is True
         and r["local_exclusive_intent_created"] is True
         and r["source_entry_claim_creation_authority"] == "ROOT_ORIGINAL_CREATE_FILE_RESPONSE_AND_SINGLE_ADDED_FILE_COMMIT",
         role + " actual supported original create")
    need(entry["resolved_project_providers_before_entry"] ==
         [dict(x, resolution="EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED") for x in plan],
         role + " actual exact copied original parents")
    for name in ("compile_carrier", "final_carrier"):
        carrier = r[name]
        need(carrier == a[name] and carrier["run"] == str(original["run"])
             and carrier["head"] == original["head"] and type(carrier["artifact_id"]) is int
             and carrier["artifact_id"] > 0 and carrier["immutable_overwrite"] is False
             and carrier["transport"]["exit_code"] == 0 and carrier["transport"]["wall_timeout"] is False
             and carrier["transport"]["package"] == carrier["package"],
             role + " original artifact carrier " + name)
    need(a["schema"] == "P196_ROOT_ORIGINAL_NATIVE_ADOPTION_V1"
         and a["status"] == "ACCEPTED_ORIGINAL_COMPILE_KERNEL_IMPORTED_FULL_TYPES_AND_AXIOMS"
         and a["original_run"] == original["run"] and a["original_job"] == original["job"]
         and a["original_head"] == original["head"] and a["module"] == p["module"]
         and a["source"] == p["source"] and a["object"] == p["object"]
         and a["original_receipt"] == pins[role + "_receipt"]
         and a["manifest"] == pins["original_manifest"] and a["controller"] == original["controller"]
         and a["inline_axioms"] == r["inline_axiom_audit"] and a["imported_axioms"] == r["imported_axiom_audit"]
         and a["accepted_recompiles"] == a["accepted_replays"] == 0 and a["P196"] == "OPEN"
         and p["qualified_receipt"] == pins[role + "_receipt"] and p["root_adoption"] == pins[role + "_adoption"],
         role + " Root original-evidence adoption")

    custody, admission = d["cap_creation_custody"], d["cap_raw_admission"]
    need(custody["schema"] == "P196_CURRENT32_ORIGINAL_CREATE_FILE_AUTHORITY_V1"
         and custody["run"] == original["run"] and custody["job"] == original["job"]
         and custody["head"] == original["head"] and custody["manifest"] == pins["original_manifest"]
         and a["creation_custody"] == pins["cap_creation_custody"]
         and a["raw_admission"] == pins["cap_raw_admission"],
         "complete original custody and Root adoption")
    need(set(admission) == {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "entries"}
         and admission["schema"] == om["root_binding_details"]["current_admission_schema"]
         and admission["repository"] == REPO and admission["run_id"] == str(original["run"])
         and type(admission["run_attempt"]) is int and admission["run_attempt"] == 1
         and admission["head"] == original["head"] and admission["manifest"] == pins["original_manifest"]
         and len(admission["entries"]) == 4
         and [x["source_git_blob"] for x in admission["entries"]] ==
             [x["source_identity"]["git_blob"] for x in oc["sources"]]
         and admission["entries"][0] == creation["original_connector_record"]
         and custody["admission"] == admission,
         "complete original four-success seven-field admission")
    begin, finish = om["root_binding_details"]["admission_delimiters"]
    raw_admission = RECEIPT_CACHE[pins["cap_raw_admission"]["git_blob"]][1].decode("utf-8")
    need(custody["raw_admission"] == begin + "\n" + raw_admission + finish
         and custody["owner_full_readback"].count(begin) == 1
         and custody["owner_full_readback"].count(finish) == 1
         and custody["owner_full_readback"].count(custody["raw_admission"]) == 1,
         "original delimiter-bearing owner readback")
    successes = [x for x in custody["original_successes"] if x["source_git_blob"] == p["source"]["git_blob"]]
    need(len(successes) == 1, "unique original cap supported success")
    success = successes[0]
    args, response, commit = success["arguments"], success["original_response"], success["full_creation_commit"]
    checked(args["content"].encode("utf-8"), p["original_binding"], "Original cap create contents")
    need(success["tool"] == "mcp__codex_apps__github_create_file"
         and set(args) == {"repository_full_name", "branch", "path", "message", "content"}
         and args["repository_full_name"] == REPO and args["branch"] == BRANCH
         and args["path"] == p["original_binding_path"] and json.loads(args["content"]) == b
         and response["isError"] is False
         and response["structuredContent"]["commit_sha"] == p["original_binding_commit"]
         and commit["sha"] == p["original_binding_commit"] and len(commit["files"]) == 1
         and commit["files"][0]["filename"] == p["original_binding_path"]
         and commit["files"][0]["sha"] == p["original_binding"]["git_blob"]
         and commit["files"][0]["status"] == "added",
         "complete original request, response and sole-added commit")
    run, jobs = custody["actual_run"], custody["actual_jobs"]["jobs"]
    need(run["id"] == original["run"] and run["head_sha"] == original["head"]
         and run["run_attempt"] == 1 and run["workflow_id"] == original["workflow_id"]
         and run["path"] == om["workflow_path"] and len(jobs) == 1
         and jobs[0]["id"] == original["job"] and jobs[0]["run_id"] == original["run"]
         and jobs[0]["head_sha"] == original["head"] and jobs[0]["name"] == om["workflow_job_name"],
         "actual original run and job before entry")
    for key, suffix in (("probe", "audit-probe"), ("context", "initial-context-metadata")):
        artifact = custody[key]
        expected_id = original["probe_artifact"] if key == "probe" else original["initial_context_artifact"]
        need(artifact["id"] == expected_id
             and artifact["name"] == om["prefix"].split("/")[-1] + "-" + str(original["run"]) + "-" + suffix
             and artifact["workflow_run"]["id"] == original["run"]
             and artifact["workflow_run"]["head_sha"] == original["head"],
             "original prerequisite artifact " + key)
    return d

