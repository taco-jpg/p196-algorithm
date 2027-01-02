def validate_d434_original_pass():
    """Validate only immutable original acceptance, source-entry custody and physical copy."""
    global D434_COPY_VALIDATED
    D434_COPY_VALIDATED = False
    def require(ok, label):
        if not ok:
            raise RuntimeError("Accepted d434 copy: " + label)
    require(MOD11_COPY_VALIDATED is True and HISTORY_COPY_VALIDATED is True,
            "canonical mod11/history prerequisites were not validated")
    policy, _ = pinned_json(D434_COPY_POLICY_PIN, "Exact d434 original copy policy")
    require(policy == D434_COPY_POLICY and M["accepted_d434_copy_authority"] == D434_COPY_POLICY_PIN
            and PROVIDERS["accepted_d434_copy_authority"] == D434_COPY_POLICY_PIN,
            "current policy binding differs")
    require(policy["pins"]["original_providers"] == D434_ORIGINAL_PROVIDER_CATALOG_PIN,
            "original canonical12 provider identity differs")
    require(PROVIDERS["count"] == 13
            and PROVIDERS["accepted_pairs"] == PROVIDER_SPECS
            and PROVIDERS["compiled_proof_providers"] == [MOD11_PROVIDER_SPEC, HISTORY_PROVIDER_SPEC, D434_PROVIDER_SPEC],
            "current exact13 provider tuples differ")
    p = D434_PROVIDER_SPEC
    pins = policy["pins"]
    require(set(pins) == set(policy["required_input_names"]) and len(pins) == 13,
            "complete thirteen-input evidence set differs")
    d = {}
    for name in policy["required_input_names"]:
        pin = pins[name]
        if name in ("source", "original_controller", "raw_admission"):
            if pin["git_blob"] not in RECEIPT_CACHE:
                raw = blob(pin["git_blob"])
                checked(raw, pin, "d434 original " + name)
                RECEIPT_CACHE[pin["git_blob"]] = (raw.decode("utf-8"), raw)
            d[name], raw = RECEIPT_CACHE[pin["git_blob"]]
            checked(raw, pin, "d434 original " + name)
        else:
            d[name], _ = pinned_json(pin, "d434 original " + name)
    o = policy["original"]
    r, a, s, c = d["receipt"], d["Root_adoption"], d["terminal_summary"], d["creation"]
    original_m, original_p, original_c = d["original_manifest"], d["original_providers"], d["original_source_catalog"]
    t, ph, mat = d["transport"], d["physical"], d["materialization"]
    require(p["module"] == policy["module"] and p["source"] == policy["source"]
            and p["object"] == policy["object"] and p["imports"] == policy["imports"]
            and p["transport"] == {"kind": "RAW_GIT", "payload": p["object"]},
            "provider/source/object/import/transport tuple differs")
    require(original_p["count"] == 12 and original_p["accepted_pairs"] == PROVIDER_SPECS
            and original_p["compiled_proof_providers"] == [MOD11_PROVIDER_SPEC, HISTORY_PROVIDER_SPEC]
            and original_p["topological_order"] == PROVIDERS["topological_order"][:-1],
            "literal canonical12 prefix differs")
    require(original_m["status"] == "ROOT_FROZEN_FOR_ONE_EXECUTION"
            and original_m["repository"] == REPO and original_m["branch"] == "main"
            and original_m["controller_identity"] == pins["original_controller"]
            and original_m["source_catalog"] == pins["original_source_catalog"]
            and original_m["provider_catalog"] == pins["original_providers"]
            and original_m["runtime"] == PINNED_RUNTIME and original_m["checker"] == PINNED_CHECKER
            and original_m["limits"] == PINNED_LIMITS
            and original_m["standard_object_catalog"] == M["standard_object_catalog"],
            "original frozen runtime/catalog boundary differs")
    target = original_c["sources"][0]
    require(len(original_c["sources"]) == 4 and target["module"] == p["module"]
            and target["source_identity"] == p["source"] and target["full_source_utf8"] == d["source"]
            and target["imports"] == p["imports"] and target["exact_ordered_audit_names"] == o["ordered_audits"]
            and target["exact_ordered_imported_audit_names"] == o["ordered_audits"]
            and target["expected_audit_count"] == 17 and target["expected_imported_audit_count"] == 17,
            "original catalog source and audits differ")
    require(re.findall(r"^import\s+(\S+)\s*$", d["source"], re.M) == p["imports"]
            and [p["module"] + "." + n for n in re.findall(r"^#print axioms (\S+)\s*$", d["source"], re.M)] == o["ordered_audits"],
            "original source import/audit text differs")
    require(r["schema"] == "FFBA_ROOT361_ORIGINAL_TARGET_V1"
            and r["module"] == p["module"] and r["source"] == p["source"] and r["source_after"] == p["source"]
            and r["exact_source_utf8"] == d["source"] and r["object"] == p["object"]
            and r["source_catalog"] == pins["original_source_catalog"]
            and r["input_manifest"] == pins["original_manifest"] and r["source_commit"] == o["head"]
            and type(r["source_catalog_index"]) is int and r["source_catalog_index"] == 0
            and r["original_catalog_sequence"] is None and r["imports"] == p["imports"],
            "original receipt source/manifest/index identity differs")
    require(r["status"] == PASS and r["verification_status"] == PASS
            and type(r["invocations"]) is int and r["invocations"] == 1
            and r["expected_public_theorem_audits"] == 17 and r["expected_imported_axiom_reports"] == 17
            and r["expected_existing_api_type_checks"] == [] and r["record_path"] == "targets/target001.json"
            and r["accepted_provider_compiles"] == 0 and r["accepted_provider_replays"] == 0
            and r["entry_kind"] == "FRESH_ORIGINAL_FIRST_COMPILATION"
            and r["provider_source_objects_unchanged"] is True
            and r["runtime_integrity_before"] == o["runtime"] and r["runtime_integrity_after"] == o["runtime"],
            "original three-gate acceptance or integrity differs")
    require(o["runtime"]["status"] == "EXACT" and o["runtime"]["standard_object_count"] == 1471
            and o["runtime"]["standard_catalog"] == M["standard_object_catalog"]
            and o["runtime"]["lean_sha256"] == PINNED_RUNTIME["lean_binary_sha256"]
            and o["runtime"]["checker_identity"]["sha256"] == COPY_RUNTIME["checker_sha256"],
            "original runtime qualification differs")
    require(set(r["stages"]) == {"compile", "official_checker", "imported_axiom_audit"},
            "original verification stage set differs")
    for name in ("compile", "official_checker", "imported_axiom_audit"):
        stage = r["stages"][name]
        require(type(stage["exit_code"]) is int and stage["exit_code"] == 0
                and stage["wall_timeout"] is False and stage["process_created"] is True
                and stage["status"] == "COLLECTED" and 0 <= stage["elapsed_seconds"] <= 1200,
                "original process gate differs: " + name)
        checked(stage["stdout"].encode(), stage["stdout_identity"], "d434 original " + name + " stdout")
        checked(stage["stderr"].encode(), stage["stderr_identity"], "d434 original " + name + " stderr")
        require(stage["stderr"] == "", "nonempty original accepted stderr: " + name)
    require(r["stages"]["compile"]["argv"][1:3] == ["-j1", "-o"]
            and r["stages"]["compile"]["argv"][-1] == p["module"].replace(".", "/") + ".lean"
            and r["stages"]["official_checker"]["argv"][1:] == ["-v", p["module"]]
            and r["stages"]["official_checker"]["stdout"] == "replaying " + p["module"] + "\n"
            and r["stages"]["imported_axiom_audit"]["argv"][1] == "-j1",
            "original compiler/checker/import process commands differ")
    require(len(r["object_versions"]) == 1 and r["object_versions"][0]["stage"] == "compile"
            and r["object_versions"][0]["identity"] == p["object"]
            and r["compile_preserved_before_checker"] is True,
            "same emitted object or pre-checker preservation differs")
    inline = audit_output(r["stages"]["compile"], o["ordered_audits"])
    imported = audit_output(r["stages"]["imported_axiom_audit"], o["ordered_audits"])
    require(inline["passed"] is True and imported["passed"] is True
            and inline == r["inline_axiom_audit"] and imported == r["imported_axiom_audit"]
            and inline == imported and len(inline["reports"]) == 17,
            "seventeen original inline/imported audit reports differ")
    expected_probe = "import " + p["module"] + "\n" + "".join("\n#print axioms " + n + "\n" for n in o["ordered_audits"])
    require(r["imported_audit_source_utf8"] == expected_probe
            and r["imported_api_type_checks"] == {
                "names": [], "command_template": "LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS",
                "passed": True, "source": ident(expected_probe.encode())},
            "original literal imported audit program differs")
    b = c["binding"]
    require(type(b) is dict and len(b) == 31 and b == o["binding"]
            and type(b["run_id"]) is str and b["run_id"] == o["run_id_string"]
            and type(b["run_attempt"]) is int and b["run_attempt"] == 1
            and type(b["job_id"]) is int and b["job_id"] == o["job_id"]
            and b["head"] == o["head"] and b["manifest"] == pins["original_manifest"]
            and b["controller"] == pins["original_controller"] and b["source_catalog"] == pins["original_source_catalog"]
            and b["provider_catalog"] == pins["original_providers"]
            and b["source"] == p["source"] and b["module"] == p["module"]
            and b["ordered_audits"] == o["ordered_audits"]
            and b["max_original_compiler_entries"] == 1,
            "exact typed original31 binding differs")
    expected_dependencies = []
    for module in p["imports"]:
        rows = [q for q in original_p["accepted_pairs"] + original_p["compiled_proof_providers"] if q["module"] == module]
        require(len(rows) == 1, "missing unique original copied dependency: " + module)
        q = rows[0]
        expected_dependencies.append({"kind": "COPIED_EXACT_PROVIDER", "module": module,
                                      "source": q["source"], "object": q["object"]})
    require(b["direct_project_dependency_plan"] == expected_dependencies,
            "original two copied dependencies differ")
    require(c["tool"] == "mcp__codex_apps__github_create_file" and c["source_git_blob"] == p["source"]["git_blob"]
            and c["binding_identity"] == o["binding_identity"] and c["absence_head"] == o["absence_head"]
            and set(c["arguments"]) == {"repository_full_name", "branch", "path", "message", "content"}
            and c["arguments"]["repository_full_name"] == REPO and c["arguments"]["branch"] == "main"
            and c["arguments"]["path"] == b["global_entry_path"]
            and json.loads(c["arguments"]["content"]) == b,
            "original supported create-only request differs")
    checked(c["arguments"]["content"].encode(), o["binding_identity"], "d434 original create request full content")
    require(c["original_response"]["isError"] is False
            and c["original_response"]["structuredContent"] == {"commit_sha": o["creation_commit"]},
            "original supported create response differs")
    commit = c["full_creation_commit"]
    require(commit["sha"] == o["creation_commit"] and [x["sha"] for x in commit["parents"]] == [o["absence_head"]]
            and len(commit["files"]) == 1 and commit["files"][0]["filename"] == b["global_entry_path"]
            and commit["files"][0]["status"] == "added"
            and commit["files"][0]["sha"] == o["binding_identity"]["git_blob"],
            "sole-added original binding commit differs")
    wrapper = c["full_commit_response"]["structuredContent"]
    require(json.loads(wrapper["content"]) == commit
            and json.loads(wrapper["structuredContent"]["content"]) == commit,
            "complete original commit wrapper projections differ")
    rb = c["full_file_readback"]["structuredContent"]
    require(rb["encoding"] == "utf-8" and rb["sha"] == o["binding_identity"]["git_blob"]
            and rb["content"] == c["arguments"]["content"] and json.loads(rb["content"]) == b,
            "complete original UTF8 file readback differs")
    checked(rb["content"].encode(), o["binding_identity"], "d434 original complete binding readback")
    raw_admission = d["raw_admission"]
    begin, end = o["admission_begin"], o["admission_end"]
    require(raw_admission.count(begin) == 1 and raw_admission.count(end) == 1
            and raw_admission.index(begin) < raw_admission.index(end), "original admission markers differ")
    admission = json.loads(raw_admission[raw_admission.index(begin) + len(begin):raw_admission.index(end)].strip())
    require(admission == o["admission"]
            and set(admission) == {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "zero_entry_adoption", "entries"}
            and admission["schema"] == "FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1"
            and admission["repository"] == REPO
            and type(admission["run_id"]) is str and admission["run_id"] == o["run_id_string"]
            and type(admission["run_attempt"]) is int and admission["run_attempt"] == 1
            and admission["head"] == o["head"] and admission["manifest"] == pins["original_manifest"]
            and len(admission["entries"]) == 4,
            "complete historical eight-field admission differs")
    admission_rows = [x for x in admission["entries"] if x["source_git_blob"] == p["source"]["git_blob"]]
    require(len(admission_rows) == 1, "missing unique original d434 admission")
    entry = admission_rows[0]
    require(entry["tool"] == c["tool"] and entry["request"] == {
                "repository_full_name": REPO, "branch": "main", "path": b["global_entry_path"],
                "content_identity": o["binding_identity"], "sha_argument_supplied": False}
            and entry["response_disposition"] == "ORIGINAL_SUCCESS_RESULT_COLLECTED"
            and entry["response"] == c["original_response"]["structuredContent"],
            "original admission/create request-response join differs")
    oe = r["original_entry"]
    require(oe["commit"] == o["creation_commit"] and oe["binding_path"] == b["global_entry_path"]
            and oe["binding_identity"] == o["binding_identity"] and oe["binding"] == b
            and oe["creation_authority"] == {
                "original_connector_record": entry, "commit": o["creation_commit"],
                "single_added_file_commit_verified": True,
                "creation_method_authority": "ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE",
                "HTTP_status_not_exposed_by_connector": True}
            and oe["created_by_this_controller"] is False and oe["readback_complete"] is True
            and oe["observed_ref"] == "main" and oe["local_status"] == "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
            and type(oe["source_invocations"]) is int and oe["source_invocations"] == 0
            and oe["repository_write_by_runner"] is False
            and oe["once_only_claim_remains_held_on_any_failure"] is True,
            "original pre-Popen entry authority differs")
    require(oe["resolved_project_providers_before_entry"] == [
                dict(x, resolution="EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED") for x in expected_dependencies]
            and r["source_entry_claim_created"] is True and r["source_entry_claim_created_by_runner"] is False
            and r["source_entry_claim_creation_authority"] == "ROOT_ORIGINAL_CREATE_FILE_RESPONSE_AND_SINGLE_ADDED_FILE_COMMIT"
            and r["root_original_binding_validated"] is True and r["local_exclusive_intent_created"] is True,
            "original resolved dependencies/local intent differs")
    require(type(s["run_id"]) is str and s["run_id"] == o["run_id_string"] and s["head"] == o["head"]
            and s["status"] == "COMPLETE_WITH_REJECTIONS_OR_UNENTERED"
            and len(s["targets"]) == 4 and [x["status"] for x in s["targets"]] == o["terminal_status_vector"]
            and [x["invocations"] for x in s["targets"]] == o["terminal_invocations"]
            and s["root_bindings"][p["source"]["git_blob"]] == o["creation_commit"]
            and s["accepted_provider_compiles"] == 0 and s["accepted_provider_replays"] == 0
            and s["source_entry_claims_for_blocked_targets"] == 0 and s["repository_api_mutations"] == 0
            and s["usable_provider_count"] == 13 and s["verified_public_theorem_audits"] == 17,
            "original terminal run/count/result vector differs")
    terminal_keys = ("module", "source", "status", "verification_status", "verification_scope", "proof_claim",
                     "expected_public_theorem_audits", "expected_imported_axiom_reports",
                     "expected_existing_api_type_checks", "invocations", "record_path", "original_entry")
    terminal_row = {k: r[k] for k in terminal_keys}
    terminal_row["blocked_by"] = []
    require(s["targets"][0] == terminal_row, "complete original13-field terminal row differs")
    require(s["audit_probe"]["status"] == "PROBE_PASS_NO_P196_CREDIT"
            and s["audit_probe"]["carrier"]["artifact_id"] == b["probe_artifact"]
            and s["initial_context_carrier"]["artifact_id"] == b["initial_context_artifact"],
            "original probe/context binding differs")
    require(a["status"] == "ONE_ACTUAL_FULL_PASS_ONE_MEASURED_OOM_TWO_UNENTERED"
            and a["repository"] == REPO and type(a["run_id"]) is int and a["run_id"] == o["run_id"]
            and type(a["job_id"]) is int and a["job_id"] == o["job_id"] and a["head"] == o["head"]
            and a["manifest"] == pins["original_manifest"] and a["source_catalog"] == pins["original_source_catalog"]
            and a["provider_catalog"] == pins["original_providers"] and a["terminal_summary"] == pins["terminal_summary"]
            and len(a["accepted"]) == 1 and a["accepted_provider_compiles"] == 0 and a["accepted_provider_replays"] == 0,
            "Root adoption original run/source boundary differs")
    accepted = a["accepted"][0]
    require(accepted["target_index"] == 1 and accepted["module"] == p["module"]
            and accepted["source"] == p["source"] and accepted["object"] == p["object"]
            and accepted["receipt"] == pins["receipt"] and accepted["status"] == PASS
            and accepted["original_compiler_invocations"] == 1
            and accepted["ordered_audits"] == o["ordered_audits"]
            and accepted["axiom_reports"] == inline["reports"]
            and accepted["inline_and_imported_reports_exactly_equal"] is True
            and accepted["public_theorem_audits"] == 17 and accepted["object_identical_through_all_stages"] is True
            and accepted["provider_sources_objects_unchanged"] is True and accepted["runtime_unchanged"] is True
            and accepted["original_binding"] == o["binding_identity"]
            and accepted["original_creation_commit"] == o["creation_commit"]
            and accepted["original_creation_custody"] == pins["creation"],
            "Root adopted target acceptance differs")
    expected_stages = [{"name": name, "exit_code": r["stages"][name]["exit_code"],
                        "wall_timeout": r["stages"][name]["wall_timeout"],
                        "elapsed_seconds": r["stages"][name]["elapsed_seconds"],
                        "stdout": r["stages"][name]["stdout_identity"],
                        "stderr": r["stages"][name]["stderr_identity"]}
                       for name in ("compile", "official_checker", "imported_axiom_audit")]
    require(accepted["stages"] == expected_stages and accepted["compile_carrier"] == r["compile_carrier"]
            and accepted["final_carrier"] == r["final_carrier"]
            and r["transport_status"] == "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED",
            "Root three-stage/carrier projection differs")
    for carrier_name in ("compile_carrier", "final_carrier"):
        carrier = r[carrier_name]
        require(type(carrier["artifact_id"]) is int and type(carrier["run"]) is str
                and carrier["run"] == o["run_id_string"] and carrier["head"] == o["head"]
                and carrier["immutable_overwrite"] is False and carrier["transport"]["exit_code"] == 0
                and carrier["transport"]["wall_timeout"] is False
                and carrier["transport"]["package"] == carrier["package"],
                "original immutable carrier differs: " + carrier_name)
    require(t["status"] == "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION"
            and t["repository"] == REPO and t["source"] == p["source"] and t["object"] == p["object"]
            and t["Root_adoption"] == pins["Root_adoption"] and t["original_full_PASS_receipt"] == pins["receipt"]
            and type(t["original_run"]) is int and t["original_run"] == o["run_id"]
            and t["original_head"] == o["head"] and type(t["current_run"]) is str
            and t["current_run"] == str(policy["physical"]["transport_run"])
            and t["current_head"] == policy["physical"]["transport_head"] and t["current_attempt"] == 1,
            "transport original and current identities differ")
    compile_carrier = r["compile_carrier"]
    require(t["artifact_id"] == compile_carrier["artifact_id"] and t["artifact_name"] == compile_carrier["artifact_name"]
            and t["outer_archive"] == compile_carrier["outer_archive"] and t["package"] == compile_carrier["package"]
            and t["package_member"] == compile_carrier["package_member"]
            and t["extracted_member"] == "object/" + p["module"].replace(".", "/") + ".olean"
            and t["artifact_metadata"]["workflow_run"]["id"] == o["run_id"]
            and t["artifact_metadata"]["workflow_run"]["head_sha"] == o["head"]
            and t["artifact_metadata"]["id"] == compile_carrier["artifact_id"]
            and t["artifact_metadata"]["digest"] == "sha256:" + compile_carrier["outer_archive"]["sha256"],
            "transport exact original artifact/object membership differs")
    require(all(type(t[k]) is int and t[k] == 0 for k in (
                "compiler_invocations", "checker_invocations", "provider_rebuilds", "source_entries",
                "original_job_log_endpoint_reads", "repository_mutations", "request_retries",
                "archive_extractions_to_filesystem", "non_object_tar_file_contents_read"))
            and t["signed_redirect_authorization_forwarded"] is False
            and len(t["requests"]) == 4 and [x["status"] for x in t["requests"]] == [200, 200, 302, 200]
            and all(x["method"] == "GET" for x in t["requests"])
            and [x["authorization_attached"] for x in t["requests"]] == [True, True, True, False],
            "transport no-replay/read-only authority differs")
    require(ph["status"] == "EXACT_FULL_BYTES_PASS" and ph["repository"] == REPO
            and ph["module"] == p["module"] and ph["source"] == p["source"]
            and ph["accepted_object"] == p["object"] and ph["payload"] == p["object"]
            and ph["carrier_kind"] == "RAW_GIT" and ph["encoding"] == "base64"
            and ph["commit"] == policy["physical"]["payload_commit"] and ph["path"] == policy["physical"]["payload_path"]
            and ph["full_base64_equal"] is True and ph["full_decoded_payload_identity_checked"] is True
            and ph["descriptor"] is None and ph["proof_replays"] == 0
            and ph["original_acceptance"] == pins["Root_adoption"] and ph["original_compile_receipt"] == pins["receipt"]
            and ph["transport_receipt"] == pins["transport"],
            "complete physical Git payload/readback differs")
    require(mat["status"] == "PHYSICAL_ORIGINAL_OBJECT_AVAILABLE" and mat["module"] == p["module"]
            and mat["source"] == p["source"] and mat["object"] == p["object"]
            and mat["original_adoption"] == pins["Root_adoption"] and mat["original_receipt"] == pins["receipt"]
            and mat["transport_receipt"] == pins["transport"] and mat["physical_receipt"] == pins["physical"]
            and mat["payload_commit"] == ph["commit"] and mat["payload_path"] == ph["path"]
            and type(mat["transport_run"]) is int and mat["transport_run"] == policy["physical"]["transport_run"]
            and type(mat["transport_job"]) is int and mat["transport_job"] == policy["physical"]["transport_job"]
            and mat["transport_head"] == policy["physical"]["transport_head"]
            and all(type(mat[k]) is int and mat[k] == 0 for k in (
                "original_proof_replays", "new_theorems", "source_entries", "original_proof_log_endpoint_recalls")),
            "Root physical materialization joins differ")
    D434_COPY_VALIDATED = True
    return {"kind": "EXACT_ORIGINAL_D434_FULL_PASS_COPY", "module": p["module"], "source": p["source"],
            "object": p["object"], "imports": p["imports"], "policy": D434_COPY_POLICY_PIN,
            "original_evidence": dict(pins), "original_native_run": o["run_id"], "original_native_head": o["head"],
            "original_native_invocations": 1, "original_pre_entry_source_invocations": 0,
            "original_separate_official_checker": True, "retained_transport": p["transport"],
            "current_source_compiler_invocations": 0, "current_checker_invocations": 0,
            "new_official_checker_credit": False, "no_compile": True, "no_replay": True}

