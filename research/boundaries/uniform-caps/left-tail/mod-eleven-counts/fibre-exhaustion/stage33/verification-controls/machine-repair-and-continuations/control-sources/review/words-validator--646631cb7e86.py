def validate_stage33_words_original(available):
    """Copy the exact original accepted Words object after its measured physical transport."""
    global WORDS_COPY_VALIDATED
    WORDS_COPY_VALIDATED = False
    p = WORDS_PROVIDER_SPEC
    if (len(available) != 22 or p["module"] in available
            or any(i not in available for i in p["imports"])
            or p["source"]["git_blob"] != "544a3eaefcee1d7be43e7379253c783bea3f09a0"
            or p["object"]["git_blob"] != "2bd36eb37000ab5ab3bf263582991ca8514ea342"
            or p["status"] != PASS or p["physical_copy_available"] is not True
            or p["no_compile"] is not True or p["no_replay"] is not True
            or p["qualified_receipt"] != WORDS_EVIDENCE_PINS["receipt"]
            or p["root_adoption"] != WORDS_EVIDENCE_PINS["root_adoption"]):
        raise RuntimeError("Stage33 requires the exact original accepted Words and its existing Defs parent")
    d = {}
    for name, pin in WORDS_EVIDENCE_PINS.items():
        d[name], _ = pinned_json(pin, "Exact original Words copy authority " + name)
    a, r = d["root_adoption"], d["receipt"]
    original, catalog, providers, summary = (d["original_manifest"], d["original_source_catalog"],
                                              d["original_provider_catalog"], d["original_summary"])
    if (a["schema"] != "ROOT_STAGE33_WORDS_NATIVE_ADOPTION_V1"
            or a["status"] != "ACCEPTED_ORIGINAL_COMPILE_KERNEL_IMPORTED_AXIOMS"
            or a["module"] != p["module"] or a["source"] != p["source"] or a["object"] != p["object"]
            or type(a["run_id"]) is not int or a["run_id"] != 53228515945
            or type(a["job_id"]) is not int or a["job_id"] != 164835776800
            or a["head"] != "8ce9698eedb8a38fe71c62635aa89ae305c6bd5f"
            or a["receipt"] != WORDS_EVIDENCE_PINS["receipt"]
            or a["summary"] != WORDS_EVIDENCE_PINS["original_summary"]
            or a["frozen_manifest"] != WORDS_EVIDENCE_PINS["original_manifest"]
            or a["source_retained"] is not True or a["accepted_proof_replay_required"] is not False):
        raise RuntimeError("Exact original Words adoption differs")
    if (type(p["original_run"]) is not int or p["original_run"] != a["run_id"]
            or p["original_job"] != a["job_id"] or p["original_head"] != a["head"]
            or p["original_attempt"] != 1 or p["original_invocations"] != 1
            or r["schema"] != "FFBA_ROOT361_ORIGINAL_TARGET_V1"
            or r["module"] != p["module"] or r["source"] != p["source"] or r["source_after"] != p["source"]
            or r["object"] != p["object"] or r["imports"] != p["imports"]
            or r["source_commit"] != p["original_head"]
            or r["input_manifest"] != WORDS_EVIDENCE_PINS["original_manifest"]
            or r["source_catalog"] != WORDS_EVIDENCE_PINS["original_source_catalog"]
            or type(r["source_catalog_index"]) is not int or r["source_catalog_index"] != 2
            or type(r["invocations"]) is not int or r["invocations"] != 1
            or r["status"] != PASS or r["verification_status"] != PASS
            or r["transport_status"] != "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED"
            or any(r[k] is not True for k in ("source_entry_claim_created",
                   "root_original_binding_exists", "root_original_binding_validated",
                   "local_exclusive_intent_created", "compile_preserved_before_checker",
                   "provider_source_objects_unchanged"))
            or r["source_entry_claim_created_by_runner"] is not False
            or type(r["accepted_provider_compiles"]) is not int or r["accepted_provider_compiles"] != 0
            or type(r["accepted_provider_replays"]) is not int or r["accepted_provider_replays"] != 0
            or r["expected_public_theorem_audits"] != 2 or r["expected_imported_axiom_reports"] != 2
            or r["expected_existing_api_type_checks"] != []
            or len(r["object_versions"]) != 1 or r["object_versions"][0]["stage"] != "compile"
            or r["object_versions"][0]["identity"] != p["object"]):
        raise RuntimeError("Original Words source and unchanged emitted object qualification differs")
    checked(r["exact_source_utf8"].encode(), p["source"], "Exact original Words source")
    if re.findall(r"^import\s+(\S+)\s*$", r["exact_source_utf8"], re.M) != p["imports"]:
        raise RuntimeError("Original Words literal imports differ")
    if len(catalog["sources"]) != 6 or len(summary["targets"]) != 6:
        raise RuntimeError("Original Words six-source container differs")
    target, row = catalog["sources"][2], summary["targets"][2]
    for key, wanted in (("module", p["module"]), ("source_identity", p["source"]),
                        ("imports", p["imports"]), ("full_source_utf8", r["exact_source_utf8"]),
                        ("exact_ordered_audit_names", p["ordered_audits"]),
                        ("proof_claim", r["proof_claim"]), ("verification_scope", r["verification_scope"])):
        if target[key] != wanted:
            raise RuntimeError("Original Words complete source-catalog binding differs")
    if (original["status"] != "ROOT_FROZEN_FOR_ONE_EXECUTION"
            or original["provider_catalog"] != WORDS_EVIDENCE_PINS["original_provider_catalog"]
            or original["source_catalog"] != r["source_catalog"]
            or original["controller_identity"] != r["original_entry"]["binding"]["controller"]
            or original["limits"] != PINNED_LIMITS
            or original["runtime"] != PINNED_RUNTIME or original["checker"] != PINNED_CHECKER
            or row["source"] != p["source"] or row["module"] != p["module"]
            or row["status"] != PASS or row["verification_status"] != PASS
            or type(row["invocations"]) is not int or row["invocations"] != 1
            or row["original_entry"] != r["original_entry"]
            or summary["run_id"] != str(p["original_run"]) or summary["head"] != p["original_head"]):
        raise RuntimeError("Original Words frozen selection or actual terminal row differs")
    audit_src = "import " + p["module"] + "\n\n" + "\n\n".join(
        "#print axioms " + name for name in p["ordered_audits"]) + "\n"
    types = r["imported_api_type_checks"]
    if (len(p["ordered_audits"]) != 2 or r["imported_audit_source_utf8"] != audit_src
            or p["imported_audit_source_utf8"] != audit_src
            or types["names"] != [] or types["passed"] is not True
            or types["command_template"] != "LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS"):
        raise RuntimeError("Original Words exact imported audit source differs")
    checked(audit_src.encode(), types["source"], "Original Words imported audit identity")
    if set(r["stages"]) != {"compile", "official_checker", "imported_axiom_audit"}:
        raise RuntimeError("Original Words exact three native stages differ")
    for name, stage in r["stages"].items():
        if (stage["status"] != "COLLECTED" or stage["process_created"] is not True
                or type(stage["exit_code"]) is not int or stage["exit_code"] != 0
                or stage["wall_timeout"] is not False
                or a["stages"][name] != {k: stage[k] for k in ("exit_code", "wall_timeout", "elapsed_seconds")}):
            raise RuntimeError("Original Words compile/checker/import process did not pass")
        for stream in ("stdout", "stderr"):
            checked(stage[stream].encode(), stage[stream + "_identity"], "Original Words " + stream)
    if r["stages"]["official_checker"]["stdout"] != "replaying " + p["module"] + "\n":
        raise RuntimeError("Original Words exact official module replay differs")
    for key, stage in (("inline_axiom_audit", "compile"), ("imported_axiom_audit", "imported_axiom_audit")):
        got = audit_output(r["stages"][stage], p["ordered_audits"])
        if not got["passed"] or got != r[key] or got["reports"] != a["ordered_audits"]:
            raise RuntimeError("Original Words exact two public axiom reports differ")
    rt = r["runtime_integrity_before"]
    if (rt != r["runtime_integrity_after"] or rt["status"] != "EXACT"
            or rt["standard_catalog"] != M["standard_object_catalog"]
            or rt["standard_catalog"] != COPY_RUNTIME["standard_object_catalog"]
            or rt["standard_object_count"] != 1471
            or rt["lean_sha256"] != PINNED_RUNTIME["lean_binary_sha256"]
            or rt["checker_identity"]["sha256"] != COPY_RUNTIME["checker_sha256"]):
        raise RuntimeError("Original Words copied-object runtime differs")
    entry, b = r["original_entry"], r["original_entry"]["binding"]
    if (len(b) != 31 or entry["binding_identity"] != p["original_binding_identity"]
            or entry["binding_path"] != p["original_binding_path"] or entry["commit"] != p["original_binding_commit"]
            or entry["created_by_this_controller"] is not False or entry["repository_write_by_runner"] is not False
            or entry["readback_complete"] is not True or entry["local_status"] != "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
            or type(entry["source_invocations"]) is not int or entry["source_invocations"] != 0
            or b["schema"] != "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2"
            or b["status"] != "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT"
            or b["repository"] != REPO or b["branch"] != "main"
            or type(b["run_id"]) is not str or b["run_id"] != str(p["original_run"])
            or type(b["job_id"]) is not int or b["job_id"] != p["original_job"]
            or type(b["run_attempt"]) is not int or b["run_attempt"] != 1
            or b["head"] != p["original_head"] or b["module"] != p["module"] or b["source"] != p["source"]
            or b["ordered_audits"] != p["ordered_audits"] or b["manifest"] != r["input_manifest"]
            or b["source_catalog"] != r["source_catalog"]
            or b["provider_catalog"] != WORDS_EVIDENCE_PINS["original_provider_catalog"]
            or b["max_original_compiler_entries"] != 1 or b["owner_anchor"] != 8211901373
            or b["root_create_only_file_required"] is not True
            or b["fresh_dependency_policy"] != "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN"
            or summary["root_bindings"][p["source"]["git_blob"]] != entry["commit"]):
        raise RuntimeError("Original Words complete first-entry binding differs")
    imports = [v for v in providers["accepted_pairs"] + providers["compiled_proof_providers"] if v["module"] in p["imports"]]
    plans = [{"kind": "COPIED_EXACT_PROVIDER", "module": q["module"],
              "source": q["source"], "object": q["object"]} for q in imports]
    resolved = [dict(plan, resolution="EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED") for plan in plans]
    if ([q["module"] for q in imports] != p["imports"] or b["direct_project_dependency_plan"] != plans
            or entry["resolved_project_providers_before_entry"] != resolved
            or r["compile_carrier"] != a["object_carrier"]):
        raise RuntimeError("Original Words exact accepted Defs parent or compile carrier differs")

    tr, ph, mat = d["transport"], d["physical"], d["materialization"]
    carrier = r["compile_carrier"]
    if (tr["schema"] != "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1"
            or tr["status"] != "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION"
            or tr["repository"] != REPO or tr["source"] != p["source"] or tr["object"] != p["object"]
            or tr["original_full_PASS_receipt"] != WORDS_EVIDENCE_PINS["receipt"]
            or tr["Root_adoption"] != WORDS_EVIDENCE_PINS["root_adoption"]
            or type(tr["original_run"]) is not int or tr["original_run"] != p["original_run"]
            or tr["original_head"] != p["original_head"]
            or tr["current_run"] != "53231768162" or type(tr["current_attempt"]) is not int or tr["current_attempt"] != 1
            or tr["current_head"] != "2a8c6009f31cc2c1367f454710cfc9f10eb6d5fe"
            or tr["controller"]["git_blob"] != "fe01ca20eca5e9dadddba8019f9ec80423de5e31"
            or tr["manifest"]["git_blob"] != "293dbf8a5b83764e3a0b99e234772afc061ccd32"
            or tr["artifact_id"] != carrier["artifact_id"] or tr["artifact_name"] != carrier["artifact_name"]
            or tr["outer_archive"] != carrier["outer_archive"] or tr["package"] != carrier["package"]
            or tr["package_member"] != carrier["package_member"]
            or tr["extracted_member"] != "object/" + p["module"].replace(".", "/") + ".olean"
            or tr["chunk_bytes"] != 16384 or tr["chunk_count"] != 99
            or any(tr[k] != 0 for k in ("compiler_invocations", "checker_invocations", "provider_rebuilds",
                   "source_entries", "repository_mutations", "request_retries", "original_job_log_endpoint_reads",
                   "archive_extractions_to_filesystem", "non_object_tar_file_contents_read"))
            or tr["signed_redirect_authorization_forwarded"] is not False):
        raise RuntimeError("Words exact original object transport differs")
    requests = tr["requests"]
    if (len(requests) != 4 or [q["method"] for q in requests] != ["GET"] * 4
            or [q["status"] for q in requests] != [200, 200, 302, 200]
            or [q["label"] for q in requests] != [
                "activation_commit", "artifact_metadata", "artifact_zip", "signed_artifact_zip"]
            or [q["authorization_attached"] for q in requests] != [True, True, True, False]
            or requests[-1]["bytes"] != carrier["outer_archive"]["bytes"]
            or tr["limits"] != {"address_space_bytes": 536870912, "chunk_bytes": 16384, "cpu_seconds": 60,
                "http_requests": 4, "http_seconds": 20, "maximum_chunks": 99, "members": 16,
                "metadata_bytes": 1048576, "signed_redirects": 1, "tar_bytes": 4194304, "wall_seconds": 180}):
        raise RuntimeError("Words one-download transport limits or request trace differs")
    metadata = tr["artifact_metadata"]
    if (metadata["id"] != carrier["artifact_id"] or metadata["name"] != carrier["artifact_name"]
            or metadata["size_in_bytes"] != carrier["outer_archive"]["bytes"]
            or metadata["digest"] != "sha256:" + carrier["outer_archive"]["sha256"]
            or metadata["workflow_run"]["id"] != p["original_run"]
            or metadata["workflow_run"]["head_sha"] != p["original_head"]
            or metadata["expired"] is not False
            or tr["tar_members"] != [
                {"bytes": 15286, "name": "source/P196/OriginalCountObserver/StageThirtyThreeWords.lean"},
                {"bytes": 35050, "name": "compile_receipt.json"},
                {"bytes": 192, "name": "compile.stdout.txt"},
                {"bytes": 0, "name": "compile.stderr.txt"},
                {"bytes": 1621440, "name": "object/P196/OriginalCountObserver/StageThirtyThreeWords.olean"}]):
        raise RuntimeError("Words original artifact metadata or exact member allowlist differs")
    if (ph["schema"] != "P196_EXACT_ACCEPTED_OBJECT_PHYSICAL_READBACK_V1"
            or ph["status"] != "EXACT_FULL_BYTES_PASS" or ph["repository"] != REPO or ph["module"] != p["module"]
            or ph["source"] != p["source"] or ph["accepted_object"] != p["object"] or ph["payload"] != p["object"]
            or ph["carrier_kind"] != "RAW_GIT" or ph["encoding"] != "base64"
            or ph["full_base64_equal"] is not True or ph["full_decoded_payload_identity_checked"] is not True
            or ph["original_acceptance"] != WORDS_EVIDENCE_PINS["root_adoption"]
            or ph["original_compile_receipt"] != WORDS_EVIDENCE_PINS["receipt"]
            or ph["transport_receipt"] != WORDS_EVIDENCE_PINS["transport"] or ph["descriptor"] is not None
            or ph["proof_replays"] != 0 or p["transport"] != {"kind": "RAW_GIT", "payload": p["object"]}
            or p["exact_transport_receipt"] != WORDS_EVIDENCE_PINS["transport"]
            or p["full_binary_readback"] != WORDS_EVIDENCE_PINS["physical"]
            or p["raw_object_publication"] != {"commit": ph["commit"], "path": ph["path"]}
            or ph["commit"] != "7934083926efbd610c3e497ccb89d9640ef342a2"
            or ph["path"] != "research/checkpoints/original196-stage33-words544a-object-once-transport01/object/P196/OriginalCountObserver/StageThirtyThreeWords.olean"):
        raise RuntimeError("Words full physical object readback differs")
    if (mat["schema"] != "P196_ROOT361_WORDS544A_ACCEPTED_OBJECT_MATERIALIZATION_V1"
            or mat["status"] != "PHYSICAL_ORIGINAL_OBJECT_AVAILABLE" or mat["module"] != p["module"]
            or mat["source"] != p["source"] or mat["object"] != p["object"]
            or mat["original_adoption"] != WORDS_EVIDENCE_PINS["root_adoption"]
            or mat["original_receipt"] != WORDS_EVIDENCE_PINS["receipt"]
            or mat["transport_receipt"] != WORDS_EVIDENCE_PINS["transport"]
            or mat["physical_receipt"] != WORDS_EVIDENCE_PINS["physical"]
            or mat["payload_commit"] != ph["commit"] or mat["payload_path"] != ph["path"]
            or mat["transport_run"] != 53231768162 or mat["transport_job"] != 164846273570
            or mat["transport_head"] != tr["current_head"] or p["materialization"] != WORDS_EVIDENCE_PINS["materialization"]
            or any(mat[k] != 0 for k in ("original_proof_replays", "new_theorems", "source_entries",
                                        "original_proof_log_endpoint_recalls"))
            or mat["transport_log_recovery"]["response_lost"] is not True
            or mat["transport_log_recovery"]["recovery_reads"] != 1
            or mat["transport_log_recovery"]["raw_log_route"]["git_blob"] != "68dd2d93b0de27822a47e4baabc9339f54eff1ee"):
        raise RuntimeError("Words actual materialization or preserved one-response-loss recovery differs")
    WORDS_COPY_VALIDATED = True
    return d


