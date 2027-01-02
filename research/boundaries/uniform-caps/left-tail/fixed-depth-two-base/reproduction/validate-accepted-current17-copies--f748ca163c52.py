def validate_accepted_current17_copies(available):
    if (PROVIDERS["compiled_proof_providers"] != COMPILED_PROVIDER_SPECS
            or PROVIDERS["accepted_current17_evidence_pins"] != CURRENT17_EVIDENCE_PINS
            or set(available) != {p["module"] for p in PROVIDER_SPECS + WEIGHTED_PROVIDER_SPECS + [FACTOR_PROVIDER] + COLLISION_COPIED_PROVIDERS}):
        raise RuntimeError("Current17 accepted-copy input boundary differs")
    bank = PROVIDERS["accepted_current17_original_and_transport_evidence"]
    if set(bank) != set(CURRENT17_EVIDENCE_PINS):
        raise RuntimeError("Current17 evidence keys differ")
    decoded = {}
    for key, pin in CURRENT17_EVIDENCE_PINS.items():
        entry = bank[key]
        if set(entry) != {"identity", "full_text"} or entry["identity"] != pin or not isinstance(entry["full_text"], str):
            raise RuntimeError("Current17 full-text evidence wrapper differs: " + key)
        checked(entry["full_text"].encode(), pin, "Current17 original evidence " + key)
        decoded[key] = json.loads(entry["full_text"])
    adoption = decoded["root_adoption"]
    materialization = decoded["materialization"]
    if (adoption["schema"] != "P196_ROOT361_CURRENT17_TERMINAL_ADOPTION_V1"
            or adoption["status"] != "THREE_FULL_PASS_ADOPTED_ONE_COMPILE_TIMEOUT_RETAINED"
            or adoption["repository"] != REPO or adoption["branch"] != BRANCH
            or adoption["run_id"] != 53201141309 or adoption["job_id"] != 164748337072
            or adoption["run_attempt"] != 1 or adoption["head"] != "01e404d03941df37e7bced42de7004e15fc095a2"
            or adoption["manifest"] != CURRENT17_NATIVE_EXPECTATIONS[0]["input_manifest"]
            or adoption["source_catalog"] != CURRENT17_NATIVE_EXPECTATIONS[0]["source_catalog"]
            or adoption["provider_catalog"] != CURRENT17_BASE_PROVIDER_IDENTITY
            or len(adoption["adopted"]) != 3 or len(adoption["rejected"]) != 1
            or adoption["unentered"] != [] or adoption["inline_public_audits"] != 16
            or adoption["imported_public_audits"] != 16 or adoption["accepted_provider_compiles"] != 0
            or adoption["accepted_provider_replays"] != 0 or adoption["native_source_invocations"] != 4
            or adoption["no_full_collision_theorem_admitted"] is not True):
        raise RuntimeError("Current17 original partial adoption differs")
    if (materialization["schema"] != "P196_CURRENT17_THREE_ACCEPTED_OBJECT_MATERIALIZATION_V1"
            or materialization["status"] != "ALL_THREE_PHYSICAL_CARRIERS_VERIFIED"
            or materialization["original_mathematical_adoption"] != CURRENT17_EVIDENCE_PINS["root_adoption"]["git_blob"]
            or materialization["payload_commit"] != "9467d3918ac88b95debd7e5b9c8a1e8907beea09"
            or len(materialization["rows"]) != 3 or materialization["accepted_source_recompilations"] != 0
            or materialization["new_mathematical_theorems"] != 0
            or materialization["original_proof_endpoint_reads"] != 0 or materialization["source_entries"] != 0):
        raise RuntimeError("Current17 transport materialization differs")
    if (CURRENT17_EXPECTED_RUNTIME["lean_sha256"] != PINNED_RUNTIME["lean_binary_sha256"]
            or CURRENT17_EXPECTED_RUNTIME["standard_catalog"] != M["standard_object_catalog"]
            or CURRENT17_EXPECTED_RUNTIME["checker_identity"]["sha256"] != COPY_RUNTIME["checker_sha256"]):
        raise RuntimeError("Current17 copied proof runtime is incompatible")
    local_available = set(available)
    for index, (provider, expected) in enumerate(zip(CURRENT17_COPIED_PROVIDERS, CURRENT17_NATIVE_EXPECTATIONS), 1):
        key = provider["evidence_key"]
        receipt = decoded[key + "_native"]
        transport = decoded[key + "_transport"]
        physical = decoded[key + "_physical"]
        row = materialization["rows"][index - 1]
        adopted = adoption["adopted"][index - 1]
        if (provider["module"] in local_available or any(i not in local_available for i in provider["imports"])
                or provider["no_compile"] is not True or provider["no_replay"] is not True
                or provider["original_invocations"] != 1
                or provider["qualified_receipt"] != CURRENT17_EVIDENCE_PINS[key + "_native"]
                or provider["original_receipt"] != CURRENT17_EVIDENCE_PINS[key + "_native"]
                or provider["root_adoption"] != CURRENT17_EVIDENCE_PINS["root_adoption"]):
            raise RuntimeError("Current17 copied module order or qualification differs")
        if (receipt["schema"] != expected["receipt_schema"]
                or receipt["module"] != provider["module"] or receipt["source"] != provider["source"]
                or receipt["source_after"] != provider["source"] or receipt["object"] != provider["object"]
                or receipt["imports"] != provider["imports"] or receipt["invocations"] != 1
                or receipt["status"] != PASS or receipt["verification_status"] != PASS
                or receipt["entry_kind"] != provider["original_entry_kind"] or receipt["entry_kind"] != expected["entry_kind"]
                or receipt["source_commit"] != expected["source_commit"]
                or receipt["source_catalog"] != expected["source_catalog"]
                or receipt["source_catalog_index"] != expected["source_catalog_index"]
                or receipt["input_manifest"] != expected["input_manifest"]
                or receipt["original_catalog_sequence"] != expected["original_catalog_sequence"]
                or receipt["accepted_provider_compiles"] != 0 or receipt["accepted_provider_replays"] != 0
                or receipt["source_entry_claim_created_by_runner"] is not False
                or receipt["root_original_binding_validated"] is not True
                or receipt["provider_source_objects_unchanged"] is not True
                or receipt["compile_preserved_before_checker"] is not True
                or receipt["runtime_integrity_before"] != CURRENT17_EXPECTED_RUNTIME
                or receipt["runtime_integrity_after"] != CURRENT17_EXPECTED_RUNTIME):
            raise RuntimeError("Current17 original native acceptance differs")
        checked(receipt["exact_source_utf8"].encode(), provider["source"], provider["module"] + " original accepted source")
        if re.findall(r"^import\s+(\S+)\s*$", receipt["exact_source_utf8"], re.M) != provider["imports"]:
            raise RuntimeError("Current17 literal accepted imports differ")
        names = provider["ordered_audits"]
        if (receipt["expected_public_theorem_audits"] != len(names)
                or receipt["expected_imported_axiom_reports"] != len(names)
                or receipt["expected_existing_api_type_checks"] != []
                or receipt["canonical_new_mathematics_credit"] != 0
                or receipt["imported_audit_source_utf8"] != provider["imported_audit_source_utf8"]
                or receipt["inline_axiom_audit"]["expected"] != names
                or receipt["imported_axiom_audit"]["expected"] != names
                or receipt["imported_api_type_checks"]["names"] != []
                or receipt["imported_api_type_checks"]["passed"] is not True):
            raise RuntimeError("Current17 exact original public audits differ")
        checked(receipt["imported_audit_source_utf8"].encode(), receipt["imported_api_type_checks"]["source"], "Current17 imported audit text")
        if set(receipt["stages"]) != {"compile", "official_checker", "imported_axiom_audit"}:
            raise RuntimeError("Current17 original three-process set differs")
        for stage_name in ("compile", "official_checker", "imported_axiom_audit"):
            stage = receipt["stages"][stage_name]
            if (stage["status"] != "COLLECTED" or stage["process_created"] is not True
                    or stage["exit_code"] != 0 or stage["wall_timeout"] is not False
                    or stage["argv"] != expected["stage_argv"][stage_name]):
                raise RuntimeError("Current17 original process did not actually pass")
            checked(stage["stdout"].encode(), stage["stdout_identity"], "Current17 original stdout")
            checked(stage["stderr"].encode(), stage["stderr_identity"], "Current17 original stderr")
        for stage_name, audit_name in (("compile", "inline_axiom_audit"), ("imported_axiom_audit", "imported_axiom_audit")):
            audited = audit_output(receipt["stages"][stage_name], names)
            if not audited["passed"] or audited != receipt[audit_name]:
                raise RuntimeError("Current17 original exact ordered axiom audit differs")
        versions = receipt["object_versions"]
        if len(versions) != 1 or versions[0]["stage"] != "compile" or versions[0]["identity"] != provider["object"]:
            raise RuntimeError("Current17 same original object version differs")
        entry = receipt["original_entry"]
        if (entry["commit"] != expected["original_entry_commit"]
                or entry["binding_path"] != expected["original_entry_path"]
                or entry["binding_identity"] != expected["original_entry_identity"]
                or entry["binding"]["schema"] != expected["original_entry_schema"]
                or entry["binding"]["source"] != provider["source"]
                or entry["binding"]["ordered_audits"] != names
                or entry["readback_complete"] is not True or entry["created_by_this_controller"] is not False
                or entry["repository_write_by_runner"] is not False
                or entry["once_only_claim_remains_held_on_any_failure"] is not True
                or entry.get("original_run_authority") != expected["original_run_authority"]):
            raise RuntimeError("Current17 original fresh/continuation authority differs")
        if (adopted["target"] != index or adopted["module"] != provider["module"]
                or adopted["source"] != provider["source"] or adopted["object"] != provider["object"]
                or adopted["imports"] != provider["imports"] or adopted["audits"] != names
                or adopted["receipt"] != provider["qualified_receipt"] or adopted["status"] != PASS
                or adopted["compile_carrier"] != expected["compile_carrier"]
                or receipt["compile_carrier"] != expected["compile_carrier"]
                or adopted["final_carrier"] != expected["final_carrier"]
                or receipt["final_carrier"] != expected["final_carrier"]):
            raise RuntimeError("Current17 original adoption does not match the exact native receipt")
        carrier = provider["transport"]
        if (row["key"] != key or row["module"] != provider["module"] or row["source"] != provider["source"]
                or row["object"] != provider["object"] or row["payload"] != carrier["payload"]
                or row["transport_receipt"] != CURRENT17_EVIDENCE_PINS[key + "_transport"]
                or row["physical_receipt"] != CURRENT17_EVIDENCE_PINS[key + "_physical"]
                or row["descriptor"] != carrier.get("descriptor")
                or provider["exact_transport_receipt"] != row["transport_receipt"]
                or provider["full_binary_readback"] != row["physical_receipt"]
                or provider["raw_object_publication"] != {"commit": materialization["payload_commit"], "path": row["payload_path"], "payload": row["payload"]}):
            raise RuntimeError("Current17 exact copied carrier row differs")
        if (transport["repository"] != REPO or transport["source"] != provider["source"]
                or transport["object"] != provider["object"]
                or transport["original_full_PASS_receipt"] != provider["qualified_receipt"]
                or transport["Root_adoption"] != provider["root_adoption"]
                or str(transport["original_run"]) != provider["original_run"]
                or transport["original_head"] != provider["original_head"]
                or str(transport["current_run"]) != str(row["run"])
                or transport["current_head"] != row["head"] or transport["current_attempt"] != 1
                or transport["artifact_id"] != receipt["compile_carrier"]["artifact_id"]
                or transport["artifact_name"] != receipt["compile_carrier"]["artifact_name"]
                or transport["outer_archive"] != receipt["compile_carrier"]["outer_archive"]
                or transport["package"] != receipt["compile_carrier"]["package"]
                or transport["package_member"] != receipt["compile_carrier"]["package_member"]
                or transport["extracted_member"] != "object/" + provider["module"].replace(".", "/") + ".olean"):
            raise RuntimeError("Current17 transport is not the original accepted object")
        for zero in ("compiler_invocations", "checker_invocations", "provider_rebuilds", "source_entries",
                     "repository_mutations", "request_retries", "original_job_log_endpoint_reads",
                     "archive_extractions_to_filesystem", "non_object_tar_file_contents_read"):
            if transport[zero] != 0:
                raise RuntimeError("Current17 transport acquired proof or retry credit")
        requests = transport["requests"]
        if (len(requests) != 4 or [q["label"] for q in requests] !=
                ["activation_commit", "artifact_metadata", "artifact_zip", "signed_artifact_zip"]
                or [q["method"] for q in requests] != ["GET"] * 4
                or [q["status"] for q in requests] != [200, 200, 302, 200]
                or [q["authorization_attached"] for q in requests] != [True, True, True, False]
                or transport["signed_redirect_authorization_forwarded"] is not False
                or transport["limits"]["http_requests"] != 4 or transport["limits"]["signed_redirects"] != 1):
            raise RuntimeError("Current17 original transport HTTP boundary differs")
        if (physical["schema"] != "P196_EXACT_ACCEPTED_OBJECT_PHYSICAL_READBACK_V1"
                or physical["status"] != "EXACT_FULL_BYTES_PASS" or physical["repository"] != REPO
                or physical["module"] != provider["module"] or physical["source"] != provider["source"]
                or physical["accepted_object"] != provider["object"] or physical["payload"] != carrier["payload"]
                or physical["carrier_kind"] != carrier["kind"]
                or physical["commit"] != materialization["payload_commit"] or physical["path"] != row["payload_path"]
                or physical["encoding"] != "base64" or physical["full_base64_equal"] is not True
                or physical["full_decoded_payload_identity_checked"] is not True
                or physical["original_acceptance"] != provider["root_adoption"]
                or physical["original_compile_receipt"] != provider["qualified_receipt"]
                or physical["transport_receipt"] != provider["exact_transport_receipt"]
                or physical.get("descriptor") != carrier.get("descriptor") or physical["proof_replays"] != 0):
            raise RuntimeError("Current17 full physical carrier readback differs")
        if carrier["kind"] == "RAW_GIT":
            if (carrier["payload"] != provider["object"]
                    or transport["schema"] != "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1"
                    or transport["status"] != "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION"):
                raise RuntimeError("Current17 raw carrier qualification differs")
        elif carrier["kind"] == "BOUNDED_ZLIB_GIT":
            descriptor = decoded[key + "_descriptor"]
            if (carrier["descriptor"] != CURRENT17_EVIDENCE_PINS[key + "_descriptor"]
                    or carrier["maximum_decoded_bytes"] != provider["object"]["bytes"] + 1
                    or transport["schema"] != "P196_EXACT_ORIGINAL_OBJECT_ZLIB_TRANSPORT_RECEIPT_V1"
                    or transport["status"] != "EXACT_ORIGINAL_OBJECT_COMPRESSED_NO_PROOF_EXECUTION"
                    or transport["descriptor"] != carrier["descriptor"]
                    or transport["compressed_payload"] != carrier["payload"]
                    or transport["compressed_roundtrip_verified"] is not True
                    or transport["output_transport"]["kind"] != carrier["kind"]
                    or transport["output_transport"]["algorithm"] != "zlib"
                    or transport["output_transport"]["wbits"] != 15
                    or transport["output_transport"]["maximum_decoded_bytes"] != carrier["maximum_decoded_bytes"]
                    or descriptor["schema"] != "p196-exact-zlib-object-carrier-v1"
                    or descriptor["algorithm"] != "zlib"
                    or descriptor["byte_verification"] != "ALL_UNCOMPRESSED_OBJECT_IDENTITIES_VERIFIED"
                    or descriptor["object"] != provider["object"] or descriptor["compressed"] != carrier["payload"]
                    or descriptor["original_full_PASS_receipt"] != provider["qualified_receipt"]
                    or descriptor["Root_adoption"] != provider["root_adoption"]
                    or descriptor["original_path"] != transport["extracted_member"]):
                raise RuntimeError("Current17 bounded compressed carrier differs")
        else:
            raise RuntimeError("Unreviewed current17 copied carrier")
        local_available.add(provider["module"])
    old = decoded["timeout_receipt"]
    failed = old["stages"]["compile"]
    rejection = adoption["rejected"][0]
    if (old["source"] != TARGET_SPECS[0]["predecessor"]["source"]
            or old["source"]["git_blob"] not in EXCLUDED_PRIOR_SOURCES
            or old["source"]["git_blob"] in TARGET_SOURCES
            or old["status"] != "COMPILE_OR_INLINE_AUDIT_REJECTED" or old["invocations"] != 1
            or set(old["stages"]) != {"compile"} or failed["status"] != "COLLECTED"
            or failed["process_created"] is not True or failed["wall_timeout"] is not True
            or failed["exit_code"] != -9 or failed["elapsed_seconds"] != 1200.0291354600001
            or failed["stdout"] != "" or failed["stderr"] != "" or old.get("object") is not None
            or old.get("object_versions", []) != []
            or rejection["receipt"] != CURRENT17_EVIDENCE_PINS["timeout_receipt"]
            or rejection["object_emitted"] is not False
            or old["original_entry"]["binding_path"] != TARGET_SPECS[0]["predecessor"]["consumed_current_entry_path"]
            or old["original_entry"]["binding"]["original_global_entry_path"] != TARGET_SPECS[0]["predecessor"]["original_global_entry_path"]):
        raise RuntimeError("Consumed original bb74 timeout custody differs")
    checked(old["exact_source_utf8"].encode(), old["source"], "Consumed original bb74 source")
    checked(failed["stdout"].encode(), failed["stdout_identity"], "Original empty timeout stdout")
    checked(failed["stderr"].encode(), failed["stderr_identity"], "Original empty timeout stderr")
    if len(local_available) != 20:
        raise RuntimeError("Current17 accepted-copy join is not the exact twenty-provider closure")
    return decoded

