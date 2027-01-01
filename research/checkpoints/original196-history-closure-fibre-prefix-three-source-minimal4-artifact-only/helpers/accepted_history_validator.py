def validate_history_original_pass():
    """Validate fixed accepted 9a evidence only; perform no I/O or proof execution."""
    global HISTORY_COPY_VALIDATED
    HISTORY_COPY_VALIDATED = False
    if MOD11_COPY_VALIDATED is not True:
        raise RuntimeError("Accepted history requires the already-validated exact mod11 copy")
    p = HISTORY_PROVIDER_SPEC
    pins = HISTORY_EVIDENCE_PINS
    expected_pins = {
        "native_receipt": {
            "bytes": 77150,
            "sha256": "304f7af15b009b3b5c89d555a8d58796f4c4b46c2098c128fa4c29941666b063",
            "git_blob": "e54c8bae590c1fc51a758b833af62016b989a28c"
        },
        "Root_adoption": {
            "bytes": 20553,
            "sha256": "765fe5dccd9a16ba310b0de232d71005c6f6f67b1d1d2651cee2633c310ccf96",
            "git_blob": "d8c7d330a1d0df08f1d9ff63a17e85133ebe15d9"
        },
        "transport_receipt": {
            "bytes": 4784,
            "sha256": "a568c55e11e1a6f1a235fa5c0b1e8fb10ff0a0adaddc1563c9d3b12fe7979c46",
            "git_blob": "6ce9cc4122f50634c125345ef5e89ce256dd5979"
        },
        "transport_reconstruction": {
            "bytes": 2299,
            "sha256": "ccc497cfde4daa809388364b710de7213ee2fb11c51d7c3f5d929b423ccdd2e2",
            "git_blob": "381d69ca92a65b09cbc65baf28b03e628b7718c8"
        },
        "physical_readback": {
            "bytes": 1630,
            "sha256": "65b675e91c3bd123e2e09252696734a8417ae822a0a1a09094fc3b38354a0c7d",
            "git_blob": "c651ca507d3bbdf3b4f7e298322b3ac22ef7818d"
        }
    }
    expected_source = {"bytes":3436,"sha256":"a38bcdd0d3a698514396577f00cfc10c3276a62fe070e681ac1148ca42536af2","git_blob":"9a24550d2de2a7721d012966a395d3d244a88d6b"}
    expected_object = {"bytes":121080,"sha256":"67cdbb190bb8283c5b455a4a121b1d54abc6e601a50dbbea1cd81aaefec58228","git_blob":"45136df57102fed7aa13504d2e114cbf6627c5a8"}
    module = "P196.Original196ModElevenHistoryDomain"
    if (set(p) != {"module", "source", "object", "imports", "transport", "qualification"}
            or p["module"] != module or p["source"] != expected_source
            or p["object"] != expected_object
            or p["imports"] != ["P196.Original196FirstCountFourModEleven"]
            or MOD11_PROVIDER_SPEC["module"] != p["imports"][0]
            or pins != expected_pins
            or PROVIDERS["accepted_history_evidence_pins"] != pins
            or PROVIDERS["compiled_proof_providers"] != [MOD11_PROVIDER_SPEC, p]
            or p["transport"] != {"kind": "RAW_GIT", "payload": p["object"]}):
        raise RuntimeError("Accepted history is not the exact additional copied provider")
    q = p["qualification"]
    if q != {
            "kind": "ORIGINAL_FULL_PASS_EXACT_COPY",
            "original_receipt": pins["native_receipt"],
            "Root_adoption": pins["Root_adoption"],
            "transport_receipt": pins["transport_receipt"],
            "transport_reconstruction": pins["transport_reconstruction"],
            "physical_readback": pins["physical_readback"],
            "original_source_invocations": 1, "raw_object_available": True,
            "compiler_invocations_in_current_context": 0,
            "checker_replays_in_current_context": 0}:
        raise RuntimeError("Accepted history qualification differs")
    evidence = PROVIDERS["accepted_history_evidence"]
    if set(evidence) != set(pins):
        raise RuntimeError("Accepted history requires exactly five complete evidence texts")
    decoded = {}
    for name, pin in pins.items():
        entry = evidence[name]
        if (set(entry) != {"identity", "full_text"} or entry["identity"] != pin
                or not isinstance(entry["full_text"], str)):
            raise RuntimeError("Accepted history evidence schema or identity differs")
        raw = entry["full_text"].encode("utf-8")
        checked(raw, pin, "Accepted history " + name)
        decoded[name] = json.loads(raw)
    r, a = decoded["native_receipt"], decoded["Root_adoption"]
    audits = [
        "Agent107.FoldedTransducer.ModElevenHistoryDomain.canonical_after_six",
        "Agent107.FoldedTransducer.ModElevenHistoryDomain.literal_after_six",
        "Agent107.FoldedTransducer.ModElevenHistoryDomain.startup_checked",
        "Agent107.FoldedTransducer.ModElevenHistoryDomain.literal_all_times",
    ]
    imported = "import " + module + "\n\n" + "\n\n".join("#print axioms " + n for n in audits) + "\n"
    passed = "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"
    if (r["module"] != module or r["source"] != p["source"]
            or r["source_after"] != p["source"] or r["object"] != p["object"]
            or r["imports"] != p["imports"]
            or type(r["invocations"]) is not int or r["invocations"] != 1
            or r["status"] != passed or r["verification_status"] != passed
            or r["transport_status"] != "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED"
            or r["verification_scope"] != "PUBLIC_THEOREM_AUDITS"
            or r["proof_claim"] != "EXACT_ORDERED_AUDITED_THEOREMS_ONLY"
            or r["expected_public_theorem_audits"] != 4
            or r["expected_imported_axiom_reports"] != 4
            or r["expected_existing_api_type_checks"] != []
            or r["imported_audit_source_utf8"] != imported
            or r["accepted_provider_compiles"] != 0 or r["accepted_provider_replays"] != 0
            or any(r[k] is not True for k in (
                "source_entry_claim_created", "root_original_binding_exists",
                "root_current_binding_exists", "root_original_binding_validated",
                "compile_preserved_before_checker", "provider_source_objects_unchanged"))):
        raise RuntimeError("Original history three-gate qualification differs")
    checked(r["exact_source_utf8"].encode("utf-8"), p["source"], "Original history full source")
    if (r["entry_kind"] != "UNCHANGED_ORIGINAL_ZERO_ENTRY_FIRST_CONTINUATION"
            or r["original_run_id"] != "53149039245"
            or r["original_run_source_native_entries"] != 0
            or r["maximum_total_selected_source_native_entries"] != 1
            or r["recursive_continuation"] is not False
            or r["source_entry_claim_created_by_runner"] is not False
            or r["source_entry_claim_creation_authority"] !=
                "ROOT_CONTINUATION_CREATE_FILE_RESPONSE_PRESERVING_ORIGINAL_ZERO_ENTRY_AUTHORITY"
            or r["original_entry"]["source_invocations"] != 0
            or r["original_entry"]["repository_write_by_runner"] is not False):
        raise RuntimeError("Original history zero-entry continuation provenance differs")
    if (len(r["object_versions"]) != 1
            or r["object_versions"][0]["stage"] != "compile"
            or r["object_versions"][0]["identity"] != p["object"]
            or set(r["stages"]) != {"compile", "official_checker", "imported_axiom_audit"}):
        raise RuntimeError("Original history exact object or stage set differs")
    for stage in r["stages"].values():
        if (stage["status"] != "COLLECTED" or stage["process_created"] is not True
                or type(stage["exit_code"]) is not int or stage["exit_code"] != 0
                or stage["wall_timeout"] is not False):
            raise RuntimeError("Original history stage did not pass")
        for stream in ("stdout", "stderr"):
            checked(stage[stream].encode("utf-8"), stage[stream + "_identity"],
                    "Original history " + stream)
    if (r["stages"]["official_checker"]["stdout"] != "replaying " + module + "\n"
            or r["stages"]["official_checker"]["argv"][-2:] != ["-v", module]):
        raise RuntimeError("Original history same-module checker differs")
    for key, stage in (("inline_axiom_audit", "compile"),
                       ("imported_axiom_audit", "imported_axiom_audit")):
        audit = audit_output(r["stages"][stage], audits)
        if audit["passed"] is not True or audit != r[key]:
            raise RuntimeError("Original history exact ordered audits differ")
    types = r["imported_api_type_checks"]
    if (types["names"] != [] or types["passed"] is not True
            or types["command_template"] != "LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS"):
        raise RuntimeError("Original history imported audit driver qualification differs")
    checked(imported.encode("utf-8"), types["source"], "Original history imported audit driver")
    runtime = r["runtime_integrity_before"]
    if (runtime != r["runtime_integrity_after"] or runtime["status"] != "EXACT"
            or runtime["standard_catalog"] != M["standard_object_catalog"]
            or runtime["standard_catalog"] != COPY_RUNTIME["standard_object_catalog"]
            or runtime["standard_object_count"] != 1471
            or runtime["lean_sha256"] != PINNED_RUNTIME["lean_binary_sha256"]
            or runtime["lean_sha256"] != COPY_RUNTIME["compiler_sha256"]
            or runtime["checker_identity"]["sha256"] != COPY_RUNTIME["checker_sha256"]):
        raise RuntimeError("Original history runtime compatibility differs")
    hits = [v for v in a["results"] if v["module"] == module]
    if (a["schema"] != "ROOT_ORIGINAL196_HISTORY_DOMAIN_CLOSURE_NATIVE_ADOPTION_V1"
            or a["status"] != "ONE_ORIGINAL_SOURCE_FULL_PASS_ONE_SOURCE_REJECTED"
            or a["run_id"] != "53176243701" or a["job_id"] != 164669413701
            or a["run_attempt"] != 1 or a["head"] != "0bc8c479a7bc681b369ef940bf08f0fe892bf572"
            or len(hits) != 1 or hits[0]["source"] != p["source"]
            or hits[0]["object"] != p["object"] or hits[0]["receipt"] != pins["native_receipt"]
            or hits[0]["status"] != passed or hits[0]["ordered_audits"] != audits
            or hits[0]["inline_axioms"] != r["inline_axiom_audit"]["reports"]
            or hits[0]["imported_axioms"] != r["imported_axiom_audit"]["reports"]
            or hits[0]["compile_carrier"] != r["compile_carrier"]
            or hits[0]["object_raw_Git_available"] is not False
            or a["accepted_rebuilds"] != 0 or a["accepted_replays"] != 0):
        raise RuntimeError("Root original history adoption differs")
    tr = decoded["transport_receipt"]
    carrier = r["compile_carrier"]
    if (tr["schema"] != "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1"
            or tr["status"] != "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION"
            or tr["repository"] != "taco-jpg/p196-algorithm"
            or tr["source"] != p["source"] or tr["object"] != p["object"]
            or tr["original_full_PASS_receipt"] != pins["native_receipt"]
            or tr["Root_adoption"] != pins["Root_adoption"]
            or type(tr["original_run"]) is not int or tr["original_run"] != 53176243701
            or tr["original_head"] != a["head"]
            or tr["current_run"] != "53179283128" or tr["current_attempt"] != 1
            or tr["current_head"] != "0730756d114094f75f7df32edfddec3093a57e13"
            or tr["artifact_id"] != 18416622122 or tr["artifact_id"] != carrier["artifact_id"]
            or tr["artifact_name"] != carrier["artifact_name"]
            or tr["outer_archive"] != carrier["outer_archive"]
            or tr["package"] != carrier["package"] or tr["package_member"] != carrier["package_member"]
            or tr["extracted_member"] != "object/" + module.replace(".", "/") + ".olean"
            or tr["chunk_count"] != 8 or tr["chunk_bytes"] != 16384
            or any(tr[k] != 0 for k in (
                "compiler_invocations", "checker_invocations", "source_entries", "provider_rebuilds",
                "original_job_log_endpoint_reads", "repository_mutations",
                "archive_extractions_to_filesystem", "non_object_tar_file_contents_read", "request_retries"))
            or tr["signed_redirect_authorization_forwarded"] is not False):
        raise RuntimeError("Exact successful history transport custody differs")
    requests = tr["requests"]
    if (len(requests) != 4
            or [x["label"] for x in requests] != [
                "activation_commit", "artifact_metadata", "artifact_zip", "signed_artifact_zip"]
            or [x["status"] for x in requests] != [200, 200, 302, 200]
            or any(x["method"] != "GET" for x in requests)
            or any(x["authorization_attached"] is not True for x in requests[:3])
            or requests[3]["authorization_attached"] is not False
            or requests[3]["bytes"] != carrier["outer_archive"]["bytes"]):
        raise RuntimeError("History transport exact request and authorization custody differs")
    meta = tr["artifact_metadata"]
    if (meta["id"] != tr["artifact_id"] or meta["name"] != tr["artifact_name"]
            or meta["size_in_bytes"] != carrier["outer_archive"]["bytes"]
            or meta["digest"] != "sha256:" + carrier["outer_archive"]["sha256"]
            or meta["workflow_run"]["id"] != tr["original_run"]
            or meta["workflow_run"]["head_sha"] != a["head"]):
        raise RuntimeError("History original archive identity differs")
    rc = decoded["transport_reconstruction"]
    if (rc["schema"] != "ROOT_EXACT_HISTORY_DOMAIN_OBJECT_RECONSTRUCTION_V1"
            or type(rc["run_id"]) is not int or rc["run_id"] != 53179283128
            or rc["job_id"] != 164679035105 or rc["head"] != tr["current_head"]
            or rc["receipt"] != pins["transport_receipt"] or rc["object"] != p["object"]
            or rc["frame_count"] != 11 or rc["original_job_log_endpoint_reads"] != 1
            or rc["original_proof_job_log_endpoint_reads"] != 0
            or rc["all_chunk_and_whole_identities_exact"] is not True
            or rc["accepted_original_source"] != p["source"]["git_blob"]
            or rc["compiler_invocations"] != 0 or rc["checker_invocations"] != 0
            or len(rc["chunks"]) != tr["chunk_count"]):
        raise RuntimeError("History exact new-transport reconstruction differs")
    offset = 0
    for i, chunk in enumerate(rc["chunks"], 1):
        size = min(tr["chunk_bytes"], p["object"]["bytes"] - offset)
        if (chunk["index"] != i or chunk["offset"] != offset or chunk["bytes"] != size
                or size <= 0 or len(chunk["sha256"]) != 64):
            raise RuntimeError("History transport chunk coverage differs")
        offset += size
    if offset != p["object"]["bytes"]:
        raise RuntimeError("History reconstructed object length differs")
    rb = decoded["physical_readback"]
    if (rb["schema"] != "ROOT_EXACT_BINARY_GIT_READBACK_V1"
            or rb["status"] != "FULL_EXACT_ORIGINAL_OBJECT_AVAILABLE"
            or rb["repository"] != "taco-jpg/p196-algorithm"
            or rb["commit"] != "2ba5c6451c1a6ff90c41d4882716276b82fc297b"
            or rb["path"] != "research/checkpoints/original196-history-domain-object-once-transport01/object/P196/Original196ModElevenHistoryDomain.olean"
            or rb["encoding"] != "base64" or rb["object"] != p["object"]
            or rb["decoded_bytes"] != p["object"]["bytes"] or rb["full_exact"] is not True
            or rb["transport_receipt"] != pins["transport_receipt"]
            or rb["reconstruction"] != pins["transport_reconstruction"]
            or rb["original_source"] != p["source"]
            or rb["original_native_receipt"] != pins["native_receipt"]
            or rb["original_Root_adoption"] != pins["Root_adoption"]
            or rb["accepted_proof_rebuilds"] != 0 or rb["original_proof_job_log_endpoint_reads"] != 0):
        raise RuntimeError("History full binary readback qualification differs")
    origin = {
        "kind": "EXACT_ORIGINAL_HISTORY_DOMAIN_FULL_PASS_COPY",
        "module": module, "source": p["source"], "object": p["object"],
        "imports": p["imports"], "original_evidence": dict(pins),
        "original_native_run": a["run_id"], "original_native_head": a["head"],
        "original_native_invocations": 1, "original_separate_official_checker": True,
        "original_entry_kind": r["entry_kind"], "original_pre_entry_source_invocations": 0,
        "original_earliest_run_id": r["original_run_id"],
        "original_earliest_run_source_invocations": 0,
        "historical_adoption_raw_object_available": False, "current_raw_object_available": True,
        "current_source_compiler_invocations": 0, "current_checker_invocations": 0,
        "new_transport_log_reads": 1, "original_proof_log_reads_during_transport": 0,
        "retained_transport": p["transport"], "no_compile": True, "no_replay": True,
    }
    HISTORY_COPY_VALIDATED = True
    return origin
