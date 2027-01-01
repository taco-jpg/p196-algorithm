def validate_accepted_generic_originals(available):
    if (not isinstance(available, set) or available
            or PROVIDERS["schema"] != "ORIGINAL196_GENERIC_FIBRE_TWO_ORIGINAL_PASS_COPY_CATALOG_V1"
            or PROVIDERS["status"] != "EXACT_TWO_ACCEPTED_COPIES_NO_LEGACY_SUBSTITUTION"
            or PROVIDERS["compiled_proof_providers"] != GENERIC_PROVIDER_SPECS
            or len(GENERIC_PROVIDER_SPECS) != 2
            or any(PROVIDERS[k] for k in
                   ("accepted_pairs", "native_inline_providers", "donors", "authorities"))
            or PROVIDERS["count"] != 2 or PROVIDERS["required_union"] != 2):
        raise RuntimeError("The generic checker requires exactly its two accepted copied providers")
    modules = [p["module"] for p in GENERIC_PROVIDER_SPECS]
    if (len(set(modules)) != 2 or PROVIDERS["topological_order"] != modules
            or PROVIDERS["project_edges"] != [{"module": modules[1], "dependency": modules[0]}]
            or PROVIDERS["standard_roots"] != ["Std"]
            or PROVIDERS["unused_providers"] != 0
            or PROVIDERS["runtime"] != COPY_RUNTIME
            or PROVIDERS["source_bytes"] != sum(p["source"]["bytes"] for p in GENERIC_PROVIDER_SPECS)
            or PROVIDERS["object_bytes"] != sum(p["object"]["bytes"] for p in GENERIC_PROVIDER_SPECS)
            or [p["imports"] for p in GENERIC_PROVIDER_SPECS] != [["Std"], [modules[0]]]
            or [len(p["ordered_audits"]) for p in GENERIC_PROVIDER_SPECS] != [5, 9]):
        raise RuntimeError("The exact generic two-provider graph differs")
    evidence = PROVIDERS["accepted_generic_evidence"]
    if set(evidence) != set(GENERIC_EVIDENCE_PINS):
        raise RuntimeError("The generic pair needs all seven exact evidence texts")
    decoded = {}
    for name, pin in GENERIC_EVIDENCE_PINS.items():
        entry = evidence[name]
        if set(entry) != {"identity", "full_text"} or entry["identity"] != pin:
            raise RuntimeError("A generic-pair evidence identity differs")
        raw = entry["full_text"].encode()
        checked(raw, pin, "Accepted generic pair " + name)
        decoded[name] = json.loads(raw)
    a = decoded["foundationAdoption"]
    if (a["schema"] != "P196_NATIVE_THREE_ROOT_ORIGINAL_RESULT_ADOPTION_V1"
            or a["status"] != "ALL_THREE_ORIGINAL_FULL_PASS_ADOPTED"
            or a["run_attempt"] != 1 or a["accepted_provider_rebuilds"] != 0
            or a["accepted_provider_replays"] != 0
            or a["original_log_endpoint_consumed"] is not True):
        raise RuntimeError("Root original generic-pair adoption differs")
    local_available = set(available)
    receipts = []
    roles = (("inverse", "inverseReceipt", "inverseTransport", "inversePhysical"),
             ("prefix", "prefixReceipt", "prefixTransport", "prefixPhysical"))
    for i, (role, receipt_name, transport_name, physical_name) in enumerate(roles):
        p = GENERIC_PROVIDER_SPECS[i]
        if (p["module"] in local_available
                or any(dep != "Std" and dep not in local_available for dep in p["imports"])
                or p["no_compile"] is not True or p["no_replay"] is not True
                or p["status"] != "EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY"
                or p["qualified_receipt"] != GENERIC_EVIDENCE_PINS[receipt_name]
                or p["root_adoption"] != GENERIC_EVIDENCE_PINS["foundationAdoption"]):
            raise RuntimeError("The accepted generic dependency order differs")
        r = decoded[receipt_name]
        if (r["schema"] != "FFBA_ROOT361_ORIGINAL_TARGET_V1"
                or r["module"] != p["module"] or r["source"] != p["source"]
                or r["source_after"] != p["source"] or r["object"] != p["object"]
                or r["imports"] != p["imports"] or r["invocations"] != 1
                or r["status"] != PASS or r["verification_status"] != PASS
                or r["transport_status"] != "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED"
                or r["source_commit"] != p["original_head"]
                or r["source_catalog_index"] != i + 1
                or r["source_entry_claim_created"] is not True
                or r["root_original_binding_exists"] is not True
                or r["root_original_binding_validated"] is not True
                or r["compile_preserved_before_checker"] is not True
                or r["provider_source_objects_unchanged"] is not True
                or r["accepted_provider_compiles"] != 0 or r["accepted_provider_replays"] != 0
                or r["expected_public_theorem_audits"] != len(p["ordered_audits"])
                or r["expected_imported_axiom_reports"] != len(p["ordered_audits"])
                or r["expected_existing_api_type_checks"] != []
                or r["imported_audit_source_utf8"] != p["imported_audit_source_utf8"]
                or r["verification_scope"] != "PUBLIC_THEOREM_AUDITS"
                or r["proof_claim"] != "EXACT_ORDERED_AUDITED_THEOREMS_ONLY"
                or not r["object_versions"]
                or any(v["identity"] != p["object"] for v in r["object_versions"])):
            raise RuntimeError("An original generic three-gate qualification differs")
        checked(r["exact_source_utf8"].encode(), p["source"], "Original generic full source")
        if set(r["stages"]) != {"compile", "official_checker", "imported_axiom_audit"}:
            raise RuntimeError("Original generic verification stage set differs")
        for stage in r["stages"].values():
            if (stage["status"] != "COLLECTED" or stage["process_created"] is not True
                    or stage["exit_code"] != 0 or stage["wall_timeout"]):
                raise RuntimeError("An original generic stage did not pass")
            for stream in ("stdout", "stderr"):
                checked(stage[stream].encode(), stage[stream + "_identity"],
                        "Original generic " + stream)
        if "replaying " + p["module"] not in r["stages"]["official_checker"]["stdout"]:
            raise RuntimeError("Original generic checker did not report its exact module")
        for key, stage in (("inline_axiom_audit", "compile"),
                           ("imported_axiom_audit", "imported_axiom_audit")):
            audit = audit_output(r["stages"][stage], p["ordered_audits"])
            if not audit["passed"] or audit != r[key]:
                raise RuntimeError("Original generic exact ordered audits differ")
        runtime = r["runtime_integrity_before"]
        if (runtime != r["runtime_integrity_after"] or runtime["status"] != "EXACT"
                or runtime["standard_catalog"] != M["standard_object_catalog"]
                or runtime["standard_catalog"] != COPY_RUNTIME["standard_object_catalog"]
                or runtime["standard_object_count"] != 1471
                or runtime["lean_sha256"] != PINNED_RUNTIME["lean_binary_sha256"]
                or runtime["checker_identity"]["sha256"] != COPY_RUNTIME["checker_sha256"]):
            raise RuntimeError("Original generic runtime compatibility differs")
        entry, binding = r["original_entry"], r["original_entry"]["binding"]
        if (entry["readback_complete"] is not True
                or entry["source_invocations"] != 0
                or entry["created_by_this_controller"] is not False
                or entry["repository_write_by_runner"] is not False
                or entry["local_status"] != "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
                or binding["module"] != p["module"] or binding["source"] != p["source"]
                or binding["run_id"] != p["original_run"] or binding["run_attempt"] != 1
                or binding["head"] != p["original_head"]
                or binding["ordered_audits"] != p["ordered_audits"]
                or binding["max_original_compiler_entries"] != 1
                or binding["manifest"] != r["input_manifest"]
                or binding["source_catalog"] != r["source_catalog"]):
            raise RuntimeError("Original generic source-entry binding differs")
        expected_plan, expected_resolved = [], []
        if i == 1:
            parent, pr = GENERIC_PROVIDER_SPECS[0], receipts[0]
            plan = {"kind": "PLANNED_EARLIER_FRESH_TARGET", "module": parent["module"],
                    "source": parent["source"], "target_index": 2,
                    "ordered_audits": parent["ordered_audits"],
                    "verification_scope": "PUBLIC_THEOREM_AUDITS",
                    "required_status": "REQUIRE_FULL_PASS",
                    "object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"}
            resolved = dict(plan)
            resolved.update({"object": parent["object"],
                "resolution": "SAME_RUN_THREE_GATES_AND_BOTH_ORIGINAL_ARTIFACTS_REVALIDATED",
                "original_binding_commit": pr["original_entry"]["commit"],
                "final_local_receipt": parent["qualified_receipt"],
                "compile_carrier": pr["compile_carrier"], "final_carrier": pr["final_carrier"]})
            expected_plan, expected_resolved = [plan], [resolved]
            if (p["original_run"] != parent["original_run"]
                    or p["original_head"] != parent["original_head"]):
                raise RuntimeError("The original generic selected-parent run differs")
        if (binding["direct_project_dependency_plan"] != expected_plan
                or entry["resolved_project_providers_before_entry"] != expected_resolved):
            raise RuntimeError("The original same-run generic parent edge differs")
        hits = [v for v in a["results"] if v["module"] == p["module"]]
        if (str(a["run_id"]) != p["original_run"] or a["head"] != p["original_head"]
                or len(hits) != 1 or hits[0]["source"] != p["source"]
                or hits[0]["object"] != p["object"] or hits[0]["imports"] != p["imports"]
                or hits[0]["receipt"] != p["qualified_receipt"] or hits[0]["status"] != PASS
                or hits[0]["ordered_audits"] != r["inline_axiom_audit"]["reports"]
                or hits[0]["original_entry_commit"] != entry["commit"]
                or hits[0]["original_entry_binding"] != entry["binding_identity"]
                or hits[0]["compile_carrier"] != r["compile_carrier"]
                or hits[0]["final_carrier"] != r["final_carrier"]
                or a["frozen_manifest"] != r["input_manifest"]
                or a["source_catalog"] != r["source_catalog"]):
            raise RuntimeError("Root generic original source/object adoption differs")
        tr, rb, carrier = decoded[transport_name], decoded[physical_name], r["compile_carrier"]
        tp = p["transport"]
        if (tp["kind"] != "RAW_GIT" or tp["payload"] != p["object"]
                or tp["raw_object"] != p["object"]
                or tp["original_receipt"] != p["qualified_receipt"]
                or tp["transport_receipt"] != GENERIC_EVIDENCE_PINS[transport_name]
                or tp["physical_readback"] != GENERIC_EVIDENCE_PINS[physical_name]):
            raise RuntimeError("The generic raw carrier specification differs")
        if (tr["schema"] != "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1"
                or tr["status"] != "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION"
                or tr["source"] != p["source"] or tr["object"] != p["object"]
                or tr["controller"] != GENERIC_TRANSPORT_CONTROLLERS[role]
                or tr["original_full_PASS_receipt"] != p["qualified_receipt"]
                or tr["Root_adoption"] != p["root_adoption"]
                or str(tr["original_run"]) != p["original_run"]
                or tr["original_head"] != p["original_head"]
                or tr["artifact_id"] != carrier["artifact_id"]
                or tr["artifact_name"] != carrier["artifact_name"]
                or tr["outer_archive"] != carrier["outer_archive"]
                or tr["package"] != carrier["package"]
                or tr["package_member"] != carrier["package_member"]
                or tr["extracted_member"] != "object/" + p["module"].replace(".", "/") + ".olean"
                or tr["current_attempt"] != 1 or tr["chunk_bytes"] != 16384
                or tr["chunk_count"] != (p["object"]["bytes"] + 16383) // 16384
                or any(tr[k] != 0 for k in ("compiler_invocations", "checker_invocations",
                       "source_entries", "provider_rebuilds", "original_job_log_endpoint_reads",
                       "repository_mutations", "archive_extractions_to_filesystem",
                       "non_object_tar_file_contents_read", "request_retries"))
                or tr["signed_redirect_authorization_forwarded"] is not False):
            raise RuntimeError("Exact successful generic transport custody differs")
        if (not 3 <= len(tr["requests"]) <= 4
                or [x["label"] for x in tr["requests"][:3]] !=
                   ["activation_commit", "artifact_metadata", "artifact_zip"]
                or any(x["method"] != "GET" for x in tr["requests"])
                or tr["requests"][0]["status"] != 200 or tr["requests"][1]["status"] != 200
                or any(x["authorization_attached"] is not True for x in tr["requests"][:3])):
            raise RuntimeError("Generic transport request history differs")
        if len(tr["requests"]) == 4:
            final = tr["requests"][3]
            if (tr["requests"][2]["status"] not in (301, 302, 303, 307, 308)
                    or final["label"] != "signed_artifact_zip" or final["status"] != 200
                    or final["authorization_attached"] is not False):
                raise RuntimeError("Generic transport redirect custody differs")
        elif tr["requests"][2]["status"] != 200:
            raise RuntimeError("Generic transport direct download did not pass")
        if (rb["schema"] != "P196_EXACT_GIT_CARRIER_PHYSICAL_READBACK_V1"
                or rb["repository"] != "taco-jpg/p196-algorithm"
                or rb["encoding"] != "base64" or rb["all_bytes_exact"] is not True
                or rb["identity"] != p["object"] or rb["original_Pass_object"] != p["object"]
                or rb["transport_receipt"] != GENERIC_EVIDENCE_PINS[transport_name]
                or rb["accepted_original_receipt"] != p["qualified_receipt"]
                or rb["root_adoption"] != p["root_adoption"]
                or rb["ref"] != tp["publication_ref"] or rb["path"] != tp["repository_path"]
                or rb["original_native_log_endpoint_reads"] != 0
                or rb["compiler_invocations"] != 0 or rb["provider_rebuilds"] != 0):
            raise RuntimeError("Generic full binary readback qualification differs")
        receipts.append(r)
        local_available.add(p["module"])
    if available or local_available != set(modules):
        raise RuntimeError("Generic helper changed its input or omitted a provider")
    return decoded
