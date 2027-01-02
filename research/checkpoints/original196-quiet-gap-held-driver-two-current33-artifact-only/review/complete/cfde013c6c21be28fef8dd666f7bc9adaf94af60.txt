def validate_cap_physical_copy(original_evidence):
    """Qualify the exact bounded ZLIB carrier without installing any provider."""
    global CAP_COPY_VALIDATED
    CAP_COPY_VALIDATED = False
    def need(ok, label):
        if not ok:
            raise RuntimeError("Accepted complete cap physical copy: " + label)
    p, pins, plan = CAP_PROVIDER_SPEC, CAP_PHYSICAL_PINS, CAP_COPY_POLICY["physical"]
    d = {name: pinned_json(pin, "Accepted cap physical " + name)[0]
         for name, pin in pins.items()}
    t, tm, rc, ph, q, descriptor, dp = (d[k] for k in
        ("transport_receipt", "transport_manifest", "reconstruction", "physical_response",
         "qualification", "descriptor", "descriptor_physical"))
    original = original_evidence["cap_receipt"]
    carrier, old = original["compile_carrier"], CAP_COPY_POLICY["original"]
    need(original["status"] == PASS and original["object"] == p["object"]
         and original_evidence["cap_adoption"]["original_receipt"] == CAP_ORIGINAL_PINS["cap_receipt"],
         "complete original three-gate PASS before physical qualification")
    need(tm["schema"] == "P196_EXACT_ORIGINAL_OBJECT_ZLIB_TRANSPORT_MANIFEST_V1"
         and tm["status"] == "ROOT_FROZEN_FOR_ONE_TRANSPORT"
         and tm["repository"] == REPO and tm["prefix"] == plan["prefix"]
         and tm["workflow_path"] == plan["workflow_path"]
         and tm["controller"] == plan["controller"] and tm["limits"] == plan["limits"]
         and tm["distinct_root_review"] == plan["root_review"]
         and tm["source"] == p["source"] and tm["object"] == p["object"]
         and tm["original_receipt"] == CAP_ORIGINAL_PINS["cap_receipt"]
         and tm["root_adoption"] == CAP_ORIGINAL_PINS["cap_adoption"]
         and tm["no_proof_execution"] is True and tm["allowed_members"] == plan["allowed_members"]
         and tm["output_transport"] == plan["output_transport"],
         "exact frozen original-object transport authority")
    for key in ("artifact_id", "artifact_name", "outer_archive", "package", "package_member"):
        need(tm[key] == t[key] == carrier[key], "original carrier " + key)
    need(tm["original_run"] == t["original_run"] == old["run"]
         and tm["original_head"] == t["original_head"] == old["head"]
         and tm["object_member"] == t["extracted_member"] == "object/" + p["module"].replace(".", "/") + ".olean",
         "original run and sole object member")
    need(t["schema"] == "P196_EXACT_ORIGINAL_OBJECT_ZLIB_TRANSPORT_RECEIPT_V1"
         and t["status"] == "EXACT_ORIGINAL_OBJECT_COMPRESSED_NO_PROOF_EXECUTION"
         and t["repository"] == REPO and t["source"] == p["source"] and t["object"] == p["object"]
         and t["current_run"] == str(plan["run"]) and t["current_attempt"] == 1 and t["current_head"] == plan["head"]
         and t["manifest"] == pins["transport_manifest"] and t["controller"] == plan["controller"]
         and t["original_full_PASS_receipt"] == CAP_ORIGINAL_PINS["cap_receipt"]
         and t["Root_adoption"] == CAP_ORIGINAL_PINS["cap_adoption"]
         and t["limits"] == plan["limits"] and 0 <= t["elapsed_seconds"] < plan["limits"]["wall_seconds"]
         and t["output_transport"] == plan["output_transport"]
         and t["compressed_payload"] == p["transport"]["payload"]
         and t["descriptor"] == pins["descriptor"] and t["compressed_roundtrip_verified"] is True,
         "exact successful later compressed transport receipt")
    need([(x["label"], x["method"], x["status"], x["authorization_attached"]) for x in t["requests"]] ==
         [("activation_commit", "GET", 200, True), ("artifact_metadata", "GET", 200, True),
          ("artifact_zip", "GET", 302, True), ("signed_artifact_zip", "GET", 200, False)]
         and t["requests"][-1]["bytes"] == carrier["outer_archive"]["bytes"]
         and t["signed_redirect_authorization_forwarded"] is False,
         "exact four requests and separated redirect authorization")
    for key in ("compiler_invocations", "checker_invocations", "source_entries",
                "original_job_log_endpoint_reads", "repository_mutations", "provider_rebuilds",
                "archive_extractions_to_filesystem", "non_object_tar_file_contents_read", "request_retries"):
        need(type(t[key]) is int and t[key] == 0, "transport zero counter " + key)
    metadata = t["artifact_metadata"]
    need(metadata["id"] == carrier["artifact_id"] and metadata["name"] == carrier["artifact_name"]
         and metadata["size_in_bytes"] == carrier["outer_archive"]["bytes"]
         and metadata["digest"] == "sha256:" + carrier["outer_archive"]["sha256"]
         and metadata["expired"] is False and metadata["workflow_run"]["id"] == old["run"]
         and metadata["workflow_run"]["head_sha"] == old["head"]
         and metadata["workflow_run"]["head_branch"] == BRANCH,
         "exact original compile artifact metadata")
    need(sorted(x["name"] for x in t["tar_members"]) == plan["allowed_members"]
         and len(t["tar_members"]) <= plan["limits"]["members"]
         and t["tar_bytes"] <= plan["limits"]["tar_bytes"]
         and [x for x in t["tar_members"] if x["name"] == tm["object_member"]] ==
             [{"bytes": p["object"]["bytes"], "name": tm["object_member"]}]
         and t["chunk_bytes"] == plan["chunk_bytes"] and t["chunk_count"] == plan["chunks"]
         and t["chunk_count"] <= plan["limits"]["maximum_chunks"],
         "bounded archive member and complete compressed chunk count")
    need(rc["schema"] == "P196_EXACT_ZLIB_OBJECT_ROOT_RECONSTRUCTION_V1" and rc["mode"] == "BOUNDED_ZLIB_GIT"
         and rc["run"] == plan["run"] and rc["job"] == plan["job"] and rc["head"] == plan["head"]
         and rc["object"] == p["object"] and rc["compressed_payload"] == p["transport"]["payload"]
         and rc["descriptor"] == pins["descriptor"] and rc["receipt"] == pins["transport_receipt"]
         and rc["manifest"] == pins["transport_manifest"]
         and rc["original_receipt"] == CAP_ORIGINAL_PINS["cap_receipt"]
         and rc["root_adoption"] == CAP_ORIGINAL_PINS["cap_adoption"]
         and rc["frames"] == plan["frames"] and len(rc["chunks"]) == plan["chunks"]
         and rc["all_compressed_byte_hashes_exact"] is True and rc["physical_readback_pending"] is True
         and rc["raw_git_availability_asserted"] is False and rc["no_new_mathematical_credit"] is True,
         "historical reconstruction without rewriting pending or raw-Git flags")
    need(q["request"] == {"repository_full_name": REPO, "path": plan["path"],
                         "ref": plan["commit"], "encoding": "base64"}
         and q["descriptor_request"] == {"repository_full_name": REPO, "path": plan["descriptor_path"],
                                        "ref": plan["commit"], "encoding": "base64"}
         and ph.get("isError") is False and dp.get("isError") is False,
         "complete supported physical requests and responses")
    content, descriptor_content = ph["structuredContent"], dp["structuredContent"]
    need(content["encoding"] == descriptor_content["encoding"] == "base64"
         and content["sha"] == p["transport"]["payload"]["git_blob"]
         and descriptor_content["sha"] == pins["descriptor"]["git_blob"]
         and type(content["content"]) is str and type(descriptor_content["content"]) is str
         and content["display_url"] == "https://github.com/" + REPO + "/blob/" + plan["commit"] + "/" + plan["path"]
         and descriptor_content["display_url"] == "https://github.com/" + REPO + "/blob/" + plan["commit"] + "/" + plan["descriptor_path"],
         "literal physical base64 response metadata")
    payload = base64.b64decode("".join(content["content"].split()), validate=True)
    descriptor_bytes = base64.b64decode("".join(descriptor_content["content"].split()), validate=True)
    checked(payload, p["transport"]["payload"], "Cap complete physical compressed payload")
    checked(descriptor_bytes, pins["descriptor"], "Cap complete physical descriptor")
    need(descriptor_bytes == RECEIPT_CACHE[pins["descriptor"]["git_blob"]][1]
         and descriptor == {"schema": "p196-exact-zlib-object-carrier-v1", "algorithm": "zlib",
            "object": p["object"], "compressed": p["transport"]["payload"],
            "original_path": tm["object_member"],
            "payload_path": "object/" + p["object"]["git_blob"] + ".olean.zlib",
            "original_full_PASS_receipt": CAP_ORIGINAL_PINS["cap_receipt"],
            "Root_adoption": CAP_ORIGINAL_PINS["cap_adoption"],
            "byte_verification": "ALL_UNCOMPRESSED_OBJECT_IDENTITIES_VERIFIED"},
         "complete descriptor bytes and exact original qualification")
    for index, chunk in enumerate(rc["chunks"]):
        expected_bytes = plan["chunk_bytes"] if index + 1 < plan["chunks"] else plan["last_chunk_bytes"]
        piece = payload[index * plan["chunk_bytes"]:index * plan["chunk_bytes"] + expected_bytes]
        need(chunk["index"] == index + 1 and chunk["offset"] == index * plan["chunk_bytes"]
             and chunk["bytes"] == len(piece) == expected_bytes
             and chunk["sha256"] == hashlib.sha256(piece).hexdigest(),
             "reconstructed compressed payload chunk")
    need(len(payload) == (plan["chunks"] - 1) * plan["chunk_bytes"] + plan["last_chunk_bytes"]
         and len(payload) <= plan["output_transport"]["maximum_payload_bytes"]
         and p["transport"]["maximum_decoded_bytes"] == plan["output_transport"]["maximum_decoded_bytes"] == p["object"]["bytes"] + 1,
         "exact bounded compressed and decoded lengths")
    decoder = zlib.decompressobj()
    raw = decoder.decompress(payload, p["transport"]["maximum_decoded_bytes"])
    need(len(raw) == p["object"]["bytes"] and decoder.eof
         and not decoder.unused_data and not decoder.unconsumed_tail and not decoder.flush(),
         "bounded exact raw decompression and EOF without trailing bytes")
    checked(raw, p["object"], "Cap exact original decompressed proof object")
    need(q["schema"] == "P196_ACCEPTED_ZLIB_OBJECT_PHYSICAL_QUALIFICATION_V1"
         and q["status"] == "FULL_SUPPORTED_COMPRESSED_GIT_OBJECT_READBACK_QUALIFIED"
         and q["module"] == p["module"] and q["source"] == p["source"] and q["object"] == p["object"]
         and q["original_receipt"] == CAP_ORIGINAL_PINS["cap_receipt"]
         and q["root_adoption"] == CAP_ORIGINAL_PINS["cap_adoption"]
         and q["transport_receipt"] == pins["transport_receipt"] and q["reconstruction"] == pins["reconstruction"]
         and q["transport_actual"] == {k: plan[k] for k in ("run", "job", "head")}
         and q["transport_kind"] == "BOUNDED_ZLIB_GIT"
         and q["compressed_payload"] == q["decoded_full_compressed_payload"] == p["transport"]["payload"]
         and q["descriptor"] == pins["descriptor"]
         and q["full_supported_response"] == pins["physical_response"]
         and q["descriptor_full_supported_response"] == pins["descriptor_physical"]
         and q["all_compressed_bytes_sha256_git_exact"] is True and q["all_descriptor_bytes_sha256_git_exact"] is True
         and q["raw_object_identity_verified_by_original_transport"] is True
         and q["raw_decompression_roundtrip_verified_by_original_transport"] is True
         and q["raw_git_object_availability_asserted"] is False
         and q["compiler_replays"] == q["checker_replays"] == q["source_entries"] == 0
         and q["new_theorem_credit"] is False,
         "completed physical qualification and preserved original mathematical scope")
    need(p["transport"] == {"kind": "BOUNDED_ZLIB_GIT", "payload": t["compressed_payload"],
                            "maximum_decoded_bytes": p["object"]["bytes"] + 1}
         and p["transport_receipt"] == pins["transport_receipt"] and p["physical_readback"] == pins["physical_response"]
         and p["materialization"] == pins["reconstruction"] and p["physical_qualification"] == pins["qualification"]
         and p["physical_path"] == plan["path"] and p["physical_commit"] == plan["commit"]
         and p["original_transport_manifest"] == pins["transport_manifest"]
         and p["descriptor"] == pins["descriptor"] and p["descriptor_physical_readback"] == pins["descriptor_physical"]
         and p["physical_copy_available"] is True
         and p["compiler_invocations_in_current_context"] == p["checker_replays_in_current_context"] == 0,
         "current provider identity and actual physical qualification")
    CAP_COPY_VALIDATED = True
    return d
