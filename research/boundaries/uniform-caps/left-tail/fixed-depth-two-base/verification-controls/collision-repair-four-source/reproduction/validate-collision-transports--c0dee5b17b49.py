def validate_accepted_collision_transports(original):
    """Bind exact transport and physical readback; no proof credit is added."""
    evidence = PROVIDERS["accepted_collision_transport_evidence"]
    if (set(evidence) != set(COLLISION_TRANSPORT_EVIDENCE_PINS)
            or len(COLLISION_TRANSPORT_EXPECTATIONS) != 2
            or PROVIDERS["compiled_proof_providers"] != COMPILED_PROVIDER_SPECS):
        raise RuntimeError("Exact collision transport evidence or provider order differs")
    decoded = {}
    for name, pin in COLLISION_TRANSPORT_EVIDENCE_PINS.items():
        entry = evidence[name]
        if set(entry) != {"identity", "full_text"} or entry["identity"] != pin:
            raise RuntimeError("Collision transport evidence pin differs")
        raw = entry["full_text"].encode()
        checked(raw, pin, "Complete original collision transport " + name)
        decoded[name] = json.loads(raw)
    descriptor = decoded["base_descriptor"]
    for index, expect in enumerate(COLLISION_TRANSPORT_EXPECTATIONS):
        p = COLLISION_COPIED_PROVIDERS[index]
        tr, physical = decoded[expect["receipt_key"]], decoded[expect["physical_key"]]
        receipt = original["base_receipt" if index == 0 else "physical_receipt"]
        carrier = receipt["compile_carrier"]
        is_base = index == 0
        schema = ("P196_EXACT_ORIGINAL_OBJECT_ZLIB_TRANSPORT_RECEIPT_V1" if is_base
                  else "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1")
        status = ("EXACT_ORIGINAL_OBJECT_COMPRESSED_NO_PROOF_EXECUTION" if is_base
                  else "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION")
        if (tr["schema"] != schema or tr["status"] != status or tr["repository"] != REPO
                or type(tr["original_run"]) is not int or tr["original_run"] != 53192185183
                or tr["original_head"] != "63bde8be6331babdc23a702813b3567f464e534c"
                or tr["source"] != p["source"] or tr["object"] != p["object"]
                or tr["original_full_PASS_receipt"] != p["original_receipt"]
                or tr["Root_adoption"] != COLLISION_EVIDENCE_PINS["root_adoption"]
                or tr["controller"] != expect["controller"] or tr["manifest"] != expect["manifest"]
                or type(tr["current_run"]) is not str or tr["current_run"] != expect["current_run"]
                or tr["current_head"] != expect["current_head"]
                or type(tr["current_attempt"]) is not int or tr["current_attempt"] != 1
                or tr["current_run"] == str(tr["original_run"]) or tr["current_head"] == tr["original_head"]
                or tr["limits"] != expect["limits"] or p["transport"] != expect["transport"]):
            raise RuntimeError("Collision transport identity or original authority differs")
        for key in ("compiler_invocations", "checker_invocations", "provider_rebuilds", "source_entries",
                    "repository_mutations", "original_job_log_endpoint_reads", "request_retries",
                    "archive_extractions_to_filesystem", "non_object_tar_file_contents_read"):
            if type(tr[key]) is not int or tr[key] != 0:
                raise RuntimeError("Collision transport was not proof-free and once-only")
        if (tr["signed_redirect_authorization_forwarded"] is not False
                or not 0 <= tr["elapsed_seconds"] <= 180
                or tr["chunk_bytes"] != 16384 or type(tr["chunk_count"]) is not int
                or not 1 <= tr["chunk_count"] <= expect["limits"]["maximum_chunks"]):
            raise RuntimeError("Collision transport timing, redirect or output boundary differs")
        requests = tr["requests"]
        if (len(requests) != 4
                or [r["label"] for r in requests] != ["activation_commit", "artifact_metadata", "artifact_zip", "signed_artifact_zip"]
                or [r["method"] for r in requests] != ["GET"] * 4
                or [r["status"] for r in requests] != [200, 200, 302, 200]
                or [r["authorization_attached"] for r in requests] != [True, True, True, False]
                or requests[-1]["bytes"] != expect["outer_archive"]["bytes"]):
            raise RuntimeError("Collision transport exact request/denial/credential history differs")
        metadata = tr["artifact_metadata"]
        if (tr["artifact_id"] != expect["artifact_id"] or tr["artifact_id"] != carrier["artifact_id"]
                or tr["artifact_name"] != expect["artifact_name"] or tr["artifact_name"] != carrier["artifact_name"]
                or tr["outer_archive"] != expect["outer_archive"] or tr["outer_archive"] != carrier["outer_archive"]
                or tr["package"] != expect["package"] or tr["package"] != carrier["package"]
                or tr["package_member"] != expect["package_member"] or tr["package_member"] != carrier["package_member"]
                or tr["extracted_member"] != expect["extracted_member"]
                or metadata["id"] != tr["artifact_id"] or metadata["name"] != tr["artifact_name"]
                or metadata["expired"] is not False or metadata["size_in_bytes"] != tr["outer_archive"]["bytes"]
                or metadata["digest"] != "sha256:" + tr["outer_archive"]["sha256"]
                or type(metadata["workflow_run"]["id"]) is not int or metadata["workflow_run"]["id"] != tr["original_run"]
                or metadata["workflow_run"]["head_sha"] != tr["original_head"]
                or metadata["workflow_run"]["head_branch"] != BRANCH):
            raise RuntimeError("Collision original compile carrier association differs")
        members = tr["tar_members"]
        if (not 1 <= len(members) <= 16 or len({m["name"] for m in members}) != len(members)
                or not 0 < tr["tar_bytes"] <= expect["limits"]["tar_bytes"]
                or [m for m in members if m["name"] == tr["extracted_member"]]
                   != [{"bytes": p["object"]["bytes"], "name": tr["extracted_member"]}]):
            raise RuntimeError("Collision bounded unique object extraction differs")
        payload = p["transport"]["payload"]
        if (physical["schema"] != "P196_EXACT_GIT_CARRIER_PHYSICAL_READBACK_V1"
                or physical["repository"] != REPO or physical["ref"] != expect["physical_ref"]
                or physical["path"] != expect["physical_path"] or physical["identity"] != payload
                or physical["encoding"] != "base64" or physical["all_bytes_exact"] is not True
                or physical["original_Pass_object"] != p["object"]
                or physical["transport_receipt"] != expect["receipt"]
                or physical["accepted_original_receipt"] != p["original_receipt"]
                or physical["root_adoption"] != COLLISION_EVIDENCE_PINS["root_adoption"]
                or any(type(physical[k]) is not int or physical[k] != 0
                       for k in ("original_native_log_endpoint_reads", "compiler_invocations", "provider_rebuilds"))):
            raise RuntimeError("Collision exact carrier physical readback differs")
        if is_base:
            if (p["transport"]["kind"] != "BOUNDED_ZLIB_GIT"
                    or p["transport"]["descriptor"] != COLLISION_TRANSPORT_EVIDENCE_PINS["base_descriptor"]
                    or p["transport"]["maximum_decoded_bytes"] != p["object"]["bytes"] + 1
                    or p["transport"]["maximum_decoded_bytes"] != 10125697
                    or descriptor["schema"] != "p196-exact-zlib-object-carrier-v1"
                    or descriptor["algorithm"] != "zlib" or descriptor["object"] != p["object"]
                    or descriptor["compressed"] != payload
                    or descriptor["byte_verification"] != "ALL_UNCOMPRESSED_OBJECT_IDENTITIES_VERIFIED"
                    or descriptor["original_full_PASS_receipt"] != p["original_receipt"]
                    or descriptor["Root_adoption"] != COLLISION_EVIDENCE_PINS["root_adoption"]
                    or descriptor["original_path"] != tr["extracted_member"]
                    or descriptor["payload_path"] != "object/" + p["object"]["git_blob"] + ".olean.zlib"
                    or tr["compressed_payload"] != payload
                    or tr["descriptor"] != COLLISION_TRANSPORT_EVIDENCE_PINS["base_descriptor"]
                    or tr["compressed_roundtrip_verified"] is not True
                    or tr["output_transport"] != {"algorithm": "zlib", "kind": "BOUNDED_ZLIB_GIT", "level": 9,
                         "maximum_decoded_bytes": 10125697, "maximum_payload_bytes": 4194304, "wbits": 15}
                    or not 0 < payload["bytes"] <= 4194304):
                raise RuntimeError("Exact bounded Base compressed carrier differs")
        elif p["transport"] != {"kind": "RAW_GIT", "payload": p["object"]}:
            raise RuntimeError("Exact physical obstruction raw carrier differs")
        if tr["chunk_count"] != (payload["bytes"] + 16383) // 16384:
            raise RuntimeError("Collision exact emitted payload chunk count differs")
    return decoded

